"""E3 machinery on a tiny, locally built RoBERTa (no downloads; needs CUDA)."""

import numpy as np
import pytest
import torch
from torch.utils.data import DataLoader
from transformers import RobertaConfig, RobertaForSequenceClassification

from optimal_lora_rank.data import TaskData, make_collate
from optimal_lora_rank.models import adalora_final_ranks, attach_adalora, attach_lora, target_modules
from optimal_lora_rank.spectra import (collect_moments, effective_rank, energy_rank, fit_power_law,
                                       left_subspace_overlap, sigma_eig, weighted_spectrum)
from optimal_lora_rank.training import chance_accuracy, evaluate, total_steps, train

pytestmark = pytest.mark.skipif(not torch.cuda.is_available(), reason="needs CUDA")
DEV = "cuda"
LORA = dict(lora_alpha=16, lora_dropout=0.0, adalora=dict(init_r_factor=1.5, tinit_frac=0.1, tfinal_frac=0.3,
            deltaT=2, orth_reg_weight=0.1))
TRAIN = dict(batch_size=8, eval_batch_size=16, max_epochs=3, min_steps=20, max_steps=40, warmup_ratio=0.1,
             weight_decay=0.0, max_grad_norm=1.0, eval_every=10, patience=100)


def tiny_model(seed=0):
    torch.manual_seed(seed)
    cfg = RobertaConfig(hidden_size=32, num_hidden_layers=2, num_attention_heads=2, intermediate_size=64,
                        vocab_size=50, max_position_embeddings=40, num_labels=2, pad_token_id=1)
    return RobertaForSequenceClassification(cfg)


def toy_data(n=64, seed=0):
    rng = np.random.default_rng(seed)
    ex = []
    for _ in range(n):
        L = int(rng.integers(5, 20))
        ids = rng.integers(3, 50, size=L).tolist()
        ex.append(dict(input_ids=ids, attention_mask=[1] * L, labels=int(ids[0] > 25)))  # learnable
    return TaskData(train=ex, dev=ex[:32], eval=ex[:32], meta=dict(task="toy", metric="accuracy", causal=False,
                                                                     n_actual=n))


def test_target_modules():
    mods = target_modules(tiny_model(), "roberta")
    assert len(mods) == 2 * 6
    assert "roberta.encoder.layer.0.attention.output.dense" in mods and "classifier.dense" not in mods


def test_second_moment_hook_matches_manual_and_ignores_padding():
    model = tiny_model().to(DEV)
    mods = target_modules(model, "roberta")
    name = "roberta.encoder.layer.1.intermediate.dense"
    data = toy_data(16)
    loader = DataLoader(data.train, batch_size=8, collate_fn=make_collate(1))
    sigma, grads = collect_moments(model, mods, loader, DEV, with_grad=True, autocast=False)
    # manual: capture inputs in fp32 without autocast, keep non-pad tokens only
    xs = []
    h = mods[name].register_forward_pre_hook(lambda _, a: xs.append(a[0].detach()))
    model.eval()
    with torch.no_grad():
        for b in loader:
            b = {k: v.to(DEV) for k, v in b.items()}
            model(**b)
            xs[-1] = xs[-1][b["attention_mask"].bool()]
    h.remove()
    X = torch.cat(xs).float()
    manual = (X.T @ X / len(X)).cpu()
    assert torch.allclose(sigma[name], manual, rtol=1e-4, atol=1e-5)
    assert grads[name].shape == mods[name].weight.shape and grads[name].abs().sum() > 0
    assert all(p.grad is None for p in model.parameters())


def test_weighted_spectrum_matches_direct():
    rng = np.random.default_rng(0)
    A = rng.standard_normal((20, 20))
    S = A @ A.T / 20 + 0.1 * np.eye(20)
    W = rng.standard_normal((7, 20))
    lam, Q = np.linalg.eigh(S)
    for p in (0.5, -0.5):
        direct = np.linalg.svd(W @ (Q * lam**p) @ Q.T, compute_uv=False)
        assert np.allclose(weighted_spectrum(torch.tensor(W), torch.tensor(S), p, damp=0.0), direct, rtol=1e-8)
    eig = sigma_eig(torch.tensor(S), damp=1e-4)
    assert np.isclose(eig["eps"], 1e-4 * np.trace(S) / 20) and np.isclose(eig["cond_raw"], lam[-1] / lam[0])
    damped = np.linalg.svd(W @ (Q * np.sqrt(lam + eig["eps"])) @ Q.T, compute_uv=False)
    assert np.allclose(weighted_spectrum(torch.tensor(W), eig, 0.5), damped, rtol=1e-8)


def test_power_law_fit():
    s = 3.0 * np.arange(1, 50) ** -0.8
    f = fit_power_law(s, 1, 32)
    assert np.isclose(f["C"], 3.0) and np.isclose(f["alpha"], 0.8) and f["r2"] > 0.999


def test_lora_rank_pattern_and_training():
    model = tiny_model()
    names = list(target_modules(model, "roberta"))
    ranks = {n: i % 4 for i, n in enumerate(names)}  # includes rank 0 = not adapted
    model = attach_lora(model, ranks, LORA, causal=False).to(DEV)
    for n, r in ranks.items():
        mod = model.get_submodule("base_model.model." + n)
        if r == 0:
            assert not hasattr(mod, "lora_A")
        else:
            assert mod.lora_A["default"].weight.shape[0] == r
    data = toy_data()
    res = train(model, data, make_collate(1), TRAIN, 5e-3, 0, DEV, log=lambda *_: None)
    assert res["steps"] == total_steps(64, TRAIN) and res["dev_best"] > 0.5
    ev = evaluate(model, data.eval, make_collate(1), data.meta, 16, DEV)
    assert np.isclose(ev["score"], res["dev_best"])  # eval == dev here, and best weights were restored
    assert np.isclose(ev["loss"], res["dev_loss"], rtol=1e-4)  # checkpoint chosen on dev cross-entropy
    assert res["chance"] == chance_accuracy(data.dev)


def test_eval_cross_entropy_and_collapse_flag():
    model, data = tiny_model().to(DEV), toy_data()
    ev = evaluate(model, data.eval, make_collate(1), data.meta, 16, DEV)
    batch = {k: v.to(DEV) for k, v in make_collate(1)(data.eval).items()}
    with torch.no_grad(), torch.autocast("cuda", dtype=torch.bfloat16):
        logits = model(**batch).logits.float()
    assert np.isclose(ev["loss"], float(torch.nn.functional.cross_entropy(logits, batch["labels"])), rtol=1e-2)
    y = np.array([b["labels"] for b in data.dev])
    assert chance_accuracy(data.dev) == max(y.mean(), 1 - y.mean())
    # a run whose dev accuracy is at most the majority rate (+ margin) at half time is flagged
    for p in model.parameters():
        p.requires_grad_(False)
    model.classifier.out_proj.bias.requires_grad_(True)  # only a bias: cannot beat a constant predictor
    t = {**TRAIN, "collapse_margin": 0.0}
    res = train(model, data, make_collate(1), t, 1e-2, 0, DEV, log=lambda *_: None)
    assert res["collapsed"] and res["dev_acc_mid"] <= res["chance"]


def test_adalora_final_budget():
    model = tiny_model()
    names = list(target_modules(model, "roberta"))
    data = toy_data()
    T = total_steps(64, TRAIN)
    model = attach_adalora(model, names, 2, T, LORA, causal=False).to(DEV)
    tfinal = model.peft_config["default"].tfinal
    train(model, data, make_collate(1), TRAIN, 5e-3, 0, DEV, adalora_select_from=T - tfinal + 1,
          on_step=model.base_model.update_and_allocate, log=lambda *_: None)
    final = adalora_final_ranks(model, names)
    assert set(final) == set(names)
    assert sum(final.values()) == 2 * len(names)  # AdaLoRA budget: target_r × #modules


def test_subspace_overlap_and_effective_rank():
    rng = np.random.default_rng(0)
    A = torch.tensor(rng.standard_normal((30, 20)))
    assert np.allclose(left_subspace_overlap(A, A, [1, 5, 20]), 1)
    assert np.allclose(left_subspace_overlap(A, 3 * A, [4]), 1)  # scale-invariant
    B = torch.tensor(rng.standard_normal((30, 20)))
    assert np.all(left_subspace_overlap(A, B, [1, 5]) < 0.9)
    assert np.isclose(effective_rank(np.ones(7)), 7) and np.isclose(effective_rank(np.array([1.0, 0, 0])), 1)
    assert energy_rank(np.array([3.0, 0.5, 0.1]), 0.9) == 1 and energy_rank(np.ones(10), 0.9) == 9


def test_adalora_triplet_override_and_rslora_scale():
    model = tiny_model()
    names = list(target_modules(model, "roberta"))
    T = total_steps(64, TRAIN)
    model = attach_adalora(model, names, 2, T, LORA, causal=False, target_triplets=17).to(DEV)
    mod = model.get_submodule("base_model.model." + names[0])
    init_r = mod.lora_A["default"].shape[0]
    # rsLoRA-equivalent scale: lora_alpha·√init_r / init_r = lora_alpha / √init_r
    assert np.isclose(mod.scaling["default"] / init_r, LORA["lora_alpha"] / np.sqrt(init_r))
    train(model, toy_data(), make_collate(1), TRAIN, 5e-3, 0, DEV, adalora_select_from=T - model.peft_config["default"].tfinal + 1,
          on_step=model.base_model.update_and_allocate, log=lambda *_: None)
    assert sum(adalora_final_ranks(model, names).values()) == 17


def test_lora_rslora_scale():
    model = tiny_model()
    names = list(target_modules(model, "roberta"))
    model = attach_lora(model, {n: 1 + i % 4 for i, n in enumerate(names)}, LORA, causal=False)
    for i, n in enumerate(names):
        assert np.isclose(model.get_submodule("base_model.model." + n).scaling["default"], 16 / np.sqrt(1 + i % 4))


def test_next_triplets():
    from optimal_lora_rank.e3 import next_triplets
    assert next_triplets([(100, 80_000)], 100_000, 10**6) == 125
    k = next_triplets([(100, 80_000), (130, 104_000)], 100_000, 10**6)
    assert k == 125
    assert next_triplets([(100, 80_000), (125, 99_000), (126, 103_000)], 100_000, 10**6) not in (125, 126)
    assert next_triplets([(100, 50_000)], 100_000, 150) == 150


def test_calibrate_tau_hits_target_and_edges():
    from optimal_lora_rank.allocation import predict_uniform_rank
    from optimal_lora_rank.e3 import calibrate_tau
    rng = np.random.default_rng(0)
    s = [np.sort(rng.random(64))[::-1] * np.arange(1, 65) ** -1.0 * c for c in (3.0, 1.0, 0.5)]
    w, n, ranks = [100, 200, 300], 1000, [1, 2, 4, 8, 16, 32]
    for target in (1, 4, 32):
        tau = calibrate_tau(s, w, n, target, ranks)
        assert predict_uniform_rank(s, w, tau / n, ranks) == target


def test_perm_corr():
    from optimal_lora_rank.e3 import perm_corr
    x = np.arange(20.0)
    r, p = perm_corr(x, 2 * x + 1, n_perm=500)
    assert r == pytest.approx(1.0) and p < 0.01
    r, p = perm_corr(x, x ** 3, kind="spearman", n_perm=500)
    assert r == pytest.approx(1.0)
    r, p = perm_corr(x, np.random.default_rng(1).random(20), n_perm=500)
    assert p > 0.05


def test_output_fisher_and_two_sided_matrix():
    from optimal_lora_rank.spectra import OutputFisher, sigma_eig, two_sided_matrix

    class Toy(torch.nn.Module):
        def __init__(self):
            super().__init__()
            self.lin = torch.nn.Linear(4, 3)

        def forward(self, x, attention_mask):
            out = self.lin(x)
            return ((out ** 2).sum(-1) * attention_mask).sum(1).mean()

    torch.manual_seed(0)
    model, x = Toy(), torch.randn(2, 5, 4)
    mask = torch.tensor([[1, 1, 1, 0, 0], [1, 1, 1, 1, 1]])
    with OutputFisher(model, {"lin": model.lin}, "cpu") as fo:
        model(x=x, attention_mask=mask).backward()
    out = model.lin(x).detach()[mask.bool()]
    g = 2 * out  # ∂(per-example loss)/∂out on the kept tokens
    torch.testing.assert_close(fo.result()["lin"], g.T @ g / 8, rtol=1e-5, atol=1e-6)
    with torch.no_grad():  # no gradient pass: nothing accumulated
        with OutputFisher(model, {"lin": model.lin}, "cpu") as fo2:
            model(x=x, attention_mask=mask)
    assert fo2.tokens == 0 and float(fo2.result()["lin"].abs().sum()) == 0.0

    A, B, W = torch.randn(3, 6), torch.randn(4, 9), torch.randn(3, 4)
    F, S = A @ A.T / 6, B @ B.T / 9
    ef, es = sigma_eig(F, 1e-3), sigma_eig(S, 1e-3)

    def mpow(M, e, p):
        return e["Q"] @ torch.diag((e["lam"] + e["eps"]) ** p) @ e["Q"].T

    ref = torch.linalg.svdvals(mpow(F, ef, 0.5) @ W.double() @ mpow(S, es, -0.5))
    torch.testing.assert_close(torch.linalg.svdvals(two_sided_matrix(W, ef, 0.5, es, -0.5)), ref)
