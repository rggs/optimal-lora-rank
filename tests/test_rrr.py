import numpy as np
import pytest
import torch

from optimal_lora_rank.rrr import block_rrr, ols, rrr, rrr_risk_path, svd_truncation_risk_path, weighted_risk
from optimal_lora_rank.synthetic import make_layer, sample


def low_rank_problem(seed, n=300, d_in=10, d_out=8):
    rng = np.random.default_rng(seed)
    X = rng.standard_normal((n, d_in)) @ np.diag(np.linspace(0.3, 2.0, d_in))
    D = rng.standard_normal((d_out, 4)) @ rng.standard_normal((4, d_in))
    Y = X @ D.T + 0.5 * rng.standard_normal((n, d_out))
    return X, Y


def gd_low_rank(X, Y, r, steps=20000, seed=0):
    """Fit Y ≈ X (BA)ᵀ by gradient descent on the LoRA factors."""
    g = torch.Generator().manual_seed(seed)
    Xt, Yt = torch.tensor(X), torch.tensor(Y)
    B = (0.1 * torch.randn(Y.shape[1], r, generator=g, dtype=torch.float64)).requires_grad_()
    A = (0.1 * torch.randn(r, X.shape[1], generator=g, dtype=torch.float64)).requires_grad_()
    opt = torch.optim.Adam([A, B], lr=1e-2)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, steps)
    for _ in range(steps):
        opt.zero_grad()
        loss = ((Yt - Xt @ (B @ A).T) ** 2).mean()
        loss.backward()
        opt.step()
        sched.step()
    return (B @ A).detach().numpy()


@pytest.mark.parametrize("r", [1, 2, 3])
def test_rrr_matches_gradient_descent(r):
    X, Y = low_rank_problem(0)
    d_cf = rrr(X, Y, r)
    d_gd = gd_low_rank(X, Y, r)
    obj = lambda d: np.mean((Y - X @ d.T) ** 2)
    assert obj(d_cf) <= obj(d_gd) + 1e-9
    assert np.linalg.norm(d_gd - d_cf) / np.linalg.norm(d_cf) < 1e-3
    assert np.linalg.matrix_rank(d_cf, tol=1e-8) == r


def test_full_rank_rrr_is_ols():
    X, Y = low_rank_problem(1)
    assert np.allclose(rrr(X, Y, Y.shape[1]), ols(X, Y))


def test_risk_path_matches_direct():
    rng = np.random.default_rng(2)
    layer = make_layer(20, 12, 3.0, 1.0, 1.0, rng)
    (X,), Y = sample([layer], 200, 1.0, rng)
    path = rrr_risk_path(X, Y, layer.delta_star, layer.sigma_half)
    for r in [0, 1, 5, 12]:
        assert np.isclose(path[r], weighted_risk(rrr(X, Y, r), layer.delta_star, layer.sigma_half))
    # oracle truncation of Δ*Σ^{1/2} at rank r leaves exactly the tail Σ_{i>r} s_i²; truncating Δ* is worse
    unweighted = svd_truncation_risk_path(layer.delta_star, layer.delta_star, layer.sigma_half)
    tail = np.concatenate([np.cumsum((layer.s**2)[::-1])[::-1], [0.0]])
    assert np.all(unweighted >= tail - 1e-9)


def test_synthetic_weighted_spectrum():
    layer = make_layer(30, 10, 2.0, 1.5, 1.0, np.random.default_rng(3))
    s = np.linalg.svd(layer.delta_star @ layer.sigma_half, compute_uv=False)
    assert np.allclose(s, 2.0 * np.arange(1, 11) ** -1.5)


def test_block_rrr_single_block_is_rrr():
    X, Y = low_rank_problem(4)
    (d,), info = block_rrr([X], Y, [2])
    assert np.allclose(d, rrr(X, Y, 2))


def test_block_rrr_full_rank_is_joint_ols_and_monotone():
    rng = np.random.default_rng(5)
    layers = [make_layer(d, 6, 2.0, 1.0, 0.5, rng) for d in (5, 8, 4)]
    Xs, Y = sample(layers, 400, 0.5, rng)
    ds, _ = block_rrr(Xs, Y, [6, 6, 6], max_iter=2000, tol=1e-14)
    joint = ols(np.hstack(Xs), Y)
    assert np.allclose(np.hstack(ds), joint, atol=1e-6)
    # rank-constrained: objective no worse than one sweep's worth
    _, info1 = block_rrr(Xs, Y, [1, 2, 1], max_iter=1)
    _, info = block_rrr(Xs, Y, [1, 2, 1])
    assert info["train_obj"] <= info1["train_obj"] + 1e-12
