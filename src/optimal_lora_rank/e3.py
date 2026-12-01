"""E3: real LoRA. Pilot spectra from full fine-tuning, rank allocation via peft rank_pattern, AdaLoRA,
uniform-rank sweeps, and a split-half stability check.

Stages (run in this order; each one resumes, skipping finished rows):
    lr         tune the LoRA and AdaLoRA learning rates (3 seeds × 3 ranks on SST-2; writes <out>/lr.json, adalora_lr.json)
    pilot      full fine-tune per (task, n): Σ̂, ΔW, gradient at init → spectra/*.pt, fits.csv, sigma.csv
    alloc      uniform / greedy allocations (4 spectra) / AdaLoRA (parameter-matched) at each budget rank
    sweep      uniform-rank sweep
    stability  pilot spectra on two disjoint halves of the data
    eps        sensitivity of the G·Σ̂^{-1/2} allocation to the damping ε; outlier share of tr(Σ̂) (no training)
    kfac       two-sided (K-FAC) spectra F_out^{1/2} ΔW Σ̂^{1/2}: re-runs the pilots with backward hooks (no LoRA)
    analyze    summary, budget check, Part A rank prediction (calibrate once, test held out), weighting analysis
"""

from __future__ import annotations

import argparse
import functools
import json
import re
from pathlib import Path

import numpy as np
import pandas as pd
import torch
from torch.utils.data import DataLoader

from .allocation import greedy_allocate, param_count, predict_uniform_rank, tail_energy
from .data import TASKS, load_task, make_collate
from .models import (adalora_final_ranks, adalora_init_r, adalora_params, attach_adalora, attach_lora, load_model,
                     load_tokenizer, target_modules)
from .spectra import (OutputFisher, collect_moments, effective_rank, energy_rank, fit_power_law,
                      left_subspace_overlap, sigma_eig, two_sided_matrix, weighted_matrix)
from .training import evaluate, total_steps, train
from .utils import CsvLog, load_config, save_json, set_seed

DEVICE = "cuda"
RUN_FIELDS = ["task", "n", "n_actual", "seed", "method", "budget_rank", "lr", "params", "budget", "budget_ratio",
              "target_triplets", "dev_best", "dev_loss", "dev_acc_mid", "chance", "collapsed", "eval_score", "eval_accuracy", "eval_f1", "eval_loss", "best_step", "steps",
              "total_steps", "secs", "ranks_file"]
FIT_FIELDS = ["task", "n", "half", "kind", "module", "layer", "type", "d_in", "d_out", "w", "C", "alpha", "r2",
              "C2_over_w"]
SIGMA_FIELDS = ["task", "n", "half", "module", "d_in", "lam_max", "lam_min", "trace_over_d", "eps", "cond_raw",
                "cond_damped"]
SEARCH_FIELDS = ["task", "n", "seed", "budget_rank", "attempt", "target_triplets", "params", "budget", "ratio",
                 "accepted"]
SPEC_ARRAYS = ("s_ft", "s_raw", "s_grad", "s_grad_raw", "ov_ft", "ov_grad", "s_kfac", "s_grad_kfac", "s_ft_repro",
               "s_raw_repro")
KFAC_ARRAYS = ("s_kfac", "s_grad_kfac")
# Which pilot spectrum each greedy method allocates from (Part B: greedy in s²/w).
ALLOC_SPECTRUM = {"pilot_greedy": "s_ft",           # ΔW Σ̂^{1/2}  (the theory's weighted spectrum)
                  "pilot_greedy_raw": "s_raw",      # ΔW          (unweighted)
                  "grad_greedy": "s_grad",          # G Σ̂^{p}, p = pilot.grad_weighting_power (−1/2)
                  "grad_greedy_raw": "s_grad_raw",  # G           (raw gradient at init)
                  "pilot_greedy_kfac": "s_kfac",    # F_out^{1/2} ΔW Σ̂^{1/2}   (two-sided, K-FAC; `--stage kfac`)
                  "grad_greedy_kfac": "s_grad_kfac"}  # F_out^{-1/2} G Σ̂^{-1/2}


class _BudgetMiss(Exception):
    def __init__(self, params):
        self.params = params


def _to_tensors(spec: dict) -> dict:
    """Arrays as tensors so the cache loads with torch.load(weights_only=True)."""
    return {**spec, **{k: {m: torch.from_numpy(np.ascontiguousarray(v)) for m, v in spec[k].items()}
                       for k in SPEC_ARRAYS if k in spec}}


def _from_tensors(spec: dict) -> dict:
    return {**spec, **{k: {m: v.numpy() for m, v in spec[k].items()} for k in SPEC_ARRAYS if k in spec}}


def module_layer_type(name: str) -> tuple[int, str]:
    m = re.search(r"\.(\d+)\.(.+)$", name)
    return int(m.group(1)), m.group(2)


def alloc_agreement(ra: dict, rb: dict, w: dict, budget: float) -> dict:
    """How much two allocations agree: shared parameters / budget, Spearman correlation of the ranks,
    and the fraction of modules whose rank differs."""
    return dict(param_overlap=sum(min(ra[k], rb[k]) * w[k] for k in w) / budget,
                rank_corr=float(pd.Series(ra).rank().corr(pd.Series(rb).rank())),
                frac_modules_changed=float(np.mean([ra[k] != rb[k] for k in w])))


def next_triplets(tried: list[tuple[int, int]], P: float, cap: int) -> int:
    """Next AdaLoRA triplet budget K given (K, params) attempts: interpolate between the closest attempts
    on either side of P when available, else rescale the last attempt by P/params. Never repeats a K."""
    below = [t for t in tried if t[1] < P]
    above = [t for t in tried if t[1] > P]
    if below and above:
        (k0, p0), (k1, p1) = max(below, key=lambda t: t[1]), min(above, key=lambda t: t[1])
        K = k0 + (P - p0) * (k1 - k0) / (p1 - p0) if k1 > k0 else (k0 + k1) / 2
    else:
        k, p = tried[-1]
        K = k * P / max(p, 1)
    K = int(np.clip(round(K), 1, cap))
    seen = {k for k, _ in tried}
    step = 1 if tried[-1][1] < P else -1
    while K in seen and 1 <= K + step <= cap:
        K += step
    return K


def calibrate_tau(s, w, n_eff, target, ranks) -> float:
    """τ such that the Part A uniform-rank rule (predict_uniform_rank with τ/n_eff) returns `target`: the
    geometric middle of the interval of τ that minimises |log2(r̂/target)|; if the target is an end of the grid
    the interval is unbounded on that side, so its finite boundary is taken instead."""
    taus = np.geomspace(1e-8, 1e8, 641)
    err = np.array([abs(np.log2(predict_uniform_rank(s, w, t / n_eff, ranks) / target)) for t in taus])
    ok = taus[err == err.min()]
    return float(ok.min() if target == ranks[0] else ok.max() if target == ranks[-1] else np.sqrt(ok.min() * ok.max()))


def perm_corr(x, y, kind="pearson", n_perm=10000, seed=0) -> tuple[float, float]:
    """Pearson or Spearman correlation and its two-sided permutation p-value."""
    x, y = pd.Series(np.asarray(x, float)), pd.Series(np.asarray(y, float))
    if kind == "spearman":
        x, y = x.rank(), y.rank()
    x, y = x.to_numpy() - x.mean(), y.to_numpy() - y.mean()
    x, y = x / np.linalg.norm(x), y / np.linalg.norm(y)
    r = float(x @ y)
    perm = np.random.default_rng(seed).permuted(np.tile(y, (n_perm, 1)), axis=1) @ x
    return r, float((np.abs(perm) >= abs(r) - 1e-12).mean())


def ce_slope(runs) -> tuple[float, float]:
    """OLS slope of per-run validation CE on log2(rank), and its standard error (one point per seed and rank).
    The flat-region test: Part A predicts zero slope beyond the noise-floor rank."""
    x, y = np.log2(runs.budget_rank.to_numpy(float)), runs.eval_loss.to_numpy(float)
    if len(np.unique(x)) < 2 or len(y) < 3:
        return float("nan"), float("nan")
    X = np.c_[np.ones_like(x), x]
    b = np.linalg.lstsq(X, y, rcond=None)[0]
    e = y - X @ b
    return float(b[1]), float(np.sqrt(e @ e / (len(y) - 2) * np.linalg.inv(X.T @ X)[1, 1]))


class E3:
    def __init__(self, cfg: dict):
        self.cfg = cfg
        self.out = Path(cfg["out_dir"])
        for sub in ("spectra", "ranks"):
            (self.out / sub).mkdir(parents=True, exist_ok=True)
        save_json(cfg, self.out / "config.json")
        self.runs = CsvLog(self.out / "runs.csv", RUN_FIELDS)
        self.fits = CsvLog(self.out / "fits.csv", FIT_FIELDS)
        self.sigmas = CsvLog(self.out / "sigma.csv", SIGMA_FIELDS)
        self.search = CsvLog(self.out / "adalora_search.csv", SEARCH_FIELDS)
        self.tok = None

    # ------------------------------------------------------------------ helpers
    def model(self, task):
        causal = bool(TASKS[task].get("causal"))
        model, self.tok = load_model(self.cfg, causal)
        return model.to(DEVICE), causal

    @functools.lru_cache(maxsize=16)
    def data(self, task, n, half=None):
        if self.tok is None:
            self.tok = load_tokenizer(self.cfg)
        c = self.cfg
        return load_task(task, self.tok, n, c["dev_size"], c.get("eval_size"), c["max_len"], c["data_seed"], half)

    def collate(self):
        return make_collate(self.tok.pad_token_id)

    def lr(self, family: str = "lora") -> float:
        """Tuned learning rate for `family` (lora: every LoRA allocation; adalora)."""
        key = "lr" if family == "lora" else "adalora_lr"
        if self.cfg["lora"].get(key):
            return float(self.cfg["lora"][key])
        p = self.out / f"{key}.json"
        if not p.exists():
            raise SystemExit(f"No {family} learning rate: set lora.{key} or run `--stage lr` first ({p} missing).")
        d = json.loads(p.read_text())
        if d.get("scaling") != self.cfg["lora"]["scaling"]:
            raise SystemExit(f"{p} was tuned under scaling={d.get('scaling')}, config has "
                             f"{self.cfg['lora']['scaling']}: rerun `--stage lr`.")
        return float(d["lr"])

    def _record(self, task, n, seed, method, budget_rank, lr, ranks, widths, res, ev, data, log=None, params=None,
                target_triplets=None):
        tag = f"{task}_n{n}_s{seed}_{method}_b{budget_rank}"
        save_json(ranks, self.out / "ranks" / f"{tag}.json")
        params = params if params is not None else param_count([ranks[k] for k in widths], list(widths.values()))
        budget = budget_rank * sum(widths.values())
        row = dict(task=task, n=n, n_actual=data.meta["n_actual"], seed=seed, method=method, budget_rank=budget_rank,
                   lr=lr, params=params, budget=budget, budget_ratio=params / budget if budget else None,
                   target_triplets=target_triplets, eval_score=ev["score"], eval_accuracy=ev.get("accuracy"),
                   eval_f1=ev.get("f1"), eval_loss=ev.get("loss"), ranks_file=f"ranks/{tag}.json", **res)
        (log or self.runs).write(row)
        print(f"[{tag}] dev {res['dev_best']:.4f} eval {ev['score']:.4f} params {params} "
              f"({row['budget_ratio'] or 0:.3f} of budget)", flush=True)

    @staticmethod
    def _free(model):
        del model
        torch.cuda.empty_cache()

    # ------------------------------------------------------------------ LoRA / AdaLoRA runs
    def run_lora(self, task, n, seed, method, budget_rank, ranks, lr, log=None):
        set_seed(seed)
        model, causal = self.model(task)
        widths = {k: m.in_features + m.out_features for k, m in target_modules(model, self.cfg["family"]).items()}
        data = self.data(task, n)
        model = attach_lora(model, ranks, self.cfg["lora"], causal).to(DEVICE)
        res = train(model, data, self.collate(), self.cfg["train"], lr, seed, DEVICE)
        ev = evaluate(model, data.eval, self.collate(), data.meta, self.cfg["train"]["eval_batch_size"], DEVICE)
        self._record(task, n, seed, method, budget_rank, lr, ranks, widths, res, ev, data, log)
        self._free(model)

    def _adalora_start(self, task, n, budget_rank, n_modules) -> int:
        """Warm start for the triplet budget: the last accepted value for this (task, budget), preferring the
        same n; else AdaLoRA's native target_r × #modules."""
        df = pd.read_csv(self.search.path)
        df = df[(df.task == task) & (df.budget_rank == budget_rank) & (df.accepted.astype(str) == "True")]
        if len(df):
            same_n = df[df.n == n]
            return int((same_n if len(same_n) else df).target_triplets.iloc[-1])
        return budget_rank * n_modules

    def run_adalora(self, task, n, seed, budget_rank, lr, log=None):
        """AdaLoRA with its triplet budget K searched so the final allocation's parameter count is within
        ±budget_tol of P = budget_rank·Σw. The allocation is frozen at step T − tfinal; a run whose
        allocation misses is stopped right there and restarted (same seed) with a corrected K, so only
        the accepted run trains to the end. The last attempt is always kept (and flagged by budget_ratio)."""
        a = self.cfg["lora"]["adalora"]
        data = self.data(task, n)
        T = total_steps(data.meta["n_actual"], self.cfg["train"])
        tried = []
        for attempt in range(a["max_search"]):
            set_seed(seed)
            model, causal = self.model(task)
            mods = target_modules(model, self.cfg["family"])
            widths = {k: m.in_features + m.out_features for k, m in mods.items()}
            P = budget_rank * sum(widths.values())
            cap = adalora_init_r(budget_rank, self.cfg["lora"]) * len(mods)
            K = next_triplets(tried, P, cap) if tried else \
                min(cap, self._adalora_start(task, n, budget_rank, len(mods)))
            model = attach_adalora(model, list(mods), budget_rank, T, self.cfg["lora"], causal,
                                   target_triplets=K).to(DEVICE)
            fix_step = T - model.peft_config["default"].tfinal
            last = attempt == a["max_search"] - 1

            def on_step(step, model=model, widths=widths, P=P, last=last):
                model.base_model.update_and_allocate(step)
                if step == fix_step:
                    params = adalora_params(adalora_final_ranks(model, list(widths)), widths)
                    if abs(params / P - 1) > a["budget_tol"] and not last:
                        raise _BudgetMiss(params)

            log_row = dict(task=task, n=n, seed=seed, budget_rank=budget_rank, attempt=attempt, target_triplets=K,
                           budget=P)
            try:
                res = train(model, data, self.collate(), self.cfg["train"], lr, seed, DEVICE,
                            adalora_select_from=fix_step + 1, on_step=on_step)
            except _BudgetMiss as e:
                print(f"  AdaLoRA K={K}: params {e.params} = {e.params / P:.3f}·P, retrying", flush=True)
                self.search.write({**log_row, "params": e.params, "ratio": e.params / P, "accepted": False})
                tried.append((K, e.params))
                self._free(model)
                continue
            ranks = adalora_final_ranks(model, list(mods))
            params = adalora_params(ranks, widths)
            self.search.write({**log_row, "params": params, "ratio": params / P,
                               "accepted": abs(params / P - 1) <= a["budget_tol"]})
            ev = evaluate(model, data.eval, self.collate(), data.meta, self.cfg["train"]["eval_batch_size"], DEVICE)
            self._record(task, n, seed, "adalora" if log is None else "lr_tune_adalora", budget_rank, lr, ranks,
                         widths, res, ev, data, log=log, params=params, target_triplets=K)
            self._free(model)
            return

    # ------------------------------------------------------------------ stages
    def stage_lr(self):
        """Tune the LR separately for LoRA (uniform rank) and AdaLoRA on lora.lr_tune: one task and n, every
        rank in `ranks` (AdaLoRA: budget rank) × every seed. An LR with any collapsed run is disqualified; of
        the rest, the highest mean dev score over ranks and seeds wins. No grid extension: an edge winner is
        reported with a warning."""
        c = self.cfg["lora"]["lr_tune"]
        model, _ = self.model(c["task"])
        names = list(target_modules(model, self.cfg["family"]))
        self._free(model)
        families = [("lora", "lr_grid", "lr_sweep.csv", "lr.json")]
        if "adalora" in self.cfg["methods"]:
            families.append(("adalora", "adalora_lr_grid", "lr_sweep_adalora.csv", "adalora_lr.json"))
        for family, grid_key, csv_name, json_name in families:
            log = CsvLog(self.out / csv_name, RUN_FIELDS)
            grid = sorted(self.cfg["lora"][grid_key])
            done = {(float(k[0]), int(k[1]), int(k[2])) for k in log.done(["lr", "budget_rank", "seed"])}
            for lr in grid:
                for r in c["ranks"]:
                    for seed in c["seeds"]:
                        if any(np.isclose(lr, d[0]) and (r, seed) == d[1:] for d in done):
                            continue
                        if family == "lora":
                            self.run_lora(c["task"], c["n"], seed, "lr_tune", r, {k: r for k in names}, lr, log)
                        else:
                            self.run_adalora(c["task"], c["n"], seed, r, lr, log)
            df = pd.read_csv(log.path)
            df = df[df.lr.apply(lambda x: any(np.isclose(x, g) for g in grid))]
            tab = df.groupby("lr").agg(dev_mean=("dev_best", "mean"), dev_loss_mean=("dev_loss", "mean"),
                                       runs=("dev_best", "size"),
                                       collapsed=("collapsed", lambda x: int(x.astype(str).eq("True").sum())))
            tab["eligible"] = tab.collapsed == 0
            print(f"{family} LR tuning ({c['task']} n={c['n']}, ranks {c['ranks']}, seeds {c['seeds']}):\n"
                  + tab.to_string())
            ok = tab[tab.eligible]
            if not len(ok):
                raise SystemExit(f"every {family} learning rate had a collapsed run; extend {grid_key}")
            lr = float(ok.dev_mean.idxmax())
            if np.isclose(lr, grid[0]) or np.isclose(lr, grid[-1]):
                print(f"WARNING: best {family} lr {lr} is at the edge of {grid}")
            save_json(dict(lr=lr, dev_mean=float(ok.dev_mean.max()), tuned_on=c, grid=grid,
                           table=tab.reset_index().to_dict("records"),
                           scaling=self.cfg["lora"]["scaling"], lora_alpha=self.cfg["lora"]["lora_alpha"]),
                      self.out / json_name)
            print(f"best {family} lr = {lr}")

    def _spec_path(self, task, n, half=None) -> Path:
        return self.out / "spectra" / f"{task}_n{n}{'' if half is None else f'_h{half}'}.pt"

    def pilot(self, task, n, half=None) -> dict:
        """Full fine-tune pilot (Prop. B4). Cached in spectra/<task>_n<n>[_h<half>].pt.

        Σ̂ is taken at the pretrained weights and damped to Σ̂ + εI with ε = sigma_damp · tr(Σ̂)/d; its
        condition numbers go to sigma.csv. Stores the spectra of ΔW Σ̂^{1/2} (s_ft) and ΔW (s_raw), and for
        the full data also G Σ̂^{p} (s_grad) and G (s_grad_raw), plus top-k left-subspace overlaps between
        each raw/weighted pair (ov_ft, ov_grad).
        """
        path = self._spec_path(task, n, half)
        if path.exists():
            spec = _from_tensors(torch.load(path, weights_only=True))
            kp = self._kfac_path(task, n)
            if half is None and kp.exists():  # two-sided spectra from `--stage kfac`
                k = _from_tensors(torch.load(kp, weights_only=True))
                spec.update({key: k[key] for key in KFAC_ARRAYS + ("s_ft_repro", "s_raw_repro")})
            return spec
        p = self.cfg["pilot"]
        ks = self.cfg["analysis"]["overlap_ks"]
        set_seed(p["seed"])
        model, causal = self.model(task)
        mods = target_modules(model, self.cfg["family"])
        data = self.data(task, n, half)
        loader = DataLoader(data.train, batch_size=self.cfg["train"]["eval_batch_size"], collate_fn=self.collate())
        sigma, grads = collect_moments(model, mods, loader, DEVICE, with_grad=half is None)
        eigs, prev = {}, None
        for k in mods:  # q/k/v read the same input: reuse the eigendecomposition
            eigs[k] = eigs[prev] if prev is not None and torch.equal(sigma[k], sigma[prev]) else \
                sigma_eig(sigma[k], p["sigma_damp"])
            prev = k
            self.sigmas.write(dict(task=task, n=n, half="" if half is None else half, module=k, d_in=sigma[k].shape[0],
                                   **{f: eigs[k][f] for f in SIGMA_FIELDS[5:]}))
        w0 = {k: m.weight.detach().to("cpu", copy=True) for k, m in mods.items()}
        t = {**self.cfg["train"], **p.get("train", {})}
        res = train(model, data, self.collate(), t, p["lr"], p["seed"], DEVICE)
        ev = evaluate(model, data.eval, self.collate(), data.meta, t["eval_batch_size"], DEVICE)
        spec = dict(names=list(mods), d_in={k: m.in_features for k, m in mods.items()},
                    d_out={k: m.out_features for k, m in mods.items()}, n_actual=data.meta["n_actual"],
                    n_tokens=int(sum(len(x["input_ids"]) for x in data.train)), overlap_ks=list(ks),
                    full_ft=dict(**res, **{f"eval_{k}": v for k, v in ev.items()}),
                    **{key: {} for key in SPEC_ARRAYS})
        pairs = [("s_raw", "s_ft", "ov_ft", {k: m.weight.detach().cpu() - w0[k] for k, m in mods.items()}, 0.5)]
        if grads:
            pairs.append(("s_grad_raw", "s_grad", "ov_grad", grads, p["grad_weighting_power"]))
        for raw_key, w_key, ov_key, mats, power in pairs:
            for k, Wm in mats.items():
                Wr, Ww = Wm.double(), weighted_matrix(Wm, eigs[k], power)
                spec[raw_key][k] = torch.linalg.svdvals(Wr).numpy()
                spec[w_key][k] = torch.linalg.svdvals(Ww).numpy()
                spec[ov_key][k] = left_subspace_overlap(Wr, Ww, ks)
        torch.save(_to_tensors(spec), path)
        for kind in ("s_ft", "s_raw", "s_grad", "s_grad_raw"):
            for k, s in spec[kind].items():
                f = fit_power_law(s, *p["fit_range"])
                layer, typ = module_layer_type(k)
                w = spec["d_in"][k] + spec["d_out"][k]
                self.fits.write(dict(task=task, n=n, half="" if half is None else half, kind=kind, module=k,
                                     layer=layer, type=typ, d_in=spec["d_in"][k], d_out=spec["d_out"][k], w=w,
                                     C2_over_w=f["C"] ** 2 / w, **f))
        if half is None:
            widths = {k: spec["d_in"][k] + spec["d_out"][k] for k in mods}
            self._record(task, n, p["seed"], "full_ft", 0, p["lr"], {}, widths, res, ev, data,
                         params=sum(m.weight.numel() for m in mods.values()))
        self._free(model)
        return spec

    def _kfac_path(self, task, n) -> Path:
        return self.out / "spectra" / f"{task}_n{n}_kfac.pt"

    def stage_kfac(self):
        """Two-sided (K-FAC) weighting, no LoRA training. Per (task, n), re-runs the pilot exactly as `pilot`
        (same seed, data and recipe) with backward hooks: F_out = E[g gᵀ] per module (g = ∂loss/∂output per
        token, non-padding, per-example scale) is accumulated (a) in the gradient-proxy pass at W0 and (b) over
        every training step of the full fine-tune. Each F_out is damped like Σ̂ (ε = sigma_damp·tr/d). Stores
        s(F_pilot^{1/2} ΔW Σ̂^{1/2}) as s_kfac and s(F_W0^{-1/2} G Σ̂^{-1/2}) as s_grad_kfac (for squared loss in
        the K-FAC approximation, G = −F Δ* Σ at W0, so this is F^{1/2} Δ* Σ^{1/2}, as for the one-sided proxy),
        plus the re-run's s(ΔW Σ̂^{1/2}) and s(ΔW) to check it reproduces the cached pilot. Σ̂ is at W0 as in the
        pilot. Writes spectra/<task>_n<n>_kfac.pt and kfac_fout.csv (outlier share of each F_out)."""
        p = self.cfg["pilot"]
        rows = []
        for task in self.cfg["tasks"]:
            for n in self.cfg["ns"]:
                path = self._kfac_path(task, n)
                if path.exists():
                    continue
                cached = self.pilot(task, n)
                set_seed(p["seed"])
                model, _ = self.model(task)
                mods = target_modules(model, self.cfg["family"])
                data = self.data(task, n)
                loader = DataLoader(data.train, batch_size=self.cfg["train"]["eval_batch_size"],
                                    collate_fn=self.collate())
                with OutputFisher(model, mods, DEVICE) as fo:
                    sigma, grads = collect_moments(model, mods, loader, DEVICE, with_grad=True)
                f_init = fo.result()
                eigs, prev = {}, None
                for k in mods:
                    eigs[k] = eigs[prev] if prev is not None and torch.equal(sigma[k], sigma[prev]) else \
                        sigma_eig(sigma[k], p["sigma_damp"])
                    prev = k
                w0 = {k: m.weight.detach().to("cpu", copy=True) for k, m in mods.items()}
                t = {**self.cfg["train"], **p.get("train", {})}
                with OutputFisher(model, mods, DEVICE) as fo:
                    res = train(model, data, self.collate(), t, p["lr"], p["seed"], DEVICE)
                f_pilot = fo.result()
                spec = dict(names=list(mods), n_actual=data.meta["n_actual"], full_ft=res,
                            **{key: {} for key in ("s_kfac", "s_grad_kfac", "s_ft_repro", "s_raw_repro")})
                for k, m in mods.items():
                    dW = m.weight.detach().cpu() - w0[k]
                    ep, ei = sigma_eig(f_pilot[k], p["sigma_damp"]), sigma_eig(f_init[k], p["sigma_damp"])
                    spec["s_kfac"][k] = torch.linalg.svdvals(two_sided_matrix(dW, ep, 0.5, eigs[k], 0.5)).numpy()
                    spec["s_grad_kfac"][k] = torch.linalg.svdvals(
                        two_sided_matrix(grads[k], ei, -0.5, eigs[k], p["grad_weighting_power"])).numpy()
                    spec["s_ft_repro"][k] = torch.linalg.svdvals(weighted_matrix(dW, eigs[k], 0.5)).numpy()
                    spec["s_raw_repro"][k] = torch.linalg.svdvals(dW.double()).numpy()
                    layer, typ = module_layer_type(k)
                    # reproduction of the cached pilot (relative error of the top-32 singular values)
                    repro = {f"{key}_repro_err": float(np.linalg.norm(cached[key][k][:32] - spec[f"{key}_repro"][k][:32])
                                                       / np.linalg.norm(cached[key][k][:32])) for key in ("s_ft", "s_raw")}
                    for which, e in (("pilot", ep), ("init", ei)):
                        mu = e["lam"].numpy()[::-1]
                        rows.append(dict(task=task, n=n, module=k, layer=layer, type=typ, which=which,
                                         top1_frac=float(mu[0] / mu.sum()), top5_frac=float(mu[:5].sum() / mu.sum()),
                                         cond_damped=e["cond_damped"], **repro))
                torch.save(_to_tensors(spec), path)
                fp = self.out / "kfac_fout.csv"
                pd.DataFrame(rows).to_csv(fp, mode="a", header=not fp.exists(), index=False)
                rows = []
                print(f"[kfac] {task} n={n}: pilot steps {res['steps']}, dev ce {res['dev_loss']:.4f}", flush=True)
                self._free(model)

    def allocation(self, spec, method, budget_rank) -> dict[str, int]:
        names = spec["names"]
        if method == "uniform":
            return {k: budget_rank for k in names}
        w = [spec["d_in"][k] + spec["d_out"][k] for k in names]
        maxr = [min(spec["d_in"][k], spec["d_out"][k], self.cfg.get("max_rank_per_module", 10**9)) for k in names]
        r = greedy_allocate([spec[ALLOC_SPECTRUM[method]][k] for k in names], w, budget_rank * sum(w), maxr)
        return dict(zip(names, r))

    def adalora_ranks(self, task, n, seed, budget_rank) -> dict[str, int]:
        """The final per-module ranks of the AdaLoRA run at (task, n, seed, budget), for the control that trains
        them as plain LoRA under the shared protocol (separates AdaLoRA's allocation from its training)."""
        runs = pd.read_csv(self.runs.path)
        r = runs[(runs.task == task) & (runs.n == n) & (runs.seed == seed) & (runs.method == "adalora")
                 & (runs.budget_rank == budget_rank)]
        if not len(r):
            raise SystemExit(f"adalora_ranks needs the adalora run at {task} n={n} seed={seed} b={budget_rank}")
        return json.loads((self.out / r.ranks_file.iloc[-1]).read_text())

    def stage_pilot(self):
        for task in self.cfg["tasks"]:
            for n in self.cfg["ns"]:
                self.pilot(task, n)

    def stage_alloc(self):
        lr = self.lr()
        lr_ada = self.lr("adalora") if "adalora" in self.cfg["methods"] else None
        done = self.runs.done(["task", "n", "seed", "method", "budget_rank"])
        for task in self.cfg["tasks"]:
            for n in self.cfg["ns"]:
                spec = self.pilot(task, n)
                for b in self.cfg["budget_ranks"]:
                    for seed in self.cfg["seeds"]:
                        for method in self.cfg["methods"]:
                            if (task, str(n), str(seed), method, str(b)) in done:
                                continue
                            if method == "adalora":
                                self.run_adalora(task, n, seed, b, lr_ada)
                            elif method == "adalora_ranks":
                                self.run_lora(task, n, seed, method, b, self.adalora_ranks(task, n, seed, b), lr)
                            else:
                                self.run_lora(task, n, seed, method, b, self.allocation(spec, method, b), lr)

    def stage_sweep(self):
        lr = self.lr()
        done = self.runs.done(["task", "n", "seed", "method", "budget_rank"])
        for task in self.cfg["tasks"]:
            for n in self.cfg["ns"]:
                names = self.pilot(task, n)["names"]
                for r in self.cfg["sweep_ranks"]:
                    for seed in self.cfg["seeds"]:
                        if (task, str(n), str(seed), "uniform", str(r)) not in done:
                            self.run_lora(task, n, seed, "uniform", r, {k: r for k in names}, lr)

    def stage_stability(self):
        rows, alloc_rows = [], []
        k_top = self.cfg["pilot"]["fit_range"][1]
        for task in self.cfg["tasks"]:
            for n in self.cfg["stability_ns"]:
                a, b = self.pilot(task, n, half=0), self.pilot(task, n, half=1)
                for k in a["names"]:
                    sa, sb = a["s_ft"][k][:k_top], b["s_ft"][k][:k_top]
                    fa, fb = (fit_power_law(s, *self.cfg["pilot"]["fit_range"]) for s in (sa, sb))
                    rows.append(dict(task=task, n=n, module=k, C_a=fa["C"], C_b=fb["C"], alpha_a=fa["alpha"],
                                     alpha_b=fb["alpha"], logspec_corr=float(np.corrcoef(np.log(sa), np.log(sb))[0, 1]),
                                     rel_energy_diff=float(abs((sa**2).sum() - (sb**2).sum()) / (sa**2).sum())))
                w = {k: a["d_in"][k] + a["d_out"][k] for k in a["names"]}
                for br in self.cfg["budget_ranks"]:
                    ra, rb = self.allocation(a, "pilot_greedy", br), self.allocation(b, "pilot_greedy", br)
                    alloc_rows.append(dict(task=task, n=n, budget_rank=br,
                                           **alloc_agreement(ra, rb, w, br * sum(w.values()))))
        pd.DataFrame(rows).to_csv(self.out / "stability.csv", index=False)
        pd.DataFrame(alloc_rows).to_csv(self.out / "stability_alloc.csv", index=False)
        print(pd.DataFrame(alloc_rows).to_string(index=False))

    def stage_eps(self):
        """Sensitivity of the G·Σ̂^{-1/2} proxy to the damping ε = damp·tr(Σ̂)/d (no training). Recomputes Σ̂ and
        G at the pretrained weights exactly as the pilot does (same seed, data and batches), then for each damp in
        analysis.grad_damps re-allocates greedily and compares allocations across damps (and against the cached
        pilot allocation, as a reproducibility check). Also records outlier dominance of Σ̂: the share of
        tr(Σ̂) in its top-1 and top-5 eigen-directions. Writes grad_eps_alloc.csv and sigma_outliers.csv."""
        damps = self.cfg["analysis"]["grad_damps"]
        power = self.cfg["pilot"]["grad_weighting_power"]
        alloc_rows, out_rows = [], []
        for (task, n), sp in self._cached_pilots().items():
            set_seed(self.cfg["pilot"]["seed"])
            model, _ = self.model(task)
            mods = target_modules(model, self.cfg["family"])
            data = self.data(task, n)
            loader = DataLoader(data.train, batch_size=self.cfg["train"]["eval_batch_size"], collate_fn=self.collate())
            sigma, grads = collect_moments(model, mods, loader, DEVICE, with_grad=True)
            self._free(model)
            eigs, prev = {}, None
            for k in mods:
                eigs[k] = eigs[prev] if prev is not None and torch.equal(sigma[k], sigma[prev]) else sigma_eig(sigma[k])
                prev = k
                lam = eigs[k]["lam"].numpy()[::-1]
                layer, typ = module_layer_type(k)
                out_rows.append(dict(task=task, n=n, module=k, layer=layer, type=typ, d_in=len(lam),
                                     top1_frac=float(lam[0] / lam.sum()), top5_frac=float(lam[:5].sum() / lam.sum()),
                                     top5_over_uniform=float(lam[:5].sum() / lam.sum() * len(lam) / 5)))
            specs = {}
            for damp in damps:
                spec_d = {**sp, "s_grad": {}}
                for k, G in grads.items():
                    e = {**eigs[k], "eps": damp * eigs[k]["trace_over_d"]}
                    spec_d["s_grad"][k] = torch.linalg.svdvals(weighted_matrix(G, e, power)).numpy()
                specs[damp] = spec_d
            w = {k: sp["d_in"][k] + sp["d_out"][k] for k in sp["names"]}
            for b in self.cfg["budget_ranks"]:
                al = {d: self.allocation(specs[d], "grad_greedy", b) for d in damps}
                cached = self.allocation(sp, "grad_greedy", b)
                P = b * sum(w.values())
                for i, da in enumerate(damps):
                    alloc_rows.append(dict(task=task, n=n, budget_rank=b, damp_a=da, damp_b="pilot_cache",
                                           **alloc_agreement(al[da], cached, w, P)))
                    for db in damps[i + 1:]:
                        alloc_rows.append(dict(task=task, n=n, budget_rank=b, damp_a=da, damp_b=db,
                                               **alloc_agreement(al[da], al[db], w, P)))
            print(f"[eps] {task} n={n} done", flush=True)
        da, do = pd.DataFrame(alloc_rows), pd.DataFrame(out_rows)
        da.to_csv(self.out / "grad_eps_alloc.csv", index=False)
        do.to_csv(self.out / "sigma_outliers.csv", index=False)
        print(da.groupby(["budget_rank", "damp_a", "damp_b"])[["param_overlap", "rank_corr", "frac_modules_changed"]]
              .agg(["mean", "min"]).round(3).to_string())
        print(do.groupby("type")[["top1_frac", "top5_frac", "top5_over_uniform"]].median().round(3).to_string())

    # ------------------------------------------------------------------ analysis
    def _cached_pilots(self) -> dict:
        return {(t, n): self.pilot(t, n) for t in self.cfg["tasks"] for n in self.cfg["ns"]
                if self._spec_path(t, n).exists()}

    def stage_analyze(self):
        runs = pd.read_csv(self.out / "runs.csv")
        runs["collapsed"] = runs.collapsed.astype(str).eq("True")
        tab = runs.groupby(["task", "n", "method", "budget_rank"]).agg(
            ce_mean=("eval_loss", "mean"), ce_std=("eval_loss", "std"),
            eval_mean=("eval_score", "mean"), eval_std=("eval_score", "std"), seeds=("seed", "nunique"),
            collapsed=("collapsed", "sum"), params=("params", "mean"), budget_ratio=("budget_ratio", "mean"),
            n_actual=("n_actual", "first")).reset_index()
        tab.to_csv(self.out / "summary.csv", index=False)
        # collapse counts are reported, never excluded
        fixed_b = runs.budget_rank.isin(self.cfg["budget_ranks"])
        runs["block"] = np.where((runs.method == "uniform") & ~fixed_b, "sweep", "fixed budget")
        runs.loc[runs.method == "full_ft", "block"] = "pilot"
        col = runs.groupby(["block", "method"]).agg(runs=("collapsed", "size"), collapsed=("collapsed", "sum"))
        col.to_csv(self.out / "collapses.csv")
        print("collapsed runs (dev accuracy at chance after half of training):\n" + col.to_string())
        # every fixed-budget method must spend the budget to within ±budget_tol
        fixed = runs[runs.method.isin(self.cfg["methods"]) & fixed_b]
        tol = self.cfg["lora"]["adalora"]["budget_tol"]
        print("params / budget at the fixed budgets:")
        print(fixed.groupby(["method", "budget_rank"]).budget_ratio.agg(["min", "max"]).to_string())
        off = fixed[(fixed.budget_ratio - 1).abs() > tol]
        if len(off):
            print(f"WARNING: {len(off)} runs outside ±{tol:.0%} of the budget:\n"
                  f"{off[['task', 'n', 'seed', 'method', 'budget_rank', 'budget_ratio']].to_string(index=False)}")
        self.methods_vs_uniform(fixed)
        pilots = self._cached_pilots()
        taus = self.rank_prediction(runs, pilots)
        if taus:
            self.predicted_gain(fixed, pilots, taus)
        self.outlier_diagnosis(fixed, pilots)
        self.weighting_analysis(pilots)

    def methods_vs_uniform(self, fixed):
        """Each allocation method minus a reference at the same (task, n, budget, seed): cross-entropy (primary,
        lower is better) and task score (secondary). The reference is uniform, plus AdaLoRA for the
        adalora_ranks control. Collapsed runs are kept. AdaLoRA's CE is not comparable (ce_comparable = False):
        its checkpoint can only come from the last tfinal of training, after its allocation is frozen, where it
        is over-confident; compare it on score only."""
        key = ["task", "n", "budget_rank", "seed"]
        pairs = [(m, "uniform") for m in self.cfg["methods"] if m != "uniform"]
        if {"adalora", "adalora_ranks"} <= set(self.cfg["methods"]):
            pairs.append(("adalora_ranks", "adalora"))
        rows = []
        for m, ref in pairs:
            u = fixed[fixed.method == ref][key + ["eval_loss", "eval_score"]]
            d = fixed[fixed.method == m][key + ["eval_loss", "eval_score", "collapsed"]].merge(
                u, on=key, suffixes=("", "_u"))
            d["d_ce"], d["d_score"] = d.eval_loss - d.eval_loss_u, d.eval_score - d.eval_score_u
            for grp, g in [("all", d), *[(f"n={n}", g) for n, g in d.groupby("n")],
                           *[(f"b={b}", g) for b, g in d.groupby("budget_rank")]]:
                rows.append(dict(method=m, ref=ref, group=grp, pairs=len(g), ce_comparable="adalora" not in (m, ref),
                                 d_ce_mean=g.d_ce.mean(), d_ce_se=g.d_ce.std() / np.sqrt(len(g)),
                                 ce_win_rate=(g.d_ce < 0).mean(), d_score_mean=g.d_score.mean(),
                                 d_score_se=g.d_score.std() / np.sqrt(len(g)), score_win_rate=(g.d_score > 0).mean(),
                                 collapsed=int(g.collapsed.sum())))
        df = pd.DataFrame(rows)
        df.to_csv(self.out / "methods_vs_uniform.csv", index=False)
        print("method − reference, paired by (task, n, budget, seed); CE lower is better (AdaLoRA: score only):\n"
              + df[df.group == "all"].round(4).to_string(index=False))

    def _allocations(self, fixed, sp, task, n, method, b) -> list[dict]:
        """The allocations of `method` at (task, n, budget): the trained ranks files (one per seed) if the method
        was trained, else the deterministic greedy allocation from the spectra."""
        r = fixed[(fixed.task == task) & (fixed.n == n) & (fixed.method == method) & (fixed.budget_rank == b)]
        if len(r):
            return [json.loads((self.out / f).read_text()) for f in r.ranks_file]
        return [self.allocation(sp, method, b)]

    def predicted_gain(self, fixed, pilots, taus):
        """Part A/B predicted gain of an allocation over uniform at each (task, n, budget), next to the measured one.
        F_M(r) = Σ_ℓ tail_ℓ(r_ℓ) + β·Σ_ℓ r_ℓ w_ℓ, tails from pilot spectrum M, β = scale·τ_M/n (τ_M calibrated for M
        in rank_prediction on E3's own sweep; `scale` ∈ analysis.floor_scales lowers the noise floor). The ratio
        F_M(uniform)/F_M(allocation) is computed for every metric M available (s_ft = ΔW Σ̂^{1/2}, s_raw = ΔW, and
        with `--stage kfac` the two-sided s_kfac, s_grad_kfac) and every allocation method (trained: averaged over the
        seeds' ranks; untrained greedy methods: prediction only). Measured gains: uniform − method (CE) and method −
        uniform (score), mean over seeds, so positive = method better. Correlations per (M, method, scale), pooled
        over trained methods per (M, scale), with permutation p-values. `matched` marks M = the method's own spectrum.
        Also: share of each module's above-floor energy that budget min(budget_ranks) captures, per M and scale."""
        key = ["task", "n", "budget_rank", "seed"]
        scales = self.cfg["analysis"].get("floor_scales", [1.0])
        metrics = [m for m in ("s_ft", "s_raw", "s_kfac", "s_grad_kfac") if m in taus]
        own = {v: k for k, v in ALLOC_SPECTRUM.items() if k.startswith("pilot") or k.endswith("kfac")}
        methods = [m for m in ("pilot_greedy", "pilot_greedy_raw", "grad_greedy", "grad_greedy_raw", "adalora_ranks",
                               "pilot_greedy_kfac", "grad_greedy_kfac")
                   if m in set(fixed.method) or ALLOC_SPECTRUM.get(m) in metrics]
        u = fixed[fixed.method == "uniform"][key + ["eval_loss", "eval_score"]]
        d = fixed[fixed.method.isin(methods)][key + ["method", "eval_loss", "eval_score"]].merge(
            u, on=key, suffixes=("", "_u"))
        d["ce_gain"], d["score_gain"] = d.eval_loss_u - d.eval_loss, d.eval_score - d.eval_score_u
        se = lambda x: x.std() / np.sqrt(len(x))
        meas = d.groupby(["method", "task", "n", "budget_rank"]).agg(
            ce_gain=("ce_gain", "mean"), ce_gain_se=("ce_gain", se), score_gain=("score_gain", "mean"),
            score_gain_se=("score_gain", se))
        b_cap = min(self.cfg["budget_ranks"])
        rows, cap_rows = [], []
        for (task, n), sp in pilots.items():
            names = sp["names"]
            w = np.array([sp["d_in"][m] + sp["d_out"][m] for m in names])
            allocs = {(meth, b): [[a[m] for m in names] for a in self._allocations(fixed, sp, task, n, meth, b)]
                      for meth in methods for b in self.cfg["budget_ranks"]
                      if meth in set(fixed.method) or ALLOC_SPECTRUM.get(meth) in sp}
            for M in metrics:
                s = [np.sort(np.asarray(sp[M][m], float))[::-1] for m in names]
                for scale in scales:
                    beta = scale * taus[M] / sp["n_actual"]
                    for (meth, b), rs in allocs.items():
                        tu, pu = tail_energy(s, [b] * len(names)), b * float(w.sum())
                        tg = np.mean([tail_energy(s, r) for r in rs])
                        pg = np.mean([float(np.dot(r, w)) for r in rs])
                        fu, fg = tu + beta * pu, tg + beta * pg
                        mm = meas.loc[(meth, task, n, b)] if (meth, task, n, b) in meas.index else pd.Series(dtype=float)
                        rows.append(dict(spectrum=M, method=meth, matched=own.get(M) == meth, floor_scale=scale,
                                         task=task, n=n, budget_rank=b, tau=taus[M], beta=beta, F_uniform=fu,
                                         F_greedy=fg, F_ratio=fu / fg, tail_ratio=tu / tg,
                                         noise_share_uniform=beta * pu / fu, **mm.to_dict()))
                    cap_method = own.get(M)
                    if cap_method is None or (cap_method, b_cap) not in allocs:
                        continue
                    rg = allocs[(cap_method, b_cap)][0]
                    for m, x, wl, rl in zip(names, s, w, rg):
                        above = x[x ** 2 > scale * taus[M] * wl / sp["n_actual"]]
                        E = float(np.sum(above ** 2))
                        layer, typ = module_layer_type(m)
                        cap_rows.append(dict(spectrum=M, floor_scale=scale, task=task, n=n, module=m, layer=layer,
                                             type=typ, budget_rank=b_cap, r_star=len(above), above_energy=E,
                                             capture_uniform=float(np.sum(above[:b_cap] ** 2)) / E if E else np.nan,
                                             capture_greedy=float(np.sum(above[:rl] ** 2)) / E if E else np.nan,
                                             r_greedy=rl))
        df = pd.DataFrame(rows)
        df.to_csv(self.out / "predicted_gain.csv", index=False)
        corr = []
        trained = df.dropna(subset=["ce_gain"]) if "ce_gain" in df else df.iloc[:0]
        for (M, scale), gm in trained.groupby(["spectrum", "floor_scale"]):
            for meth, g in [*gm.groupby("method"), ("pooled", gm)]:
                for pred in ("F_ratio", "tail_ratio"):  # tail_ratio: β = 0, does not depend on the scale
                    if pred == "tail_ratio" and scale != scales[0]:
                        continue
                    for target in ("ce_gain", "score_gain"):
                        for kind in ("pearson", "spearman"):
                            r, p = perm_corr(np.log(g[pred]), g[target], kind)
                            corr.append(dict(spectrum=M, method=meth, matched=bool(g.matched.all()),
                                             floor_scale=scale, predictor=f"log {pred}", target=target, kind=kind,
                                             settings=len(g), r=r, p_perm=p))
        dc = pd.DataFrame(corr)
        dc.to_csv(self.out / "predicted_gain_corr.csv", index=False)
        cap = pd.DataFrame(cap_rows)
        cap.to_csv(self.out / "floor_capture.csv", index=False)
        cap["has_signal"] = cap.r_star > 0
        cap["e_uniform"] = (cap.capture_uniform * cap.above_energy).fillna(0)
        cap["e_greedy"] = (cap.capture_greedy * cap.above_energy).fillna(0)
        cs = cap.groupby(["spectrum", "floor_scale", "task", "n"]).agg(
            modules=("module", "size"), modules_with_signal=("has_signal", "sum"), r_star_max=("r_star", "max"),
            median_capture_uniform=("capture_uniform", "median"), min_capture_uniform=("capture_uniform", "min"),
            frac_fully_captured=("capture_uniform", lambda x: (x.dropna() >= 1 - 1e-12).mean()),
            above_energy=("above_energy", "sum"), e_uniform=("e_uniform", "sum"), e_greedy=("e_greedy", "sum"))
        cs["energy_share_uniform"] = cs.e_uniform / cs.above_energy.where(cs.above_energy > 0)
        cs["energy_share_greedy"] = cs.e_greedy / cs.above_energy.where(cs.above_energy > 0)
        cs = cs.drop(columns=["e_uniform", "e_greedy"]).reset_index()
        cs.to_csv(self.out / "floor_capture_summary.csv", index=False)
        print("taus (calibrated on E3's own sweep): " + ", ".join(f"{k}={v:.4g}" for k, v in taus.items()))
        print("predicted gain F_M(uniform)/F_M(method) − 1 (%), range over settings, by n:\n"
              + df.assign(g=100 * (df.F_ratio - 1)).groupby(["spectrum", "method", "floor_scale", "n"]).g
              .agg(["min", "max"]).round(2).unstack("n").to_string())
        sel = dc[(dc.kind == "spearman") & (dc.target == "ce_gain")]
        print("Spearman of log F ratio with the measured CE gain (permutation p, 10k):\n"
              + sel.pivot_table(index=["spectrum", "method", "predictor"], columns="floor_scale",
                                values=["r", "p_perm"]).round(3).to_string())
        print(f"above-floor energy captured at budget {b_cap}:\n" + cs.round(3).to_string(index=False))

    def outlier_diagnosis(self, fixed, pilots):
        """Where each method puts its rank relative to outlier-dominated inputs: modules whose top-5 Σ̂
        eigen-directions hold > 50% of tr(Σ̂) (sigma_outliers.csv, from the eps stage). Uses the allocations
        actually trained (ranks files), averaged over seeds. Also pilot_greedy vs pilot_greedy_raw per module."""
        p = self.out / "sigma_outliers.csv"
        if not p.exists():
            print("no sigma_outliers.csv (run --stage eps); skipping the outlier diagnosis")
            return
        out = pd.read_csv(p)
        out["outlier"] = out.top5_frac > 0.5
        flag = out.set_index(["task", "n", "module"]).sort_index()
        rows, mod_rows = [], []
        entries = [(r, json.loads((self.out / r.ranks_file).read_text()))
                   for r in fixed[fixed.method != "full_ft"].itertuples()]
        Row = __import__("collections").namedtuple("Row", "task n budget_rank seed method")
        for (task, n), sp in pilots.items():  # untrained (K-FAC) greedy allocations: deterministic, seed 0
            for meth in ("pilot_greedy_kfac", "grad_greedy_kfac"):
                if ALLOC_SPECTRUM[meth] in sp and meth not in set(fixed.method):
                    entries += [(Row(task, n, b, fixed.seed.min(), meth), self.allocation(sp, meth, b))
                                for b in self.cfg["budget_ranks"]]
        for r, ranks in entries:
            f, sp = flag.loc[(r.task, r.n)], pilots[(r.task, r.n)]
            o = f.outlier.reindex(list(ranks)).fillna(False).to_numpy(bool)
            rk = np.array(list(ranks.values()), float)
            w = np.array([sp["d_in"][m] + sp["d_out"][m] for m in ranks], float)
            rows.append(dict(task=r.task, n=r.n, budget_rank=r.budget_rank, seed=r.seed, method=r.method,
                             outlier_modules=float(o.mean()), rank_share=rk[o].sum() / rk.sum(),
                             param_share=(rk * w)[o].sum() / (rk * w).sum()))
            if r.method in ("pilot_greedy", "pilot_greedy_raw", "pilot_greedy_kfac") and r.seed == fixed.seed.min():
                for (m, k), ob, tf in zip(ranks.items(), o, f.top5_frac.reindex(list(ranks))):
                    layer, typ = module_layer_type(m)
                    mod_rows.append(dict(task=r.task, n=r.n, budget_rank=r.budget_rank, method=r.method, module=m,
                                         layer=layer, type=typ, top5_frac=tf, outlier=ob, rank=k))
        df = pd.DataFrame(rows).groupby(["task", "n", "budget_rank", "method"]).mean(numeric_only=True).drop(
            columns="seed").reset_index()
        df.to_csv(self.out / "outlier_share.csv", index=False)
        dm = pd.DataFrame(mod_rows).pivot_table(index=["task", "n", "budget_rank", "module", "layer", "type",
                                                       "top5_frac", "outlier"], columns="method",
                                                values="rank").reset_index()
        dm["diff"] = dm.pilot_greedy - dm.pilot_greedy_raw
        dm.to_csv(self.out / "pilot_vs_raw_modules.csv", index=False)
        # does the extra outlier share of pilot_greedy over pilot_greedy_raw track its extra CE (paired by seed)?
        key = ["task", "n", "budget_rank"]
        sh = df.pivot_table(index=key, columns="method", values="rank_share")
        per = fixed[fixed.method.isin(["pilot_greedy", "pilot_greedy_raw"])].pivot_table(
            index=key + ["seed"], columns="method", values=["eval_loss", "eval_score"])
        d = pd.DataFrame(dict(d_ce=per.eval_loss.pilot_greedy - per.eval_loss.pilot_greedy_raw,
                              d_score=per.eval_score.pilot_greedy - per.eval_score.pilot_greedy_raw)).groupby(key).mean()
        d["d_outlier_share"] = sh.pilot_greedy - sh.pilot_greedy_raw
        d.reset_index().to_csv(self.out / "outlier_vs_loss.csv", index=False)
        print("pilot_greedy − pilot_greedy_raw: outlier rank share vs CE / score, by n:\n"
              + d.groupby("n").mean().round(4).to_string()
              + "\ncorr(d_outlier_share, d_ce) = {:.3f} (permutation p = {:.3f}) over {} settings".format(
                  *perm_corr(d.d_outlier_share, d.d_ce), len(d)))
        print("share of rank / parameters in outlier-dominated modules (top-5 Σ̂ directions > 50% of trace):\n"
              + df.pivot_table(index=["n", "budget_rank"], columns="method", values="rank_share").round(3).to_string())
        print("pilot_greedy − pilot_greedy_raw rank by module type (mean over layers and tasks):\n"
              + dm.groupby(["n", "budget_rank", "type"])[[c for c in ("pilot_greedy", "pilot_greedy_raw",
                                                                      "pilot_greedy_kfac", "diff") if c in dm]].mean()
              .round(2).to_string())

    def rank_prediction(self, runs, pilots):
        """Part A on the uniform sweep, with held-out cross-entropy as the metric. The rule's uniform rank is
        r̂ = argmin_r Σ_ℓ tail_ℓ(r) + (τ/n) r Σ_ℓ w_ℓ (tail_ℓ from s(ΔW_ℓ Σ̂_ℓ^{1/2})); per module, direction i
        clears the noise floor iff s_{ℓ,i}² > τ w_ℓ / n (Part A's r*_ℓ). τ is calibrated once, so that r̂ matches
        the onset of the flat region at one (task, n), and tested elsewhere. The flat region is the set of swept
        ranks whose mean CE is within one standard error (over seeds) of the minimum; its onset r_flat is the
        smallest such rank. n = training examples (primary) or tokens."""
        ranks = sorted(self.cfg["sweep_ranks"])
        sweep = runs[(runs.method == "uniform") & runs.budget_rank.isin(ranks)]
        g = sweep.groupby(["task", "n", "budget_rank"])
        curves = pd.DataFrame(dict(ce=g.eval_loss.mean(), se=g.eval_loss.std() / np.sqrt(g.size()),
                                   score=g.eval_score.mean(), collapsed=g.collapsed.sum())).fillna({"se": 0})
        keys = [k for k in pilots if k in curves.index.droplevel(2) and set(curves.loc[k].index) == set(ranks)]
        cal = self.cfg["rank_prediction"]["calibrate"]
        cal_key = (cal["task"], cal["n"])
        if cal_key not in keys:
            print(f"calibration setting {cal_key} has no complete sweep yet; skipping rank prediction")
            return
        flat = {}
        for k in keys:
            c = curves.loc[k]
            tol = float(c.se.loc[c.ce.idxmin()])
            fr = c.index[c.ce <= c.ce.min() + tol]
            flat[k] = dict(best_r=int(c.ce.idxmin()), tol=tol, r_flat=int(fr.min()), flat=set(int(r) for r in fr))
        rows, curve_rows = [], []
        for unit in ("examples", "tokens"):
            prob = {k: ([pilots[k]["s_ft"][m] for m in pilots[k]["names"]],
                        [pilots[k]["d_in"][m] + pilots[k]["d_out"][m] for m in pilots[k]["names"]],
                        pilots[k]["n_actual"] if unit == "examples" else pilots[k]["n_tokens"]) for k in keys}
            tau = calibrate_tau(*prob[cal_key], flat[cal_key]["r_flat"], ranks)
            if unit == "examples":
                sp = pilots[cal_key]
                taus = {M: calibrate_tau([sp[M][m] for m in sp["names"]], prob[cal_key][1], sp["n_actual"],
                                         flat[cal_key]["r_flat"], ranks)
                        for M in ("s_ft", "s_raw", "s_kfac", "s_grad_kfac") if M in sp}
            for k in keys:
                s, w, n_eff = prob[k]
                c, f = curves.loc[k], flat[k]
                pr = predict_uniform_rank(s, w, tau / n_eff, ranks)
                # per-module Part A ranks and the signal energy (above the floor) left beyond each swept rank
                srt = [np.sort(np.asarray(x, float))[::-1] for x in s]
                above = [x[x ** 2 > tau * wl / n_eff] for x, wl in zip(srt, w)]
                r_star = np.array([len(a) for a in above])
                sig = sum(float(np.sum(a ** 2)) for a in above)
                first_floor = int(next((r for r in ranks if r >= np.quantile(r_star, 0.9)), ranks[-1]))
                beyond = [r for r in ranks if r >= first_floor]
                slope, slope_se = ce_slope(sweep[(sweep.task == k[0]) & (sweep.n == k[1])
                                                 & sweep.budget_rank.isin(beyond)])
                for r in ranks:
                    curve_rows.append(dict(unit=unit, task=k[0], n=k[1], rank=r, ce=c.ce.loc[r], ce_se=c.se.loc[r],
                                           score=c.score.loc[r], collapsed=int(c.collapsed.loc[r]),
                                           in_flat=r in f["flat"], frac_modules_above_floor=float((r_star >= r).mean()),
                                           signal_energy_beyond=sum(float(np.sum(a[r:] ** 2)) for a in above) / sig
                                           if sig else 0.0))
                rows.append(dict(unit=unit, task=k[0], n=k[1], n_eff=n_eff, tau=tau, calibration=k == cal_key,
                                 best_r=f["best_r"], r_flat=f["r_flat"], tol=f["tol"], pred_r=pr,
                                 log2_err=float(np.log2(pr / f["r_flat"])), pred_in_flat=pr in f["flat"],
                                 ce_regret=float(c.ce.loc[pr] - c.ce.min()), best_ce=float(c.ce.min()),
                                 score_at_pred=float(c.score.loc[pr]), best_score=float(c.score.max()),
                                 r_star_median=float(np.median(r_star)), r_star_p90=float(np.quantile(r_star, 0.9)),
                                 floor_rank=first_floor, flat_beyond_floor=all(r in f["flat"] for r in beyond),
                                 ce_gain_beyond_floor=float(c.ce.loc[first_floor] - c.ce.loc[beyond].min()),
                                 slope_beyond_floor=slope, slope_se=slope_se,
                                 flat_by_slope=bool(abs(slope) <= 2 * slope_se)))
        df = pd.DataFrame(rows)
        df.to_csv(self.out / "rank_prediction.csv", index=False)
        pd.DataFrame(curve_rows).to_csv(self.out / "flat_region.csv", index=False)
        held = df[~df.calibration].groupby("unit").agg(
            settings=("task", "size"), mean_abs_log2_err=("log2_err", lambda x: x.abs().mean()),
            exact=("log2_err", lambda x: (x == 0).mean()), pred_in_flat=("pred_in_flat", "mean"),
            mean_ce_regret=("ce_regret", "mean"), max_ce_regret=("ce_regret", "max"),
            flat_beyond_floor=("flat_beyond_floor", "mean"), flat_by_slope=("flat_by_slope", "mean"))
        held.to_csv(self.out / "rank_prediction_heldout.csv")
        print(df.drop(columns=["n_eff"]).round(4).to_string(index=False))
        print("held-out:\n" + held.round(4).to_string())
        return taus

    def weighting_analysis(self, pilots):
        """Per module: ΔW vs ΔW Σ̂^{1/2} (and G vs G Σ̂^{p}): effective rank, 90%-energy rank, top-k left
        singular subspace overlap; and how much the greedy allocation changes when the weighting is dropped."""
        rows, alloc_rows = [], []
        for (task, n), sp in pilots.items():
            for m in sp["names"]:
                layer, typ = module_layer_type(m)
                for kind, raw, wt, ov in (("ft", "s_raw", "s_ft", "ov_ft"), ("grad", "s_grad_raw", "s_grad", "ov_grad"),
                                          ("ft_kfac", "s_raw", "s_kfac", None),
                                          ("grad_kfac", "s_grad_raw", "s_grad_kfac", None)):
                    if m not in sp.get(raw, {}) or m not in sp.get(wt, {}):
                        continue
                    rows.append(dict(task=task, n=n, module=m, layer=layer, type=typ, kind=kind,
                                     effrank_raw=effective_rank(sp[raw][m]), effrank_weighted=effective_rank(sp[wt][m]),
                                     r90_raw=energy_rank(sp[raw][m]), r90_weighted=energy_rank(sp[wt][m]),
                                     **({f"overlap_k{k}": float(v) for k, v in zip(sp["overlap_ks"], sp[ov][m])}
                                        if ov else {})))
            w = {m: sp["d_in"][m] + sp["d_out"][m] for m in sp["names"]}
            for b in self.cfg["budget_ranks"]:
                al = {meth: self.allocation(sp, meth, b) for meth, key in ALLOC_SPECTRUM.items() if sp.get(key)}
                if sp.get("s_ft_repro"):  # the kfac stage's re-run of the pilot: one-sided allocations from its ΔW
                    rerun = {**sp, "s_ft": sp["s_ft_repro"], "s_raw": sp["s_raw_repro"]}
                    al["pilot_greedy_rerun"] = self.allocation(rerun, "pilot_greedy", b)
                    al["pilot_greedy_raw_rerun"] = self.allocation(rerun, "pilot_greedy_raw", b)
                for x, y in (("pilot_greedy", "pilot_greedy_raw"), ("grad_greedy", "grad_greedy_raw"),
                             ("pilot_greedy", "grad_greedy"), ("pilot_greedy", "grad_greedy_raw"),
                             ("pilot_greedy_kfac", "pilot_greedy_raw"), ("pilot_greedy_kfac", "pilot_greedy"),
                             ("grad_greedy_kfac", "grad_greedy"), ("grad_greedy_kfac", "grad_greedy_raw"),
                             ("pilot_greedy_kfac", "grad_greedy_kfac"),
                             # re-run noise baseline, and K-FAC vs the one-sided allocations of the same re-run
                             ("pilot_greedy", "pilot_greedy_rerun"), ("pilot_greedy_raw", "pilot_greedy_raw_rerun"),
                             ("pilot_greedy_kfac", "pilot_greedy_rerun"),
                             ("pilot_greedy_kfac", "pilot_greedy_raw_rerun")):
                    if x in al and y in al:
                        alloc_rows.append(dict(task=task, n=n, budget_rank=b, a=x, b=y,
                                               **alloc_agreement(al[x], al[y], w, b * sum(w.values()))))
        df, da = pd.DataFrame(rows), pd.DataFrame(alloc_rows)
        df.to_csv(self.out / "weighting.csv", index=False)
        da.to_csv(self.out / "weighting_alloc.csv", index=False)
        if len(df):
            cols = ["effrank_raw", "effrank_weighted"] + [c for c in df.columns if c.startswith("overlap_k")]
            print(df.groupby(["kind", "type"])[cols].median().round(3).to_string())
        if len(da):
            print(da.groupby(["a", "b", "budget_rank"])[["param_overlap", "rank_corr", "frac_modules_changed"]]
                  .mean().round(3).to_string())
            k = da[da.a == "pilot_greedy_kfac"].groupby("b").param_overlap.agg(["mean", "min", "max"])
            if {"pilot_greedy_raw", "pilot_greedy"} <= set(k.index):
                train_it = bool((k.loc[["pilot_greedy_raw", "pilot_greedy"], "mean"] < 0.7).all())
                print("pilot_greedy_kfac parameter overlap over all (task, n, budget):\n" + k.round(3).to_string()
                      + f"\ntrain pilot_greedy_kfac (mean overlap < 0.70 with both pilot_greedy_raw and pilot_greedy): "
                      + ("YES" if train_it else "no"))


STAGES = ["lr", "pilot", "alloc", "sweep", "stability", "eps", "kfac", "analyze"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--config", default="configs/e3_roberta.yaml")
    ap.add_argument("--stage", nargs="+", default=STAGES, choices=STAGES)
    ap.add_argument("--set", nargs="*", default=[], help="overrides, e.g. tasks=[sst2] seeds=[0]")
    args = ap.parse_args()
    exp = E3(load_config(args.config, args.set))
    for st in args.stage:
        print(f"=== stage {st}", flush=True)
        getattr(exp, f"stage_{st}")()


if __name__ == "__main__":
    main()
