"""E2: multi-layer synthetic check of Part B (greedy s²/w allocation, envelope rule, pilot rule, B2)."""

from __future__ import annotations

import argparse
from pathlib import Path

import numpy as np
import pandas as pd

from .allocation import (
    b2_ratio, envelope_allocate, exact_allocate, greedy_allocate, param_count, random_allocate, tail_energy, uniform_allocate,
)
from .rrr import block_rrr, ols, weighted_risk
from .synthetic import make_layer, sample
from .utils import load_config, ranks_to_str, rng_for, save_json


def make_problem(cfg, C, alphas, seed):
    rng = rng_for(seed, 999)
    return [make_layer(d, cfg["d_out"], c, a, cfg["cov_decay"], rng, cfg.get("basis", "random"))
            for d, c, a in zip(cfg["d_ins"], C, alphas)]


def pilot_fit(Xs, Y) -> list[dict]:
    """Prop. B4 pilot: a joint full-rank OLS fit; per block, the singular values of Δ̂_ℓ Σ̂_ℓ^{1/2} and two
    estimates of the noise variance τ² of the entries of the whitened error (Δ̂_ℓ − Δ*_ℓ) Σ̂_ℓ^{1/2}:
    tau2_naive = σ̂²/n, and tau2_eff = σ̂² tr([(XᵀX)^{-1}]_ℓℓ Σ̂_ℓ)/d_ℓ, the joint fit's actual per-block noise
    (≈ σ̂²/(n − Σ_{k≠ℓ} d_k) for independent blocks, about 2× tau2_naive at n=1000 here). σ̂² is the residual
    variance with n − Σd degrees of freedom per output."""
    X = np.hstack(Xs)
    n, p = X.shape
    Ginv = np.linalg.inv(X.T @ X)
    D = (Ginv @ (X.T @ Y)).T
    sig2 = float(((Y - X @ D.T) ** 2).sum() / (Y.shape[1] * (n - p)))
    out, start = [], 0
    for Xl in Xs:
        d = Xl.shape[1]
        sl = slice(start, start + d)
        start += d
        S = Xl.T @ Xl / n
        lam, Q = np.linalg.eigh(S)
        s = np.linalg.svd(D[:, sl] @ (Q * np.sqrt(np.clip(lam, 0, None))) @ Q.T, compute_uv=False)
        out.append(dict(s=s, d_in=d, d_out=Y.shape[1], tau2_naive=sig2 / n,
                        tau2_eff=sig2 * float(np.trace(Ginv[sl, sl] @ S)) / d))
    return out


def debias(s, tau2, d_in, d_out, mode="subtract"):
    """Remove the noise bulk from pilot singular values. subtract: ŝ² ← max(ŝ² − τ²(√d_in + √d_out)², 0)
    (the squared bulk edge). gd: Gavish–Donoho Frobenius-optimal shrinkage, with y = ŝ/(τ√M), β = m/M:
    η(y) = √((y² − β − 1)² − 4β)/y above the edge 1 + √β, else 0."""
    s = np.asarray(s, dtype=float)
    if mode == "subtract":
        return np.sqrt(np.clip(s**2 - tau2 * (np.sqrt(d_in) + np.sqrt(d_out)) ** 2, 0, None))
    M, m = max(d_in, d_out), min(d_in, d_out)
    b, scale = m / M, np.sqrt(tau2 * M)
    y = s / scale
    eta = np.sqrt(np.clip((y**2 - b - 1) ** 2 - 4 * b, 0, None)) / np.maximum(y, 1e-300)
    return np.where(y > 1 + np.sqrt(b), eta, 0.0) * scale


def greedy_then_fill(primary, fallback, widths, budget, max_ranks) -> list[int]:
    """Greedy on `primary` over its nonzero directions only; any budget left is then spent greedily on
    `fallback` (continuing each layer's prefix). Used to spend a fixed budget after debiasing."""
    r1 = greedy_allocate(primary, widths, budget, max_ranks, min_score=0.0)
    left = budget - param_count(r1, widths)
    rest = greedy_allocate([np.sort(f)[::-1][r:] for f, r in zip(fallback, r1)], widths, left,
                           [m - r for m, r in zip(max_ranks, r1)])
    return [a + b for a, b in zip(r1, rest)]


def budget_for(frac, dense, widths) -> int:
    """frac × dense parameter count, rounded to a multiple of Σw so a uniform rank spends it exactly."""
    return max(1, round(frac * dense / sum(widths))) * int(sum(widths))


def fit_and_score(layers, Xs, Y, ranks, cfg):
    deltas, info = block_rrr(Xs, Y, ranks, **cfg["bcd"])
    risk = sum(weighted_risk(d, L.delta_star, L.sigma_half) for d, L in zip(deltas, layers))
    return risk, info


def allocations(cfg, layers, Xs, Y, budget, C, alphas, rng) -> dict[str, list[int]]:
    widths = [L.d_in + L.d_out for L in layers]
    maxr = [min(L.d_in, L.d_out) for L in layers]
    out = {
        "uniform": uniform_allocate(widths, budget, maxr),
        "oracle_greedy": greedy_allocate([L.s for L in layers], widths, budget, maxr),
        "envelope": envelope_allocate(C, alphas, widths, budget, maxr),
    }
    pil = pilot_fit(Xs, Y)
    plain = [b["s"] for b in pil]
    mode = cfg.get("pilot_debias", "subtract")
    deb = {t: [debias(b["s"], b[t], b["d_in"], b["d_out"], mode) for b in pil] for t in ("tau2_naive", "tau2_eff")}
    out["pilot_greedy"] = greedy_allocate(plain, widths, budget, maxr)
    # debiased pilots; the fixed-budget variants spend leftover budget on the plain pilot's order
    out["pilot_debiased_naive"] = greedy_then_fill(deb["tau2_naive"], plain, widths, budget, maxr)
    out["pilot_debiased"] = greedy_then_fill(deb["tau2_eff"], plain, widths, budget, maxr)
    # ... and one that stops where the debiased spectrum hits zero (spends ≤ P: Part A's non-binding case)
    out["pilot_debiased_stop"] = greedy_allocate(deb["tau2_eff"], widths, budget, maxr, min_score=0.0)
    for k in range(cfg["random_draws"]):
        out[f"random/{k}"] = random_allocate(widths, budget, maxr, rng)
    return out


def run_main(cfg, out: Path):
    widths = [d + cfg["d_out"] for d in cfg["d_ins"]]
    dense = sum(d * cfg["d_out"] for d in cfg["d_ins"])
    rows = []
    for seed in cfg["seeds"]:
        layers = make_problem(cfg, cfg["C"], cfg["alphas"], seed)
        for n in cfg["ns"]:
            Xs, Y = sample(layers, n, cfg["noise"], rng_for(seed, n))
            for bf in cfg["budget_fracs"]:
                budget = budget_for(bf, dense, widths)
                allocs = allocations(cfg, layers, Xs, Y, budget, cfg["C"], cfg["alphas"], rng_for(seed, n, int(bf * 1000)))
                for name, ranks in allocs.items():
                    risk, info = fit_and_score(layers, Xs, Y, ranks, cfg)
                    method, _, draw = name.partition("/")
                    rows.append(dict(n=n, seed=seed, budget_frac=bf, budget=budget, method=method, draw=draw or 0,
                                     ranks=ranks_to_str(ranks), params=param_count(ranks, widths), risk=risk,
                                     tail=tail_energy([L.s for L in layers], ranks), **info))
                print(f"seed={seed} n={n} P={bf:.0%} " + " ".join(
                    f"{r['method']}={r['risk']:.3f}" for r in rows[-len(allocs):] if r["draw"] in (0, "0")))
    df = pd.DataFrame(rows)
    df.to_csv(out / "allocations.csv", index=False)
    return df


def run_hetero(cfg, out: Path):
    """B2 check. Per h, three ratios of uniform to optimal: the B2 formula (continuous envelope), the exact
    discrete ratio of noise-free tail sums at the uniform vs the exact optimal integer allocation (DP), and the
    measured ERM risk ratio (greedy allocation, plus the exact one where it differs). All layers share
    α = hetero.alpha. Layers whose exact optimal rank sits at a boundary (r ≤ 1 or r = m_ℓ = min(d_in, d_out))
    are flagged: the continuous B2 derivation assumes interior ranks."""
    h = cfg["hetero"]
    widths = np.array([d + cfg["d_out"] for d in cfg["d_ins"]], float)
    budget = int(h["uniform_rank"] * widths.sum())
    alphas = [h["alpha"]] * len(widths)  # a common α: the setting B2 is stated for
    rows = []
    for hv in h["hs"]:
        a = h["g"] * widths * hv ** np.asarray(h["u"], float)
        C = np.sqrt(a)
        for seed in h["seeds"]:
            layers = make_problem(cfg, C, alphas, seed)
            Xs, Y = sample(layers, h["n"], cfg["noise"], rng_for(seed, h["n"], 7))
            spectra, maxr = [L.s for L in layers], [min(L.d_in, L.d_out) for L in layers]
            w = widths.astype(int)
            r_u = uniform_allocate(w, budget, maxr)
            r_o = greedy_allocate(spectra, w, budget, maxr)
            r_x = exact_allocate(spectra, w, budget, maxr)
            risk_u, _ = fit_and_score(layers, Xs, Y, r_u, cfg)
            risk_o, _ = fit_and_score(layers, Xs, Y, r_o, cfg)
            risk_x = risk_o if r_x == r_o else fit_and_score(layers, Xs, Y, r_x, cfg)[0]
            flags = [f"L{l}:r={r}" + ("=m" if r >= m else "") for l, (r, m) in enumerate(zip(r_x, maxr))
                     if r <= 1 or r >= m]
            rows.append(dict(h=hv, seed=seed, alpha=h["alpha"], common_alpha=len(set(alphas)) == 1,
                             heterogeneity=float(np.max(a / widths) / np.min(a / widths)),
                             b2_formula=b2_ratio(a, widths, h["alpha"]),
                             exact_discrete_ratio=tail_energy(spectra, r_u) / tail_energy(spectra, r_x),
                             noise_free_ratio=tail_energy(spectra, r_u) / tail_energy(spectra, r_o),
                             measured_ratio=risk_u / risk_o, measured_ratio_exact=risk_u / risk_x,
                             risk_uniform=risk_u, risk_greedy=risk_o, risk_exact=risk_x,
                             ranks_uniform=ranks_to_str(r_u), ranks_greedy=ranks_to_str(r_o),
                             ranks_exact=ranks_to_str(r_x), boundary_layers=" ".join(flags)))
        last = rows[-len(h["seeds"]):]
        print(f"h={hv}: B2={last[0]['b2_formula']:.3f} exact discrete={last[0]['exact_discrete_ratio']:.3f} "
              f"measured={np.mean([r['measured_ratio'] for r in last]):.3f} ranks*={last[0]['ranks_exact']} "
              f"boundary: {last[0]['boundary_layers'] or 'none'}")
    df = pd.DataFrame(rows)
    df.to_csv(out / "hetero.csv", index=False)
    return df


def run(cfg: dict) -> Path:
    out = Path(cfg["out_dir"])
    out.mkdir(parents=True, exist_ok=True)
    save_json(cfg, out / "config.json")
    run_main(cfg, out)
    run_hetero(cfg, out)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--config", default="configs/e2.yaml")
    ap.add_argument("--set", nargs="*", default=[], help="overrides, e.g. seeds=[0] ns=[1000]")
    args = ap.parse_args()
    run(load_config(args.config, args.set))


if __name__ == "__main__":
    main()
