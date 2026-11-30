"""E1: single-layer synthetic check of Part A (best rank vs n, threshold rule, weighted spectrum)."""

from __future__ import annotations

import argparse
import itertools
from pathlib import Path

import numpy as np
import pandas as pd

from .allocation import continuous_rank, predict_rank
from .rrr import rrr_risk_path, svd_truncation_risk_path, ols
from .synthetic import make_layer, sample
from .utils import load_config, rng_for, save_json


def choose_C(cfg: dict) -> dict[float, float]:
    """C_α so the nominal predicted rank r*(n) = #{i : C² i^{-2α} > c0 σ²(d_in+d_out)/n} (c0 = `C_rule.c0`)
    lies in [r_lo, r_hi_frac·min(d_in, d_out)] over the whole n grid.

    Rule: the continuous r*(n) = (C² n / (c0 σ² w))^{1/(2α)} is centred geometrically in [r_lo, r_hi] at the
    geometric middle of the n grid, i.e. r*(√(n_min n_max)) = √(r_lo r_hi). This is feasible iff
    (n_max/n_min)^{1/(2α)} ≤ r_hi/r_lo; it raises otherwise, and checks the integer r* at every n.
    An explicit `C` (a number or an {α: C} dict) is used as given, but still checked.
    """
    rule = cfg["C_rule"]
    w, k = cfg["d_in"] + cfg["d_out"], min(cfg["d_in"], cfg["d_out"])
    lo, hi = rule["r_lo"], rule["r_hi_frac"] * k
    scale = rule["c0"] * cfg["noise"] ** 2 * w
    n_geo = np.sqrt(min(cfg["ns"]) * max(cfg["ns"]))
    out = {}
    for a in cfg["alphas"]:
        given = cfg.get("C", "auto")
        if given == "auto":
            C = np.sqrt(lo * hi) ** a * np.sqrt(scale / n_geo)
        else:
            C = given[a] if isinstance(given, dict) else given
        s = C * np.arange(1, k + 1, dtype=float) ** (-a)
        r = [predict_rank(s, scale / n) for n in cfg["ns"]]
        if min(r) < lo or max(r) > hi:
            raise ValueError(f"α={a}, C={C:.3f}: nominal r* over n = {r} leaves [{lo}, {hi:g}]")
        print(f"α={a}: C={C:.4f}, nominal r* over n = {r}")
        out[a] = float(C)
    return out


def simulate(cfg: dict) -> tuple[pd.DataFrame, dict]:
    """Risk-vs-rank curves for every (basis, α, seed, n). Also returns the spectra of M* and Δ*.

    Columns: risk_rrr (RRR = weighted truncation), risk_svd_ols (truncated SVD of Δ̂_OLS, unweighted),
    bias_weighted / bias_unweighted (noise-free truncation of Δ*Σ^{1/2} / of Δ*).
    """
    rows, spectra = [], {}
    Cs = choose_C(cfg)
    combos = itertools.product(enumerate(cfg["bases"]), enumerate(cfg["alphas"]), cfg["seeds"])
    for (bi, basis), (ai, alpha), seed in combos:
        layer = make_layer(cfg["d_in"], cfg["d_out"], Cs[alpha], alpha, cfg["cov_decay"], rng_for(seed, bi, ai), basis)
        spectra[(basis, alpha, seed)] = (layer.s, np.linalg.svd(layer.delta_star, compute_uv=False))
        bias_w = np.concatenate([np.cumsum((layer.s**2)[::-1])[::-1], [0.0]])
        bias_u = svd_truncation_risk_path(layer.delta_star, layer.delta_star, layer.sigma_half)
        for n in cfg["ns"]:
            (X,), Y = sample([layer], n, cfg["noise"], rng_for(seed, bi, ai, n))
            risk = rrr_risk_path(X, Y, layer.delta_star, layer.sigma_half)
            risk_svd = svd_truncation_risk_path(ols(X, Y), layer.delta_star, layer.sigma_half)
            for r in range(min(layer.d_in, layer.d_out) + 1):
                rows.append(dict(basis=basis, alpha=alpha, n=n, seed=seed, r=r, risk_rrr=risk[r],
                                 risk_svd_ols=risk_svd[r], bias_weighted=bias_w[r], bias_unweighted=bias_u[r]))
    return pd.DataFrame(rows), spectra


def _fit_c(best, spectra_list, ns, scale, grid):
    """Pick c minimizing mean |log((r_pred+1)/(r_best+1))| on the calibration runs."""
    def err(c):
        return np.mean([abs(np.log((predict_rank(s, c * scale / n) + 1) / (b + 1)))
                        for b, s, n in zip(best, spectra_list, ns)])
    errs = [err(c) for c in grid]
    return float(grid[int(np.argmin(errs))])


def analyze(cfg: dict, curves: pd.DataFrame, spectra: dict) -> tuple[pd.DataFrame, pd.DataFrame, dict]:
    """Best ranks, threshold-rule predictions (c fit once per basis on `calibrate_alpha`), slopes."""
    scale = cfg["noise"] ** 2 * (cfg["d_in"] + cfg["d_out"])
    k = min(cfg["d_in"], cfg["d_out"])
    grid = np.geomspace(cfg["c_grid"]["lo"], cfg["c_grid"]["hi"], cfg["c_grid"]["num"])
    keys = ["basis", "alpha", "n", "seed"]
    summ = []
    for key, df in curves.groupby(keys):
        df = df.set_index("r")
        summ.append(dict(zip(keys, key), best_r=int(df.risk_rrr.idxmin()), best_risk=df.risk_rrr.min(),
                         best_r_svd=int(df.risk_svd_ols.idxmin()), best_risk_svd=df.risk_svd_ols.min()))
    summ = pd.DataFrame(summ)
    summ["calibration"] = summ.alpha == cfg["calibrate_alpha"]
    risk_at = curves.set_index(keys + ["r"]).risk_rrr

    cs, parts = {}, []
    for basis, sb in summ.groupby("basis"):
        sb = sb.copy()
        cal = sb[sb.calibration]
        for name, j in (("w", 0), ("u", 1)):  # w: spectrum of Δ*Σ^{1/2}; u: spectrum of Δ*
            c = _fit_c(cal.best_r, [spectra[(basis, a, s)][j] for a, s in zip(cal.alpha, cal.seed)], cal.n, scale, grid)
            cs[f"{basis}/c_{name}"] = c
            pr = [min(k, predict_rank(spectra[(basis, a, s)][j], c * scale / n)) for a, n, s in zip(sb.alpha, sb.n, sb.seed)]
            sb[f"pred_r_{name}"] = pr
            sb[f"pred_rho_{name}"] = [continuous_rank(spectra[(basis, a, s)][j], c * scale / n)
                                      for a, n, s in zip(sb.alpha, sb.n, sb.seed)]
            sb[f"risk_pred_{name}"] = [risk_at[(basis, a, n, s, r)] for a, n, s, r in zip(sb.alpha, sb.n, sb.seed, pr)]
            sb[f"risk_ratio_{name}"] = sb[f"risk_pred_{name}"] / sb.best_risk
        parts.append(sb)
    summ = pd.concat(parts, ignore_index=True)
    rule = cfg["C_rule"]
    lo, hi = rule["r_lo"], rule["r_hi_frac"] * k
    off = summ[(summ.pred_r_w < lo) | (summ.pred_r_w > hi)]
    if len(off):
        print(f"WARNING: {len(off)} calibrated predictions (weighted) outside [{lo}, {hi:g}]:\n"
              f"{off[['basis', 'alpha', 'n', 'seed', 'pred_r_w', 'pred_rho_w']].to_string(index=False)}")

    def slope(m):
        m = m[m > 0]
        return np.polyfit(np.log(m.index), np.log(m), 1)[0] if len(m) >= 2 else np.nan

    # Three slopes of rank vs n per α: the asymptotic exponent 1/(2α); the threshold rule's slope on this finite
    # n grid, before rounding (continuous ρ, = 1/(2α) for an exact power law) and after (integer r̂ = ⌊ρ⌋);
    # and the measured slope of the oracle best rank. ⌊ρ⌋ ≈ ρ − ½ on average, so over r ∈ [2, 32] rounding
    # steepens the log-log slope by about ρ/(ρ − ½), most at the small-n end.
    slopes = [dict(basis=b, alpha=a, theory_slope=1 / (2 * a),
                   cont_pred_slope_w=slope(df.groupby("n").pred_rho_w.mean()),
                   pred_slope_w=slope(df.groupby("n").pred_r_w.mean()),
                   fitted_slope=slope(df.groupby("n").best_r.mean()),
                   pred_slope_u=slope(df.groupby("n").pred_r_u.mean()),
                   rho_min=df.pred_rho_w.min(), rho_max=df.pred_rho_w.max())
              for (b, a), df in summ.groupby(["basis", "alpha"])]
    return summ, pd.DataFrame(slopes), cs


def run(cfg: dict) -> Path:
    out = Path(cfg["out_dir"])
    out.mkdir(parents=True, exist_ok=True)
    curves, spectra = simulate(cfg)
    summ, slopes, cs = analyze(cfg, curves, spectra)
    curves.to_csv(out / "curves.csv", index=False)
    summ.to_csv(out / "summary.csv", index=False)
    slopes.to_csv(out / "slopes.csv", index=False)
    save_json({**cs, "C": {str(a): c for a, c in choose_C(cfg).items()}, "config": cfg}, out / "calibration.json")
    print(slopes.to_string(index=False))
    print({k: round(v, 3) for k, v in cs.items()})
    print(summ.groupby(["basis", "alpha"])[["risk_ratio_w", "risk_ratio_u"]].mean().to_string())
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--config", default="configs/e1.yaml")
    ap.add_argument("--set", nargs="*", default=[], help="overrides, e.g. seeds=[0] ns=[500,1000]")
    args = ap.parse_args()
    run(load_config(args.config, args.set))


if __name__ == "__main__":
    main()
