"""Figures for E1–E3, read from the CSVs each experiment writes. Usage:
    uv run python -m optimal_lora_rank.plots e1 [--dir results/e1]
    uv run python -m optimal_lora_rank.plots e3 --dir results/e3/roberta
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import matplotlib.ticker

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

# Reference categorical palette, fixed order (never cycled); text stays in neutral inks.
SERIES = ["#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac", "#008a17", "#6a4ce2", "#ec4647"]
TEXT, MUTED = "#191919", "#666666"
plt.rcParams.update({
    "figure.dpi": 130, "figure.constrained_layout.use": True, "savefig.dpi": 160, "savefig.bbox": "tight", "font.size": 9,
    "axes.edgecolor": MUTED, "axes.labelcolor": TEXT, "xtick.color": MUTED, "ytick.color": MUTED,
    "axes.spines.top": False, "axes.spines.right": False, "axes.grid": True,
    "grid.color": "#e6e6e6", "grid.linewidth": 0.6, "lines.linewidth": 2, "lines.markersize": 5,
    "legend.frameon": False, "axes.prop_cycle": matplotlib.cycler(color=SERIES),
})


def _save(fig, path):
    fig.savefig(path)
    plt.close(fig)
    print("wrote", path)


def _identity(ax, lo, hi):
    ax.plot([lo, hi], [lo, hi], color=MUTED, lw=1, ls="--", zorder=0, label="y = x")


# ---------------------------------------------------------------- E1
def plot_e1(d: Path):
    summ, slopes, curves = (pd.read_csv(d / f) for f in ("summary.csv", "slopes.csv", "curves.csv"))
    alphas, bases = sorted(summ.alpha.unique()), sorted(summ.basis.unique())
    col = {a: SERIES[i] for i, a in enumerate(alphas)}
    nb, na = len(bases), len(alphas)

    # 1. best rank vs n (log-log): measured slope vs the threshold rule's slope vs 1/(2α)
    fig, axes = plt.subplots(1, nb, figsize=(4.6 * nb, 3.6), sharey=True, squeeze=False)
    for ax, b in zip(axes[0], bases):
        for a in alphas:
            g = summ[(summ.basis == b) & (summ.alpha == a)].groupby("n")
            m, sd = g.best_r.mean(), g.best_r.std().fillna(0)
            sl = slopes.set_index(["basis", "alpha"]).loc[(b, a)]
            ax.errorbar(m.index, m, yerr=sd, marker="o", color=col[a], capsize=2,
                        label=f"α={a}: slope {sl.fitted_slope:.2f} (rule {sl.pred_slope_w:.2f}, 1/2α={sl.theory_slope:.2f})")
            ax.plot(g.pred_r_w.mean(), color=col[a], lw=1, ls="--")
        ax.set(xscale="log", yscale="log", xlabel="n", title=f"{b} basis (dashed: threshold rule)")
        ax.legend(fontsize=6.5)
    axes[0, 0].set_ylabel("best rank (oracle)")
    fig.suptitle("E1 · best rank vs n", fontsize=9)
    _save(fig, d / "e1_best_rank_vs_n.png")

    # 2. predicted vs best rank, weighted (top) and unweighted (bottom) spectrum
    fig, axes = plt.subplots(2, nb, figsize=(3.8 * nb, 7), squeeze=False)
    for j, b in enumerate(bases):
        sb = summ[summ.basis == b]
        hi = max(sb.best_r.max(), sb.pred_r_w.max(), sb.pred_r_u.max()) + 1
        for i, (w, lab) in enumerate((("w", "s(Δ*Σ^½)"), ("u", "s(Δ*)"))):
            ax = axes[i, j]
            for a in alphas:
                g = sb[sb.alpha == a]
                cal = bool(g.calibration.iloc[0])
                ax.scatter(g.best_r, g[f"pred_r_{w}"], s=18, color=col[a], marker="s" if cal else "o",
                           edgecolor="white", linewidth=0.6, label=f"α={a}" + (" (calibration)" if cal else ""))
            _identity(ax, 0, hi)
            ax.set_xscale("symlog", linthresh=1)
            ax.set_yscale("symlog", linthresh=1)
            ax.set(xlabel="best rank (oracle)", ylabel=f"predicted rank from {lab}",
                   title=f"{b} basis · {lab}")
            ax.legend(fontsize=7)
    fig.suptitle("E1 · threshold rule #{s_i² > cσ²(d_in+d_out)/n}, c fit on the calibration α", fontsize=9)
    _save(fig, d / "e1_pred_vs_best.png")

    # 3. risk at the predicted rank relative to the oracle best rank
    fig, axes = plt.subplots(nb, na, figsize=(3.2 * na, 2.8 * nb), sharey=True, squeeze=False)
    for i, b in enumerate(bases):
        for j, a in enumerate(alphas):
            ax = axes[i, j]
            g = summ[(summ.basis == b) & (summ.alpha == a)].groupby("n")
            ax.plot(g.risk_ratio_w.mean(), marker="o", color=SERIES[0], label="rank from s(Δ*Σ^½)")
            ax.plot(g.risk_ratio_u.mean(), marker="o", color=SERIES[1], label="rank from s(Δ*)")
            ax.axhline(1, color=MUTED, lw=1, ls="--")
            ax.set(xscale="log", xlabel="n", title=f"{b} · α={a}")
        axes[i, 0].set_ylabel("risk(pred. r) / risk(best r)")
    axes[0, 0].legend(fontsize=7)
    _save(fig, d / "e1_risk_ratio.png")

    # 4. risk vs r: RRR (weighted) vs truncated SVD of Δ̂_OLS, plus the two noise-free truncations
    ns = sorted(curves.n.unique())
    n_show = ns[len(ns) // 2]
    fig, axes = plt.subplots(nb, na, figsize=(3.2 * na, 2.8 * nb), sharey=True, squeeze=False)
    for i, b in enumerate(bases):
        for j, a in enumerate(alphas):
            ax = axes[i, j]
            c = curves[(curves.basis == b) & (curves.alpha == a) & (curves.n == n_show)]
            c = c.groupby("r").mean(numeric_only=True)
            best = int(summ[(summ.basis == b) & (summ.alpha == a)].best_r.max())
            c = c.loc[: min(c.index.max() - 1, max(8, 3 * best))]  # the noise-free tail is 0 at full rank
            ax.plot(c.risk_rrr, color=SERIES[0], label="RRR (weighted)")
            ax.plot(c.risk_svd_ols, color=SERIES[1], label="truncated SVD of Δ̂_OLS")
            ax.plot(c.bias_weighted, color=SERIES[0], lw=1, ls=":", label="noise-free: truncate Δ*Σ^½")
            ax.plot(c.bias_unweighted, color=SERIES[1], lw=1, ls=":", label="noise-free: truncate Δ*")
            ax.set(yscale="log", xlabel="rank r", title=f"{b} · α={a} · n={n_show}")
        axes[i, 0].set_ylabel("‖(Δ̂−Δ*)Σ^½‖²")
    axes[0, 0].legend(fontsize=6.5)
    _save(fig, d / "e1_weighted_vs_unweighted.png")


# ---------------------------------------------------------------- E2
# pilot_debiased_naive and pilot_debiased are still in allocations.csv (README) but not plotted
E2_METHODS = ["oracle_greedy", "pilot_greedy", "envelope", "uniform", "random", "pilot_debiased_stop"]


def plot_e2(d: Path):
    df = pd.read_csv(d / "allocations.csv")
    ref = df[df.method == "oracle_greedy"].set_index(["n", "seed", "budget_frac"]).risk
    df["rel_risk"] = df.risk / ref.loc[list(zip(df.n, df.seed, df.budget_frac))].values
    budgets = sorted(df.budget_frac.unique())
    fig, axes = plt.subplots(1, len(budgets), figsize=(3.4 * len(budgets), 3.2), sharey=True, squeeze=False)
    for ax, bf in zip(axes[0], budgets):
        off = {m: 1.0 + 0.03 * (i - (len(E2_METHODS) - 1) / 2) for i, m in enumerate(E2_METHODS)}  # small x-dodge (log axis)
        for i, m in enumerate(E2_METHODS):
            g = df[(df.budget_frac == bf) & (df.method == m)].groupby("n").rel_risk
            if len(g.median()):
                med, q1, q3 = g.median(), g.quantile(0.25), g.quantile(0.75)
                ax.errorbar(med.index * off[m], med, yerr=[med - q1, q3 - med], marker="o", capsize=2,
                            color=SERIES[i], label=m)
        ax.axhline(1, color=MUTED, lw=1, ls="--")
        ax.set(xscale="log", yscale="log", xlabel="n", title=f"budget = {bf:.0%} of dense params")
        ax.yaxis.set_major_formatter(matplotlib.ticker.FormatStrFormatter("%g"))
        ax.yaxis.set_minor_formatter(matplotlib.ticker.FormatStrFormatter("%g"))
    axes[0, 0].set_ylabel("risk / risk(oracle greedy)")
    axes[0, -1].legend(fontsize=7, loc="upper left", bbox_to_anchor=(1.02, 1))
    fig.suptitle("E2 · allocation rules at a fixed parameter budget (median and IQR over seeds; random: all draws)",
                 fontsize=9)
    _save(fig, d / "e2_allocations.png")

    if (d / "hetero.csv").exists():
        h = pd.read_csv(d / "hetero.csv")
        g = h.groupby("h").agg(b2=("b2_formula", "mean"), m=("measured_ratio", "mean"),
                               sd=("measured_ratio", "std"), nf=("noise_free_ratio", "mean"),
                               ex=("exact_discrete_ratio", "mean"),
                               bnd=("boundary_layers", lambda x: x.fillna("").iloc[0]))
        fig, ax = plt.subplots(figsize=(4.6, 4))
        ax.errorbar(g.index, g.m, yerr=g.sd.fillna(0), marker="o", color=SERIES[0], capsize=2,
                    label="measured (ERM risk ratio)")
        ax.plot(g.index, g.ex, marker="s", color=SERIES[1], label="exact discrete (tail sums, DP optimum)")
        ax.plot(g.index, g.b2, marker="^", color=SERIES[2], label="B2 formula (continuous)")
        flagged = g[g.bnd != ""]
        if len(flagged):
            ax.scatter(flagged.index, flagged.ex, s=120, facecolor="none", edgecolor=TEXT, lw=1, zorder=5,
                       label="optimum has a layer at r ≤ 1 or r = m")
        ax.axhline(1, color=MUTED, lw=1, ls="--")
        ax.set(xscale="log", xlabel="heterogeneity h (max/min of C²/w)", ylabel="uniform / optimal",
               title="E2 · Theorem B2 (common α = 1)")
        ax.set_xticks(g.index, [f"{v:g}" for v in g.index])
        ax.legend(fontsize=6.5)
        _save(fig, d / "e2_b2_ratio.png")


# ---------------------------------------------------------------- E3
E3_METHODS = ["uniform", "pilot_greedy", "pilot_greedy_raw", "grad_greedy", "grad_greedy_raw", "adalora",
              "adalora_ranks", "pilot_greedy_kfac"]
# AdaLoRA's checkpoint can only come from its last tfinal of training, so its CE is not comparable: score only
CE_NOT_COMPARABLE = {"adalora"}


def plot_e3(d: Path):
    if (d / "fits.csv").exists():
        fits = pd.read_csv(d / "fits.csv")
        fits = fits[(fits.kind == "s_ft") & fits.half.isna()]
        tasks = sorted(fits.task.unique())
        types = list(dict.fromkeys(fits.sort_values("module").type))
        # C_l²/w_l across modules (largest n): uniform rank is optimal iff this is flat (Thm B2)
        fig, axes = plt.subplots(1, len(tasks), figsize=(4.2 * len(tasks), 3.4), sharey=True, squeeze=False)
        for ax, task in zip(axes[0], tasks):
            f = fits[(fits.task == task) & (fits.n == fits[fits.task == task].n.max())]
            for i, t in enumerate(types):
                g = f[f.type == t].sort_values("layer")
                ax.plot(g.layer, g.C2_over_w, marker="o", lw=1, color=SERIES[i % len(SERIES)], label=t)
            ax.set(yscale="log", xlabel="layer", title=f"{task} · n={f.n.max()}")
        axes[0, 0].set_ylabel("C_ℓ² / w_ℓ  (pilot power-law fit)")
        axes[0, -1].legend(fontsize=6.5, loc="upper left", bbox_to_anchor=(1.02, 1))
        fig.suptitle("E3 · uniform-optimality check: C²/w across target modules", fontsize=9)
        _save(fig, d / "e3_c2_over_w.png")

        fig, axes = plt.subplots(1, len(tasks), figsize=(4.2 * len(tasks), 3.2), sharey=True, squeeze=False)
        for ax, task in zip(axes[0], tasks):
            f = fits[fits.task == task]
            for i, n in enumerate(sorted(f.n.unique())):
                ax.hist(f[f.n == n].alpha, bins=20, histtype="step", lw=1.5, color=SERIES[i], label=f"n={n}")
            ax.set(xlabel="fitted α_ℓ", title=task)
        axes[0, 0].set_ylabel("modules")
        axes[0, 0].legend(fontsize=7)
        _save(fig, d / "e3_alpha_hist.png")

    if not (d / "runs.csv").exists():
        return
    runs = pd.read_csv(d / "runs.csv")
    pred = pd.read_csv(d / "rank_prediction.csv") if (d / "rank_prediction.csv").exists() else None
    if pred is not None:
        pred = pred[pred.unit == "examples"]
    tasks = sorted(runs.task.unique())

    runs["collapsed"] = runs.collapsed.astype(str).eq("True") if "collapsed" in runs else False
    # primary metric: held-out cross-entropy (lower is better); secondary: task score (accuracy; F1 for MRPC)
    metrics = [("eval_loss", "validation cross-entropy"), ("eval_score", "validation score (acc; F1 for MRPC)")]

    # uniform-rank sweep: CE and score vs rank, Part A prediction dashed, flat-region onset ringed
    sw = runs[runs.method == "uniform"]
    fig, axes = plt.subplots(2, len(tasks), figsize=(4.2 * len(tasks), 6.4), squeeze=False, sharex=True)
    for j, task in enumerate(tasks):
        for i, n in enumerate(sorted(sw[sw.task == task].n.unique())):
            g = sw[(sw.task == task) & (sw.n == n)].groupby("budget_rank")
            p = pred[(pred.task == task) & (pred.n == n)] if pred is not None else None
            for row, (m, lab) in enumerate(metrics):
                ax = axes[row, j]
                ax.errorbar(g[m].mean().index, g[m].mean(), yerr=g[m].std().fillna(0), marker="o", ms=4, capsize=2,
                            color=SERIES[i], lw=2 if n == min(sw.n) else 1, label=f"n={n}")
                if p is not None and len(p):
                    ax.axvline(p.pred_r.iloc[0], color=SERIES[i], lw=1, ls="--")
                    if row == 0:
                        rf = int(p.r_flat.iloc[0])
                        ax.scatter([rf], [g[m].mean().loc[rf]], s=90, facecolor="none", edgecolor=SERIES[i], lw=1.2)
                ax.set_xscale("log", base=2)
                ax.set(ylabel=lab if j == 0 else None)
        axes[0, j].set_title(f"{task} (dashed: Part A r̂; ringed: flat-region onset)", fontsize=8)
        axes[1, j].set_xlabel("uniform rank r")
    axes[0, -1].legend(fontsize=7, loc="upper left", bbox_to_anchor=(1.02, 1))
    _save(fig, d / "e3_rank_sweep.png")

    if pred is not None:
        fig, ax = plt.subplots(figsize=(3.8, 3.6))
        for i, task in enumerate(sorted(pred.task.unique())):
            p = pred[pred.task == task]
            ax.scatter(p.r_flat, p.pred_r, s=24, color=SERIES[i], edgecolor="white", label=task, marker="o")
            c = p[p.calibration]
            ax.scatter(c.r_flat, c.pred_r, s=70, facecolor="none", edgecolor=TEXT, lw=1)
        _identity(ax, 1, max(pred.r_flat.max(), pred.pred_r.max()))
        ax.set(xscale="log", yscale="log", xlabel="flat-region onset (CE within 1 SE of min)",
               ylabel="predicted (Part A)", title="E3 · rank prediction, n = examples (ringed: calibration)")
        ax.legend(fontsize=7)
        _save(fig, d / "e3_pred_vs_best.png")

    if (d / "flat_region.csv").exists():
        fl = pd.read_csv(d / "flat_region.csv")
        fl = fl[fl.unit == "examples"]
        fig, axes = plt.subplots(2, len(tasks), figsize=(4.2 * len(tasks), 6.2), squeeze=False, sharex=True)
        for j, task in enumerate(tasks):
            for i, n in enumerate(sorted(fl[fl.task == task].n.unique())):
                f = fl[(fl.task == task) & (fl.n == n)].sort_values("rank")
                ax = axes[0, j]
                ax.plot(f["rank"], f.ce, color=SERIES[i], lw=2 if n == fl.n.min() else 1, label=f"n={n}")
                ax.scatter(f["rank"], f.ce, s=22, color=SERIES[i], zorder=3, label=None)
                out = f[~f.in_flat]
                ax.scatter(out["rank"], out.ce, s=22, facecolor="white", edgecolor=SERIES[i], zorder=4)
                axes[1, j].plot(f["rank"], f.signal_energy_beyond, marker="o", ms=4, color=SERIES[i],
                                lw=2 if n == fl.n.min() else 1)
            axes[0, j].set(title=f"{task}: CE (filled = within 1 SE of min)", ylabel="validation CE" if j == 0 else None)
            axes[1, j].set(xscale="log", xlabel="uniform rank r", ylim=(-0.02, 1.02),
                           ylabel="above-floor signal energy beyond r" if j == 0 else None)
            axes[0, j].set_xscale("log", base=2)
        axes[0, -1].legend(fontsize=7, loc="upper left", bbox_to_anchor=(1.02, 1))
        fig.suptitle("E3 · does Part A predict the flat region? (bottom: share of pilot energy above the noise "
                     "floor τw/n left beyond r)", fontsize=9)
        _save(fig, d / "e3_flat_region.png")

    methods = [m for m in E3_METHODS if m in set(runs.method)]
    col = {m: SERIES[i] for i, m in enumerate(E3_METHODS)}

    def dots(ax, x, vals, collapsed, color):
        """Seeds as dots (collapsed runs as ×), mean as a bar."""
        ax.scatter(np.full(len(vals), x)[~collapsed], vals[~collapsed], s=14, color=color, edgecolor="white",
                   lw=0.4, zorder=3)
        ax.scatter(np.full(len(vals), x)[collapsed], vals[collapsed], s=30, marker="x", color=color, zorder=3)
        ax.hlines(vals.mean(), x - 0.3, x + 0.3, color=color, lw=2)

    # focus: the regime the theory cares most about, n = 500 at the smallest budget
    budgets = sorted(runs[runs.method == "pilot_greedy"].budget_rank.unique())
    if budgets:
        nmin, bmin = runs.n.min(), budgets[0]
        fig, axes = plt.subplots(2, len(tasks), figsize=(4.2 * len(tasks), 6), squeeze=False)
        for j, task in enumerate(tasks):
            r = runs[(runs.task == task) & (runs.n == nmin) & (runs.budget_rank == bmin)]
            for row, (m, lab) in enumerate(metrics):
                ax = axes[row, j]
                for i, meth in enumerate(methods):
                    g = r[r.method == meth]
                    if len(g) and not (m == "eval_loss" and meth in CE_NOT_COMPARABLE):
                        dots(ax, i, g[m].to_numpy(), g.collapsed.to_numpy(), col[meth])
                ax.set_xticks(range(len(methods)), methods if row else [], rotation=35, ha="right", fontsize=7)
                ax.set(ylabel=lab if j == 0 else None)
            axes[0, j].set_title(f"{task} · n={nmin} · budget = uniform r={bmin}")
        fig.suptitle("E3 · focus: smallest n and budget (dots: seeds; ×: collapsed; bar: mean)", fontsize=9)
        _save(fig, d / f"e3_focus_n{nmin}_b{bmin}.png")

    # allocation methods at each fixed budget (smallest budget first)
    for b in budgets:
        fig, axes = plt.subplots(2, len(tasks), figsize=(4.4 * len(tasks), 6.2), squeeze=False)
        for j, task in enumerate(tasks):
            ns = sorted(runs[runs.task == task].n.unique())
            x = np.arange(len(ns))
            off = (np.arange(len(methods)) - (len(methods) - 1) / 2) * 0.12
            for row, (m, lab) in enumerate(metrics):
                ax = axes[row, j]
                for i, meth in enumerate(methods):
                    if m == "eval_loss" and meth in CE_NOT_COMPARABLE:
                        continue
                    g = runs[(runs.task == task) & (runs.method == meth) & (runs.budget_rank == b)]
                    st = g.groupby("n")[m]
                    mean, sd = st.mean().reindex(ns), st.std().reindex(ns).fillna(0)
                    ax.errorbar(x + off[i], mean, yerr=sd, fmt="o", ms=4, capsize=2, color=col[meth], label=meth)
                    c = g[g.collapsed]
                    ax.scatter([x[ns.index(v)] + off[i] for v in c.n], c[m], marker="x", s=30, color=col[meth])
                ax.set_xticks(x, [str(n) for n in ns])
                ax.set(ylabel=lab if j == 0 else None)
            axes[0, j].set_title(f"{task} · budget = uniform r={b}")
            axes[1, j].set_xlabel("n")
        axes[1, -1].legend(fontsize=6.5, loc="upper left", bbox_to_anchor=(1.02, 1))
        fig.suptitle("E3 · fixed budget: mean ± std over seeds (×: collapsed run, kept in the mean; AdaLoRA: score only)",
                     fontsize=9)
        _save(fig, d / f"e3_allocations_b{b}.png")

    # metric vs actual trainable parameters: the uniform sweep traces a curve, each method is a point per budget
    settings = runs[runs.method != "full_ft"][["task", "n"]].drop_duplicates().sort_values(["task", "n"])
    ns_all = sorted(settings.n.unique())
    for m_key, lab, fname in [("eval_loss", "validation CE", "e3_ce_vs_params.png"),
                              ("eval_score", "validation score", "e3_score_vs_params.png")]:
        fig, axes = plt.subplots(len(tasks), len(ns_all), figsize=(3.5 * len(ns_all), 2.9 * len(tasks)),
                                 squeeze=False)
        for i, task in enumerate(tasks):
            for j, n in enumerate(ns_all):
                ax = axes[i, j]
                r = runs[(runs.task == task) & (runs.n == n)]
                if not len(r):
                    ax.set_visible(False)
                    continue
                agg = dict(p=("params", "mean"), m=(m_key, "mean"), sd=(m_key, "std"))
                u = r[r.method == "uniform"].groupby("budget_rank").agg(**agg).fillna(0)
                ax.plot(u.p, u.m, color=col["uniform"], lw=1, label="uniform (sweep)")
                ax.fill_between(u.p, u.m - u.sd, u.m + u.sd, color=col["uniform"], alpha=0.12, lw=0)
                for meth in methods:
                    if meth == "uniform" or (m_key == "eval_loss" and meth in CE_NOT_COMPARABLE):
                        continue
                    g = r[r.method == meth].groupby("budget_rank").agg(**agg).fillna(0)
                    ax.errorbar(g.p, g.m, yerr=g.sd, fmt="o", ms=4, capsize=2, color=col[meth], label=meth)
                ft = r[r.method == "full_ft"][m_key]
                if len(ft):
                    ax.axhline(ft.mean(), color=MUTED, lw=1, ls="--", label="full FT (pilot)")
                ax.set_xscale("log")
                ax.set(title=f"{task} · n={n}", xlabel="trainable params (actual)" if i == len(tasks) - 1 else None)
            axes[i, 0].set_ylabel(lab)
        axes[0, -1].legend(fontsize=6.5, loc="upper left", bbox_to_anchor=(1.02, 1))
        fig.suptitle(f"E3 · {lab} vs actual parameter count, mean ± std over seeds", fontsize=9)
        _save(fig, d / fname)

    if (d / "predicted_gain.csv").exists():
        # Part A/B predicted gain F(uniform)/F(greedy) vs the measured CE gain of greedy over uniform
        pg = pd.read_csv(d / "predicted_gain.csv").dropna(subset=["ce_gain"])
        cr = pd.read_csv(d / "predicted_gain_corr.csv")
        if "floor_scale" in pg:  # calibrated floor, each method under its own spectrum
            pg = pg[(pg.floor_scale == 1) & pg.matched]
            cr = cr[(cr.floor_scale == 1) & cr.matched & (cr.method != "pooled")]
        specs = [(k, lab) for k, lab in (("s_ft", "pilot_greedy · F from s(ΔW Σ̂^½)"),
                                         ("s_raw", "pilot_greedy_raw · F from s(ΔW)"),
                                         ("s_kfac", "pilot_greedy_kfac · F from s(F^½ ΔW Σ̂^½)"))
                 if k in set(pg.spectrum)]
        ns = sorted(pg.n.unique())
        marks = dict(zip(sorted(pg.budget_rank.unique()), ["o", "s", "^"]))
        fig, axes = plt.subplots(1, len(specs), figsize=(4.5 * len(specs), 3.8), sharey=True, squeeze=False)
        axes = axes[0]
        for ax, (sk, title) in zip(axes, specs):
            g = pg[pg.spectrum == sk]
            for i, n in enumerate(ns):
                for b, mk in marks.items():
                    h = g[(g.n == n) & (g.budget_rank == b)]
                    ax.errorbar(100 * (h.F_ratio - 1), h.ce_gain, yerr=h.ce_gain_se, fmt=mk, ms=5, capsize=2,
                                color=SERIES[i], mec="white", mew=0.5, label=f"n={n}, b={b}")
            ax.axhline(0, color=MUTED, lw=1, ls="--")
            c = cr[(cr.spectrum == sk) & (cr.predictor == "log F_ratio") & (cr.target == "ce_gain")
                   & (cr.kind == "spearman")].iloc[0]
            ax.set_xscale("log")
            ax.set_xticks([0.01, 0.1, 1, 10], ["0.01%", "0.1%", "1%", "10%"])
            ax.set(xlabel="predicted gain: F(uniform)/F(greedy) − 1",
                   title=f"{title}\nSpearman {c.r:+.2f} (perm. p = {c.p_perm:.2f}, {c.settings} settings)")
        axes[0].set_ylabel("measured CE gain: CE(uniform) − CE(greedy)\n(> 0: greedy better; mean ± SE, 3 seeds)")
        axes[-1].legend(fontsize=6.5, loc="upper left", bbox_to_anchor=(1.02, 1), ncol=1)
        fig.suptitle("E3 · does the predicted gain of greedy allocation show up in held-out cross-entropy?", fontsize=9)
        _save(fig, d / "e3_predicted_gain.png")

    if (d / "stability.csv").exists():
        st = pd.read_csv(d / "stability.csv")
        fig, axes = plt.subplots(1, 2, figsize=(7.2, 3.4))
        for i, task in enumerate(sorted(st.task.unique())):
            g = st[st.task == task]
            axes[0].scatter(g.C_a**2, g.C_b**2, s=12, color=SERIES[i], label=task, edgecolor="white", lw=0.4)
            axes[1].scatter(g.alpha_a, g.alpha_b, s=12, color=SERIES[i], label=task, edgecolor="white", lw=0.4)
        lo, hi = (st[["C_a", "C_b"]] ** 2).min().min(), (st[["C_a", "C_b"]] ** 2).max().max()
        _identity(axes[0], lo, hi)
        _identity(axes[1], st[["alpha_a", "alpha_b"]].min().min(), st[["alpha_a", "alpha_b"]].max().max())
        axes[0].set(xscale="log", yscale="log", xlabel="C² (half A)", ylabel="C² (half B)")
        axes[1].set(xlabel="α (half A)", ylabel="α (half B)")
        axes[0].legend(fontsize=7)
        fig.suptitle("E3 · pilot stability across disjoint halves", fontsize=9)
        _save(fig, d / "e3_stability.png")

    if (d / "weighting.csv").exists():
        wt = pd.read_csv(d / "weighting.csv")
        types = sorted(wt.type.unique())
        tcol = {t: SERIES[i] for i, t in enumerate(types)}
        kinds = [k for k in ("ft", "grad") if k in set(wt.kind)]
        lab = {"ft": ("ΔW", "ΔW Σ̂^½"), "grad": ("G", "G Σ̂^-½")}
        fig, axes = plt.subplots(2, len(kinds), figsize=(4.2 * len(kinds), 7), squeeze=False)
        for j, kind in enumerate(kinds):
            w = wt[wt.kind == kind]
            ax = axes[0, j]
            for t in types:
                g = w[w.type == t]
                ax.scatter(g.effrank_raw, g.effrank_weighted, s=10, color=tcol[t], edgecolor="white", lw=0.3, label=t)
            lo, hi = w[["effrank_raw", "effrank_weighted"]].min().min(), w[["effrank_raw", "effrank_weighted"]].max().max()
            _identity(ax, lo, hi)
            ax.set(xscale="log", yscale="log", xlabel=f"effective rank of {lab[kind][0]}",
                   ylabel=f"effective rank of {lab[kind][1]}", title=f"{lab[kind][0]} vs {lab[kind][1]}")
            ax = axes[1, j]
            kcols = [c for c in w.columns if c.startswith("overlap_k")]
            kv = [int(c[9:]) for c in kcols]
            for t in types:
                ax.plot(kv, w[w.type == t][kcols].mean(), marker="o", color=tcol[t], label=t)
            ax.set(xscale="log", xlabel="k", ylim=(0, 1.02), ylabel="top-k left subspace overlap",
                   title=f"top-k output directions: {lab[kind][0]} vs {lab[kind][1]}")
            ax.set_xticks(kv, [str(k) for k in kv])
        axes[0, -1].legend(fontsize=6.5, loc="upper left", bbox_to_anchor=(1.02, 1))
        fig.suptitle("E3 · does the Σ̂ weighting change the spectra? (all tasks and n)", fontsize=9)
        _save(fig, d / "e3_weighting.png")
    if (d / "weighting_alloc.csv").exists():
        wa = pd.read_csv(d / "weighting_alloc.csv")
        wa["pair"] = wa.a + " vs " + wa.b
        kfac = wa.a.str.contains("kfac") | wa.b.str.contains("rerun")
        figs = [(wa[~kfac], "greedy allocations from different pilot spectra", "e3_weighting_alloc.png", None),
                (wa[kfac & ~(wa.a.str.contains("kfac") & wa.b.str.contains("rerun"))],
                 "two-sided (K-FAC) allocations vs one-sided; 'rerun' = the same pilot re-run (noise baseline)",
                 "e3_kfac_alloc.png", 0.7)]
        for w_, title, fname, bar in figs:
            if not len(w_):
                continue
            pairs = list(dict.fromkeys(w_.pair))
            fig, axes = plt.subplots(1, 2, figsize=(8.4, 3.2))
            for i, pr in enumerate(pairs):
                g = w_[w_.pair == pr].groupby("budget_rank")
                axes[0].plot(g.param_overlap.mean(), marker="o", color=SERIES[i], label=pr)
                axes[1].plot(g.frac_modules_changed.mean(), marker="o", color=SERIES[i], label=pr)
            if bar is not None:
                axes[0].axhline(bar, color=MUTED, lw=1, ls="--")
            for ax in axes:
                ax.set_xscale("log", base=2)
                ax.set(xlabel="budget (uniform-rank equivalent)", ylim=(0, 1.02))
            axes[0].set_ylabel("shared params / budget")
            axes[1].set_ylabel("fraction of modules with a different rank")
            axes[1].legend(fontsize=6.5, loc="upper left", bbox_to_anchor=(1.02, 1))
            fig.suptitle(f"E3 · {title} (mean over tasks, n)", fontsize=9)
            _save(fig, d / fname)

    if (d / "grad_eps_alloc.csv").exists() and (d / "sigma_outliers.csv").exists():
        ge, so = pd.read_csv(d / "grad_eps_alloc.csv"), pd.read_csv(d / "sigma_outliers.csv")
        ge = ge[ge.damp_b != "pilot_cache"]
        ge["pair"] = ge.damp_a.map("{:g}".format) + " vs " + ge.damp_b.astype(float).map("{:g}".format)
        fig, axes = plt.subplots(1, 2, figsize=(8.6, 3.3))
        pairs = list(dict.fromkeys(ge.pair))
        for i, pr in enumerate(pairs):
            g = ge[ge.pair == pr].groupby("budget_rank").param_overlap
            axes[0].errorbar(g.mean().index, g.mean(), yerr=[g.mean() - g.min(), g.max() - g.mean()], marker="o",
                             capsize=2, color=SERIES[i], label=f"ε/(tr Σ̂/d): {pr}")
        axes[0].axhline(0.8, color=MUTED, lw=1, ls="--")
        axes[0].set_xscale("log", base=2)
        axes[0].set(ylim=(0, 1.02), xlabel="budget (uniform-rank equivalent)", ylabel="shared params / budget",
                    title="G·Σ̂^-½ allocation vs damping (mean, min–max)")
        axes[0].legend(fontsize=6.5)
        types = sorted(so.type.unique())
        data = [so[so.type == t].top5_frac for t in types]
        axes[1].boxplot(data, orientation="horizontal", widths=0.6, medianprops=dict(color=SERIES[0]))
        axes[1].set_yticks(range(1, len(types) + 1), types)
        axes[1].set(xlabel="share of tr(Σ̂) in the top-5 eigen-directions", xlim=(0, 1),
                    title="outlier dominance of Σ̂ (all tasks, n, layers)")
        _save(fig, d / "e3_grad_eps.png")


PLOTTERS = {"e1": plot_e1, "e2": plot_e2, "e3": plot_e3}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("experiment", choices=sorted(PLOTTERS))
    ap.add_argument("--dir", default=None, help="results directory (default results/<experiment>)")
    args = ap.parse_args()
    PLOTTERS[args.experiment](Path(args.dir or f"results/{args.experiment}"))


if __name__ == "__main__":
    main()
