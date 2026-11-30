"""Rank allocation rules under a parameter budget P = Σ_ℓ r_ℓ w_ℓ (w_ℓ = d_in,ℓ + d_out,ℓ)."""

from __future__ import annotations

import numpy as np


def param_count(ranks, widths) -> int:
    return int(sum(int(r) * int(w) for r, w in zip(ranks, widths)))


def greedy_allocate(spectra, widths, budget, max_ranks=None, min_score=None) -> list[int]:
    """Part B rule: keep direction i of layer ℓ in decreasing order of s_{ℓ,i}²/w_ℓ.

    Directions are taken while they fit in the remaining budget (an item that does not fit is
    skipped; since scores decrease within a layer and the budget only shrinks, every later item of
    that layer is skipped too, so each layer keeps a prefix of its spectrum). `min_score` adds the
    noise threshold s²/w > cσ²/n from Part A for the non-binding case.
    """
    widths = [int(w) for w in widths]
    ranks = [0] * len(widths)
    items = []
    for l, s in enumerate(spectra):
        s = np.sort(np.asarray(s, dtype=float))[::-1]
        k = len(s) if max_ranks is None else min(len(s), int(max_ranks[l]))
        items += [(s[i] ** 2 / widths[l], l, i) for i in range(k)]
    items.sort(key=lambda t: (-t[0], t[1], t[2]))
    used = 0
    for score, l, i in items:
        if min_score is not None and score <= min_score:
            break
        if i != ranks[l]:  # an earlier direction of this layer was skipped
            continue
        if used + widths[l] <= budget:
            ranks[l] += 1
            used += widths[l]
    return ranks


def uniform_allocate(widths, budget, max_ranks=None) -> list[int]:
    r = int(budget // sum(widths))
    if max_ranks is None:
        return [r] * len(widths)
    return [min(r, int(m)) for m in max_ranks]


def _fill(ranks, frac, widths, budget, max_ranks):
    """Top up: sweep layers in order of decreasing `frac`, adding +1 where it fits, until nothing fits."""
    used = param_count(ranks, widths)
    order = np.argsort(-np.asarray(frac), kind="stable")
    changed = True
    while changed:
        changed = False
        for l in order:
            if ranks[l] < max_ranks[l] and used + widths[l] <= budget:
                ranks[l] += 1
                used += widths[l]
                changed = True
    return ranks


def envelope_allocate(C, alpha, widths, budget, max_ranks) -> list[int]:
    """Closed form from the power-law envelope s_{ℓ,i} = C_ℓ i^{-α_ℓ}.

    Common threshold τ: r_ℓ = (C_ℓ²/(w_ℓ τ))^{1/(2α_ℓ)}, which for common α is r_ℓ ∝ (C_ℓ²/w_ℓ)^{1/(2α)};
    τ is found by bisection so that Σ r_ℓ w_ℓ = P, then ranks are floored and topped up.
    """
    C, alpha, w, m = (np.asarray(x, dtype=float) for x in (C, alpha, widths, max_ranks))
    cont = lambda log_tau: np.clip((C**2 / (w * np.exp(log_tau))) ** (1 / (2 * alpha)), 0, m)
    lo, hi = -100.0, 100.0
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if np.sum(cont(mid) * w) < budget else (mid, hi)
    r = cont(lo)
    ranks = [int(x) for x in np.floor(r)]
    return _fill(ranks, r - np.floor(r), [int(x) for x in w], budget, [int(x) for x in m])


def random_allocate(widths, budget, max_ranks, rng: np.random.Generator) -> list[int]:
    """Random split of the budget (Dirichlet(1) fractions), floored and topped up at random."""
    frac = rng.dirichlet(np.ones(len(widths)))
    ranks = [int(min(m, f * budget // w)) for f, w, m in zip(frac, widths, max_ranks)]
    return _fill(ranks, rng.random(len(widths)), list(widths), budget, list(max_ranks))


def b2_ratio(a, w, alpha) -> float:
    """Theorem B2 predicted (uniform / optimal) loss ratio for common α, a_ℓ = C_ℓ²."""
    a, w = np.asarray(a, float), np.asarray(w, float)
    p = 1 / (2 * alpha)
    return float(a.sum() * w.sum() ** (2 * alpha - 1) / np.sum(a**p * w ** (1 - p)) ** (2 * alpha))


def tail_energy(spectra, ranks) -> float:
    """Σ_ℓ Σ_{i>r_ℓ} s_{ℓ,i}² (approximation error of keeping the top-r_ℓ directions)."""
    return float(sum(np.sum(np.sort(np.asarray(s))[::-1][int(r):] ** 2) for s, r in zip(spectra, ranks)))


def predict_uniform_rank(spectra, widths, tau_over_n, r_grid) -> int:
    """Part A prediction for a uniform rank: argmin_r Σ_ℓ tail_ℓ(r) + τ/n · r · Σ_ℓ w_ℓ."""
    W = sum(widths)
    costs = [tail_energy(spectra, [r] * len(spectra)) + tau_over_n * r * W for r in r_grid]
    return int(r_grid[int(np.argmin(costs))])


def predict_rank(s, threshold) -> int:
    """Part A: r* = #{i : s_i² > threshold}."""
    return int(np.sum(np.asarray(s) ** 2 > threshold))


def continuous_rank(s, threshold) -> float:
    """ρ solving s(ρ)² = threshold, with log s interpolated linearly in log i between integer indices (exact
    for a power law s_i = C i^{-α}, where ρ = (C²/threshold)^{1/(2α)}) and extrapolated past either end.
    The integer rule #{i : s_i² > threshold} equals ⌊ρ⌋ (for non-integer ρ)."""
    s = np.sort(np.asarray(s, dtype=float))[::-1]
    s = s[s > 0]
    ls, li, t = np.log(s), np.log(np.arange(1, len(s) + 1)), 0.5 * np.log(threshold)
    j = int(np.clip(np.searchsorted(-ls, -t) - 1, 0, len(s) - 2))  # segment [j, j+1] around t
    return float(np.exp(li[j] + (t - ls[j]) * (li[j + 1] - li[j]) / (ls[j + 1] - ls[j])))


def exact_allocate(spectra, widths, budget, max_ranks=None) -> list[int]:
    """The exact optimum of min Σ_ℓ Σ_{i>r_ℓ} s_{ℓ,i}² s.t. Σ_ℓ r_ℓ w_ℓ ≤ budget over integer ranks: a knapsack
    solved by dynamic programming over the budget in units of gcd(w). (Greedy in s²/w is exact only for equal
    widths or at breakpoints; this is the reference for the discrete B2 check.)"""
    widths = [int(w) for w in widths]
    g = int(np.gcd.reduce(widths))
    units, B = [w // g for w in widths], int(budget) // g
    tails, choice = [], []
    for l, sp in enumerate(spectra):
        e = np.sort(np.asarray(sp, dtype=float))[::-1] ** 2
        m = min(len(e), max_ranks[l] if max_ranks is not None else len(e))
        tails.append(np.concatenate([np.cumsum(e[::-1])[::-1], [0.0]])[: m + 1])  # tail(r), r = 0..m
    f = np.zeros(B + 1)  # f(b): best total tail of the layers so far with ≤ b units
    for l, t in enumerate(tails):
        best, arg = np.full(B + 1, np.inf), np.zeros(B + 1, dtype=int)
        for r in range(len(t)):
            c = r * units[l]
            if c > B:
                break
            cand = np.full(B + 1, np.inf)
            cand[c:] = t[r] + f[: B + 1 - c]
            better = cand < best
            best[better], arg[better] = cand[better], r
        f = best
        choice.append(arg)
    ranks, b = [0] * len(tails), B
    for l in range(len(tails) - 1, -1, -1):
        ranks[l] = int(choice[l][b])
        b -= ranks[l] * units[l]
    return ranks
