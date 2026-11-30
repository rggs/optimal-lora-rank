import itertools

import numpy as np
import pytest

from optimal_lora_rank.allocation import (
    b2_ratio, envelope_allocate, greedy_allocate, param_count, random_allocate, tail_energy, uniform_allocate,
)


def brute_force(spectra, widths, budget):
    """Max captured energy Σ_ℓ Σ_{i≤r_ℓ} s² over all rank vectors with Σ r_ℓ w_ℓ ≤ budget."""
    best = -1.0
    for ranks in itertools.product(*[range(len(s) + 1) for s in spectra]):
        if param_count(ranks, widths) <= budget:
            best = max(best, sum(np.sum(np.asarray(s[:r]) ** 2) for s, r in zip(spectra, ranks)))
    return best


def captured(spectra, ranks):
    return sum(np.sum(np.asarray(s[:r]) ** 2) for s, r in zip(spectra, ranks))


def random_spectra(rng, L, kmax=4):
    return [np.sort(rng.exponential(size=rng.integers(1, kmax + 1)))[::-1] for _ in range(L)]


@pytest.mark.parametrize("seed", range(20))
def test_budget_and_prefix(seed):
    rng = np.random.default_rng(seed)
    spectra = random_spectra(rng, 4, kmax=8)
    widths = rng.integers(2, 10, size=4).tolist()
    budget = int(rng.integers(0, 60))
    ranks = greedy_allocate(spectra, widths, budget)
    assert param_count(ranks, widths) <= budget
    assert all(0 <= r <= len(s) for r, s in zip(ranks, spectra))
    # Prefix property: the kept set per layer is exactly the top-r_ℓ directions, and no skipped
    # direction scores above a kept one in the same layer.
    for s, r, w in zip(spectra, ranks, widths):
        if 0 < r < len(s):
            assert s[r - 1] >= s[r]


@pytest.mark.parametrize("seed", range(30))
def test_matches_brute_force_equal_widths(seed):
    rng = np.random.default_rng(seed)
    spectra = random_spectra(rng, 3)
    widths = [5, 5, 5]
    budget = int(rng.integers(0, 70))
    ranks = greedy_allocate(spectra, widths, budget)
    assert np.isclose(captured(spectra, ranks), brute_force(spectra, widths, budget))


@pytest.mark.parametrize("seed", range(30))
def test_matches_brute_force_at_breakpoints(seed):
    """With unequal widths the greedy ratio rule is exact whenever the budget equals the cost of a
    prefix of the score-sorted list (where the fractional relaxation is integral)."""
    rng = np.random.default_rng(seed)
    spectra = random_spectra(rng, 3)
    widths = rng.integers(1, 6, size=3).tolist()
    items = sorted(((s[i] ** 2 / widths[l], l) for l, s in enumerate(spectra) for i in range(len(s))), reverse=True)
    k = int(rng.integers(0, len(items) + 1))
    budget = sum(widths[l] for _, l in items[:k])
    ranks = greedy_allocate(spectra, widths, budget)
    assert param_count(ranks, widths) == budget
    assert np.isclose(captured(spectra, ranks), brute_force(spectra, widths, budget))


def test_min_score_threshold():
    spectra = [np.array([3.0, 1.0]), np.array([2.0, 0.5])]
    ranks = greedy_allocate(spectra, [1, 1], budget=100, min_score=1.5)
    assert ranks == [1, 1]  # 9 and 4 pass, 1 and 0.25 do not


def test_uniform_and_random_and_envelope_respect_budget():
    rng = np.random.default_rng(0)
    widths, maxr = [10, 20, 30, 40], [8, 8, 16, 16]
    for budget in [0, 50, 333, 1000]:
        for ranks in (uniform_allocate(widths, budget, maxr), random_allocate(widths, budget, maxr, rng),
                      envelope_allocate([3, 2, 4, 1], [1, 1, 1.5, 0.8], widths, budget, maxr)):
            assert param_count(ranks, widths) <= budget
            assert all(0 <= r <= m for r, m in zip(ranks, maxr))


def test_envelope_matches_closed_form_common_alpha():
    C, w, alpha = np.array([4.0, 2.0, 3.0]), np.array([100, 200, 150]), 1.0
    ranks = envelope_allocate(C, [alpha] * 3, w, budget=10_000, max_ranks=[1000] * 3)
    ideal = (C**2 / w) ** (1 / (2 * alpha))
    assert np.allclose(np.array(ranks) / sum(ranks), ideal / ideal.sum(), atol=0.02)


def test_b2_ratio_is_one_iff_homogeneous():
    w = np.array([100.0, 200, 300])
    assert np.isclose(b2_ratio(2.0 * w, w, 1.0), 1.0)
    assert b2_ratio(np.array([1.0, 5.0, 2.0]) * w, w, 1.0) > 1.0


def test_b2_ratio_matches_continuous_optimum():
    """B2 is the ratio of power-law tails Σ a_ℓ r_ℓ^{1-2α} at uniform vs optimal r_ℓ ∝ (a_ℓ/w_ℓ)^{1/(2α)}."""
    a, w, alpha, P = np.array([9.0, 1.0, 4.0]), np.array([50.0, 80, 120]), 1.3, 1000.0
    tail = lambda r: np.sum(a * r ** (1 - 2 * alpha))
    r_u = np.full(3, P / w.sum())
    r_o = (a / w) ** (1 / (2 * alpha))
    r_o *= P / np.sum(r_o * w)
    assert np.isclose(tail(r_u) / tail(r_o), b2_ratio(a, w, alpha))


def test_tail_energy():
    assert np.isclose(tail_energy([np.array([3.0, 2.0, 1.0])], [1]), 5.0)


def test_continuous_rank():
    from optimal_lora_rank.allocation import continuous_rank, predict_rank
    C, a = 3.0, 0.8
    s = C * np.arange(1, 129) ** -a
    for thr in (2.0, 0.5, 0.01, 1e-3):
        rho = continuous_rank(s, thr)
        assert np.isclose(rho, (C**2 / thr) ** (1 / (2 * a)))
        assert predict_rank(s, thr) == min(int(np.floor(rho)), len(s))  # ρ past the end is extrapolated


@pytest.mark.parametrize("seed", range(6))
def test_exact_allocate_matches_brute_force(seed):
    from optimal_lora_rank.allocation import exact_allocate, tail_energy
    rng = np.random.default_rng(seed)
    L = 3
    widths = list(rng.choice([2, 3, 4, 6], size=L))
    spectra = [np.sort(rng.exponential(size=5))[::-1] * rng.uniform(0.5, 3) for _ in range(L)]
    budget = int(rng.integers(5, 40))
    best = min((tail_energy(spectra, r), r) for r in itertools.product(range(6), repeat=L)
               if sum(a * w for a, w in zip(r, widths)) <= budget)
    got = exact_allocate(spectra, widths, budget)
    assert sum(a * w for a, w in zip(got, widths)) <= budget
    assert np.isclose(tail_energy(spectra, got), best[0])


def test_exact_allocate_equals_greedy_for_equal_widths():
    from optimal_lora_rank.allocation import exact_allocate, tail_energy
    rng = np.random.default_rng(0)
    spectra = [np.sort(rng.exponential(size=10))[::-1] for _ in range(4)]
    for budget in (5, 17, 30):
        assert np.isclose(tail_energy(spectra, exact_allocate(spectra, [3] * 4, budget)),
                          tail_energy(spectra, greedy_allocate(spectra, [3] * 4, budget)))


def test_debias_and_fill():
    from optimal_lora_rank.e2 import debias, greedy_then_fill
    rng = np.random.default_rng(0)
    d_in, d_out, tau2 = 60, 40, 0.01
    s = np.linalg.svd(np.sqrt(tau2) * rng.standard_normal((d_out, d_in)), compute_uv=False)
    assert debias(s, tau2, d_in, d_out).max() < 0.15 * s.max()  # pure noise is (nearly) removed
    assert np.all(debias(s, tau2, d_in, d_out, "gd") == 0)
    big = np.array([10.0, 5.0])
    assert np.allclose(debias(big, tau2, d_in, d_out), np.sqrt(big**2 - tau2 * (np.sqrt(60) + np.sqrt(40)) ** 2))
    prim = [np.array([3.0, 0, 0]), np.array([2.0, 1.0, 0])]
    fall = [np.array([3.0, 2.5, 0.1]), np.array([2.0, 1.0, 0.5])]
    r = greedy_then_fill(prim, fall, [1, 1], 5, [3, 3])
    assert sum(r) == 5 and r[0] >= 1 and r[1] >= 2
