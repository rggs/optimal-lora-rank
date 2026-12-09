import Mathlib

/-!
# Power-law tail bound

For `α > 1/2` and `r ≥ 1`: `∑_{i>r} i^{−2α} ≤ r^{1−2α}/(2α − 1)`.

Written 0-indexed and truncated at any `N`: `∑_{i ∈ [r, N)} (i+1)^{−2α} ≤ r^{1−2α}/(2α − 1)`.
The proof is the paper's: `i^{−2α} ≤ ∫_{i−1}^{i} t^{−2α} dt`, summed, and the integral is
`(r^{1−2α} − N^{1−2α})/(2α − 1) ≤ r^{1−2α}/(2α − 1)`.
-/

open Finset

namespace LoraRank

/-- **Power-law tail bound.** `∑_{r ≤ i < N} (i+1)^{−2α} ≤ r^{1−2α}/(2α − 1)` for `r ≥ 1`,
`α > 1/2`. -/
theorem sum_rpow_tail_le {α : ℝ} (hα : 1 / 2 < α) {r : ℕ} (hr : 1 ≤ r) (N : ℕ) :
    ∑ i ∈ Ico r N, ((i : ℝ) + 1) ^ (-(2 * α)) ≤ (r : ℝ) ^ (1 - 2 * α) / (2 * α - 1) := by
  have h2α : 0 < 2 * α - 1 := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rcases le_or_gt N r with hN | hN
  · rw [Ico_eq_empty_of_le hN, sum_empty]; positivity
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(2 * α))) (Set.Icc (r : ℝ) N) :=
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (hr0.trans_le hx.1) hxy (by linarith)
  have h := hanti.sum_le_integral_Ico hN.le
  have h0 : (0 : ℝ) ∉ Set.uIcc (r : ℝ) N := by
    rw [Set.uIcc_of_le (by exact_mod_cast hN.le)]
    exact fun h => absurd h.1 (not_le.2 hr0)
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)] at h
  push_cast at h
  have hNp : 0 ≤ (N : ℝ) ^ (1 - 2 * α) := by positivity
  have he : -(2 * α) + 1 = 1 - 2 * α := by ring
  rw [he] at h
  calc _ ≤ _ := h
    _ = ((r : ℝ) ^ (1 - 2 * α) - (N : ℝ) ^ (1 - 2 * α)) / (2 * α - 1) := by
        rw [div_eq_div_iff (by linarith) h2α.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ hNp) h2α.le

end LoraRank
