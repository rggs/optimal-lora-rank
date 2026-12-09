import Mathlib

/-!
# Choosing the rank at the noise floor

The calculation shared by Theorem A(i) and Theorem B1(iii), Step 1. For a noise floor `φ > 0`
and a power-law envelope `C² i^{−2α}`, let `ρ = (C²/φ)^{1/(2α)}`, where the envelope crosses the
floor (`C² ρ^{−2α} = φ`), and `r̄ = ⌈ρ⌉`. If `ρ ≥ 1`:

* `C²/(2α − 1) · r̄^{1−2α} ≤ φρ/(2α − 1)` (`tail_at_ceil_le`);
* `r̄ ≤ 2ρ` (`ceil_le_two_mul`);
* `φρ = C^{1/α} φ^{1 − 1/(2α)}` (`floor_mul_rho`).
-/

namespace LoraRank

namespace RankChoice

variable {α C φ : ℝ}

/-- `ρ = (C²/φ)^{1/(2α)}`. -/
noncomputable def rho (α C φ : ℝ) : ℝ := (C ^ 2 / φ) ^ (1 / (2 * α))

lemma rho_pos (hC : 0 < C) (hφ : 0 < φ) : 0 < rho α C φ := by unfold rho; positivity

/-- `ρ^{2α} = C²/φ`. -/
lemma rho_rpow (hα : 1 / 2 < α) (hC : 0 < C) (hφ : 0 < φ) :
    rho α C φ ^ (2 * α) = C ^ 2 / φ := by
  rw [rho, one_div, Real.rpow_inv_rpow (by positivity) (by linarith)]

/-- `C² ρ^{1−2α} = φρ`. -/
lemma sq_mul_rho_rpow (hα : 1 / 2 < α) (hC : 0 < C) (hφ : 0 < φ) :
    C ^ 2 * rho α C φ ^ (1 - 2 * α) = φ * rho α C φ := by
  have hρ := rho_pos (α := α) hC hφ
  rw [Real.rpow_sub hρ, Real.rpow_one, rho_rpow hα hC hφ]
  field_simp

/-- `r̄ = ⌈ρ⌉ ≤ 2ρ` when `ρ ≥ 1`. -/
lemma ceil_le_two_mul {ρ : ℝ} (hρ : 1 ≤ ρ) : (⌈ρ⌉₊ : ℝ) ≤ 2 * ρ := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ ρ)
  linarith

/-- **Approximation at `r̄ = ⌈ρ⌉`.** `C²/(2α − 1) · r̄^{1−2α} ≤ φρ/(2α − 1)`. -/
lemma tail_at_ceil_le (hα : 1 / 2 < α) (hC : 0 < C) (hφ : 0 < φ) :
    C ^ 2 / (2 * α - 1) * (⌈rho α C φ⌉₊ : ℝ) ^ (1 - 2 * α) ≤
      φ * rho α C φ / (2 * α - 1) := by
  have hρ := rho_pos (α := α) hC hφ
  have h2α : 0 < 2 * α - 1 := by linarith
  have hle : (⌈rho α C φ⌉₊ : ℝ) ^ (1 - 2 * α) ≤ rho α C φ ^ (1 - 2 * α) :=
    Real.rpow_le_rpow_of_nonpos hρ (Nat.le_ceil _) (by linarith)
  rw [← sq_mul_rho_rpow hα hC hφ, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h2α]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- `φρ = C^{1/α} φ^{1 − 1/(2α)}`. -/
lemma floor_mul_rho (hα : 1 / 2 < α) (hC : 0 < C) (hφ : 0 < φ) :
    φ * rho α C φ = C ^ (1 / α) * φ ^ (1 - 1 / (2 * α)) := by
  have hα0 : α ≠ 0 := by intro h; rw [h] at hα; norm_num at hα
  have hC2 : (C ^ 2) ^ (1 / (2 * α)) = C ^ (1 / α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]
    congr 1
    field_simp
    norm_num
  rw [rho, Real.div_rpow (by positivity) hφ.le, hC2, Real.rpow_sub hφ, Real.rpow_one]
  have : 0 < φ ^ (1 / (2 * α)) := by positivity
  field_simp

end RankChoice

end LoraRank
