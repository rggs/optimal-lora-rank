import Mathlib

/-!
# Two-point weighted AM-GM with its equality case, and the tangent bound for `t^{−p}`

These replace the two Hölder applications of Theorem B2 (Mathlib has Hölder for finite sums,
but not its equality case; it does have AM-GM's).

* `amgm2_le`, `amgm2_eq_iff`: `x^θ y^{1−θ} ≤ θx + (1−θ)y` for `0 < θ < 1`, `x, y ≥ 0`, with
  equality iff `x = y`.
* `tangent_le`, `tangent_eq_iff`: `1 + p ≤ t^{−p} + p t` for `p, t > 0`, with equality iff
  `t = 1` (the tangent line of the convex function `t^{−p}` at `t = 1`).
-/

open Finset

namespace LoraRank

/-- **Weighted AM-GM, two points.** `x^θ y^{1−θ} ≤ θx + (1−θ)y` for `0 < θ < 1`, `x, y ≥ 0`. -/
theorem amgm2_le {θ x y : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ θ * y ^ (1 - θ) ≤ θ * x + (1 - θ) * y := by
  have := Real.geom_mean_le_arith_mean_weighted (s := univ) ![θ, 1 - θ] ![x, y]
    (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two])
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using this

/-- **Weighted AM-GM, equality case.** For `0 < θ < 1` and `x, y ≥ 0`,
`x^θ y^{1−θ} = θx + (1−θ)y ↔ x = y`. -/
theorem amgm2_eq_iff {θ x y : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ θ * y ^ (1 - θ) = θ * x + (1 - θ) * y ↔ x = y := by
  have := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos (s := univ) ![θ, 1 - θ] ![x, y]
    (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two])
    (by intro i _; fin_cases i <;> simpa)
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, mem_univ, forall_const, Fin.forall_fin_two]
    at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [this]
  constructor
  · rintro ⟨⟨-, h⟩, -⟩; exact h
  · rintro rfl; simp

/-- **Tangent bound.** For `p, t > 0`: `1 + p ≤ t^{−p} + p t`. -/
theorem tangent_le {p t : ℝ} (hp : 0 < p) (ht : 0 < t) : 1 + p ≤ t ^ (-p) + p * t := by
  set θ := 1 / (1 + p)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hgm : (t ^ (-p)) ^ θ * t ^ (1 - θ) = 1 := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    have : -p * θ + (1 - θ) = 0 := by simp only [θ]; field_simp; ring
    rw [this, Real.rpow_zero]
  have := amgm2_le hθ0 hθ1 (Real.rpow_nonneg ht.le (-p)) ht.le
  rw [hgm] at this
  have h1p : 0 < 1 + p := by linarith
  have := mul_le_mul_of_nonneg_left this h1p.le
  have e1 : (1 + p) * (θ * t ^ (-p) + (1 - θ) * t) = t ^ (-p) + p * t := by
    simp only [θ]; field_simp; ring
  linarith

/-- **Tangent bound, equality case.** For `p, t > 0`: `t^{−p} + p t = 1 + p ↔ t = 1`. -/
theorem tangent_eq_iff {p t : ℝ} (hp : 0 < p) (ht : 0 < t) : t ^ (-p) + p * t = 1 + p ↔ t = 1 := by
  constructor
  · intro h
    set θ := 1 / (1 + p)
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hgm : (t ^ (-p)) ^ θ * t ^ (1 - θ) = 1 := by
      rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      have : -p * θ + (1 - θ) = 0 := by simp only [θ]; field_simp; ring
      rw [this, Real.rpow_zero]
    have heq : (t ^ (-p)) ^ θ * t ^ (1 - θ) = θ * t ^ (-p) + (1 - θ) * t := by
      rw [hgm]
      have e1 : θ * t ^ (-p) + (1 - θ) * t = (t ^ (-p) + p * t) / (1 + p) := by
        simp only [θ]; field_simp; ring
      rw [e1, h, div_self (by linarith)]
    have hxy := (amgm2_eq_iff hθ0 hθ1 (Real.rpow_nonneg ht.le (-p)) ht.le).1 heq
    by_contra hne
    have : t ^ (-p) = t ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hxy
    rw [Real.rpow_right_inj ht hne] at this
    linarith
  · rintro rfl
    simp [Real.one_rpow]

end LoraRank
