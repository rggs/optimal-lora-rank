import LoraRank.LinAlg.Adjoint
import LoraRank.LinAlg.Multiplicative
import LoraRank.LinAlg.Weyl

/-!
# Proposition B4, Step 2: the spectrum sandwich

Per layer, the pilot's weighted matrix is `M̂ = M* G + N`, where `M* = Δ* R` is the true weighted
target, `G G ᵀ = S_ℓℓ` has eigenvalues in `[1/2, 3/2]` (stated as quadratic-form bounds, the form
produced by `submatrix_quadForm_bounds`), and `N` is the pilot error, with `η = ‖N‖_op = σ₀(N)`.
Then for every `i`,

  `s_i/√2 − η ≤ ŝ_i ≤ √(3/2) s_i + η`,   `s_i = σᵢ(M*)`, `ŝ_i = σᵢ(M̂)`.

The proof is the paper's: the singular values of `G` lie in `[1/√2, √(3/2)]`
(`msv_bounds_of_mul_transpose`), the multiplicative bounds (`msv_mul_bounds`), and Weyl
(`abs_sv_add_sub_le`).
-/

open scoped Matrix

namespace LoraRank

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Proposition B4, Step 2.** If `xᵀx/2 ≤ xᵀ(G Gᵀ)x ≤ 3xᵀx/2` for all `x`, then
`σᵢ(M*)/√2 − σ₀(N) ≤ σᵢ(M* G + N) ≤ √(3/2) σᵢ(M*) + σ₀(N)`. -/
theorem pilot_spectrum_sandwich (Ms : Matrix m n ℝ) (G : Matrix n n ℝ) (N : Matrix m n ℝ)
    (hG : ∀ x : n → ℝ, 1 / 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((G * Gᵀ) *ᵥ x) ∧
      x ⬝ᵥ ((G * Gᵀ) *ᵥ x) ≤ 3 / 2 * (x ⬝ᵥ x)) (i : ℕ) :
    1 / √2 * msv Ms i - msv N 0 ≤ msv (Ms * G + N) i ∧
      msv (Ms * G + N) i ≤ √(3 / 2) * msv Ms i + msv N 0 := by
  obtain ⟨hGup, hGlo⟩ := msv_bounds_of_mul_transpose G (by norm_num) (by norm_num) hG
  have hW := abs_sv_add_sub_le (Matrix.toEuclideanLin (Ms * G)) (Matrix.toEuclideanLin N) i
  rw [← map_add] at hW
  change |msv (Ms * G + N) i - msv (Ms * G) i| ≤ msv N 0 at hW
  obtain ⟨hlo, hup⟩ := msv_mul_bounds Ms G i
  have hs := sv_nonneg (Matrix.toEuclideanLin Ms) i
  change 0 ≤ msv Ms i at hs
  refine ⟨?_, ?_⟩
  · -- lower bound: `σᵢ(M* G) ≥ σᵢ(M*) σ_min(G) ≥ σᵢ(M*)/√2`
    have hmul : 1 / √2 * msv Ms i ≤ msv (Ms * G) i := by
      rcases Nat.eq_zero_or_pos (Fintype.card n) with hc | hc
      · have h0 : msv Ms i = 0 := sv_of_le _ (by simp [hc])
        rw [h0, mul_zero]
        exact sv_nonneg _ _
      · have hmin := hGlo (Fintype.card n - 1) (by omega)
        rw [show √(1 / 2 : ℝ) = 1 / √2 by rw [one_div, Real.sqrt_inv, one_div]] at hmin
        calc 1 / √2 * msv Ms i ≤ msv G (Fintype.card n - 1) * msv Ms i :=
              mul_le_mul_of_nonneg_right hmin hs
          _ = msv Ms i * msv G (Fintype.card n - 1) := mul_comm _ _
          _ ≤ _ := hlo
    linarith [(abs_le.1 hW).1]
  · -- upper bound: `σᵢ(M* G) ≤ σᵢ(M*) ‖G‖ ≤ √(3/2) σᵢ(M*)`
    have hmul : msv (Ms * G) i ≤ √(3 / 2) * msv Ms i := by
      calc msv (Ms * G) i ≤ msv Ms i * msv G 0 := hup
        _ ≤ msv Ms i * √(3 / 2) := mul_le_mul_of_nonneg_left (hGup 0) hs
        _ = _ := mul_comm _ _
    linarith [(abs_le.1 hW).2]

end LoraRank
