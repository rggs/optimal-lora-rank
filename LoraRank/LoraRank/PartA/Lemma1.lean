import LoraRank.LinAlg.EckartYoung
import LoraRank.LinAlg.WeightedNorm
import LoraRank.LinAlg.RankInvariance
import LoraRank.PartA.PowerTail

/-!
# Lemma 1: approximation error (Eckart–Young–Mirsky with covariance)

For `Δ*` and a square root `R` of the covariance (`R Rᵀ = Σ`, `R` invertible),

  `min_{rank Δ ≤ r} ‖Δ − Δ*‖_Σ² = ∑_{i>r} σᵢ(Δ* R)² =: T(r)`,

attained at `[Δ* R]_r R⁻¹`. The paper takes `R = Σ^{1/2}` (`notes/discrepancies.md`, C2; any `R`
with `R Rᵀ = Σ` gives the same singular values of `Δ* R`). Under (A3),
`σᵢ(M*) ≤ C i^{−α}`, the tail satisfies `T(r) ≤ C² r^{1−2α}/(2α − 1)` for `r ≥ 1`.

Singular values are 0-indexed in Lean: `sv T i` is the paper's `σ_{i+1}`, and (A3) reads
`sv T i ≤ C (i+1)^{−α}`.
-/

open Module Finset
open scoped Matrix

namespace LoraRank

section Tail

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Lemma 1, tail bound.** If `σᵢ(T) ≤ C i^{−α}` (1-indexed) with `α > 1/2`, then for `r ≥ 1`,
`T(r) = ∑_{i>r} σᵢ(T)² ≤ C² r^{1−2α}/(2α − 1)`. -/
theorem tailSq_le_of_powerLaw (T : E →ₗ[ℝ] F) {α C : ℝ} (hα : 1 / 2 < α)
    (h : ∀ i : ℕ, sv T i ≤ C * ((i : ℝ) + 1) ^ (-α)) {r : ℕ} (hr : 1 ≤ r) :
    tailSq T r ≤ C ^ 2 / (2 * α - 1) * (r : ℝ) ^ (1 - 2 * α) := by
  have hterm : ∀ i : ℕ, sv T i ^ 2 ≤ C ^ 2 * ((i : ℝ) + 1) ^ (-(2 * α)) := fun i => by
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    calc sv T i ^ 2 ≤ (C * ((i : ℝ) + 1) ^ (-α)) ^ 2 :=
          pow_le_pow_left₀ (sv_nonneg T i) (h i) 2
      _ = C ^ 2 * ((i : ℝ) + 1) ^ (-(2 * α)) := by
          rw [mul_pow, ← Real.rpow_natCast (((i : ℝ) + 1) ^ (-α)), ← Real.rpow_mul hi.le]
          congr 2
          push_cast
          ring
  calc tailSq T r ≤ ∑ i ∈ Ico r (finrank ℝ E), C ^ 2 * ((i : ℝ) + 1) ^ (-(2 * α)) :=
        sum_le_sum fun i _ => hterm i
    _ = C ^ 2 * ∑ i ∈ Ico r (finrank ℝ E), ((i : ℝ) + 1) ^ (-(2 * α)) := by rw [mul_sum]
    _ ≤ C ^ 2 * ((r : ℝ) ^ (1 - 2 * α) / (2 * α - 1)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_tail_le hα hr _) (sq_nonneg C)
    _ = C ^ 2 / (2 * α - 1) * (r : ℝ) ^ (1 - 2 * α) := by ring

end Tail

section Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `‖Δ − Δ*‖_Σ² = ‖Δ* R − Δ R‖_F²` when `R Rᵀ = Σ`. -/
lemma wSq_sub_eq_frobSq (Δs Δ : Matrix m n ℝ) {S R : Matrix n n ℝ} (hR : R * Rᵀ = S) :
    wSq (Δ - Δs) S = frobSq (Δs * R - Δ * R) := by
  rw [wSq_eq_frobSq _ hR, Matrix.sub_mul, frobSq_sub_comm]

/-- **Lemma 1 (Eckart–Young–Mirsky with covariance).** With `R Rᵀ = Σ` and `R` invertible,
`min_{rank Δ ≤ r} ‖Δ − Δ*‖_Σ² = ∑_{i>r} σᵢ(Δ* R)²`. -/
theorem lemma1 (Δs : Matrix m n ℝ) {S R : Matrix n n ℝ} (hR : R * Rᵀ = S) (hdet : IsUnit R.det)
    (r : ℕ) :
    IsLeast {x | ∃ Δ : Matrix m n ℝ, Δ.rank ≤ r ∧ x = wSq (Δ - Δs) S} (mtailSq (Δs * R) r) := by
  obtain ⟨⟨B, hB, hx⟩, hlow⟩ := eckart_young_matrix (Δs * R) r
  refine ⟨⟨B * R⁻¹, ?_, ?_⟩, ?_⟩
  · rw [rank_mul_invertible_right _ _ (Matrix.isUnit_nonsing_inv_det R hdet)]
    exact hB
  · rw [wSq_sub_eq_frobSq _ _ hR, Matrix.mul_assoc, Matrix.nonsing_inv_mul R hdet,
      Matrix.mul_one]
    exact hx
  · rintro _ ⟨Δ, hΔ, rfl⟩
    rw [wSq_sub_eq_frobSq _ _ hR]
    exact hlow ⟨Δ * R, by rw [rank_mul_invertible_right _ _ hdet]; exact hΔ, rfl⟩

/-- **Lemma 1, minimizer.** The minimum is attained at `[Δ* R]_r R⁻¹`, where `[·]_r` is the
truncated SVD. -/
theorem lemma1_attained (Δs : Matrix m n ℝ) {S R : Matrix n n ℝ} (hR : R * Rᵀ = S)
    (hdet : IsUnit R.det) (r : ℕ) :
    let Δr := Matrix.toEuclideanLin.symm (trunc (Matrix.toEuclideanLin (Δs * R)) r) * R⁻¹
    Δr.rank ≤ r ∧ wSq (Δr - Δs) S = mtailSq (Δs * R) r := by
  intro Δr
  refine ⟨?_, ?_⟩
  · rw [rank_mul_invertible_right _ _ (Matrix.isUnit_nonsing_inv_det R hdet),
      rank_eq_finrank_range, LinearEquiv.apply_symm_apply]
    exact rank_trunc_le _ r
  · rw [wSq_sub_eq_frobSq _ _ hR, Matrix.mul_assoc, Matrix.nonsing_inv_mul R hdet,
      Matrix.mul_one, ← hsSq_toEuclideanLin, map_sub, LinearEquiv.apply_symm_apply,
      hsSq_sub_trunc]

/-- **Lemma 1, tail bound (matrix form).** Under (A3), `σᵢ(M*) ≤ C i^{−α}` (1-indexed), for
`r ≥ 1`: `T(r) ≤ C² r^{1−2α}/(2α − 1)`. -/
theorem lemma1_tail (M : Matrix m n ℝ) {α C : ℝ} (hα : 1 / 2 < α)
    (hA3 : ∀ i : ℕ, msv M i ≤ C * ((i : ℝ) + 1) ^ (-α)) {r : ℕ} (hr : 1 ≤ r) :
    mtailSq M r ≤ C ^ 2 / (2 * α - 1) * (r : ℝ) ^ (1 - 2 * α) :=
  tailSq_le_of_powerLaw _ hα hA3 hr

end Matrix

end LoraRank
