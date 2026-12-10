import Mathlib
import LoraRank.LinAlg.HilbertSchmidt

/-!
# The PSD square root as an instance of `R Rᵀ = Σ`

Most statements take any factor `R` with `R Rᵀ = Σ` (`notes/discrepancies.md`, C2). This file
shows that the paper's choice `R = Σ^{1/2}` (Mathlib's `CFC.sqrt`, under `open scoped MatrixOrder`)
qualifies:

* `sqrt_mul_transpose_sqrt`: `Σ^{1/2} (Σ^{1/2})ᵀ = Σ` for `Σ ⪰ 0`;
* `isUnit_det_sqrt`: `Σ^{1/2}` is invertible for `Σ ≻ 0`.
-/

open scoped MatrixOrder Matrix

namespace LoraRank

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Σ^{1/2}` is symmetric. -/
lemma transpose_sqrt (S : Matrix n n ℝ) : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  have h := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- `Σ^{1/2} (Σ^{1/2})ᵀ = Σ` for positive semidefinite `Σ`. -/
theorem sqrt_mul_transpose_sqrt {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
  rw [transpose_sqrt]
  exact CFC.sqrt_mul_sqrt_self S hS.nonneg

/-- `Σ^{1/2}` is invertible for positive definite `Σ`. -/
theorem isUnit_det_sqrt {S : Matrix n n ℝ} (hS : S.PosDef) : IsUnit (CFC.sqrt S).det := by
  rw [Matrix.PosSemidef.det_sqrt hS.posSemidef, isUnit_iff_ne_zero]
  have := hS.det_pos
  simp only [RCLike.sqrt_of_nonneg this.le]
  exact (Real.sqrt_pos.2 this).ne'

/-- `RRᵀ ≻ 0` for invertible `R`. -/
lemma posDef_mul_transpose_self {R : Matrix n n ℝ} (hdet : IsUnit R.det) : (R * Rᵀ).PosDef := by
  have h := Matrix.PosDef.one.mul_mul_conjTranspose_same (B := R)
    (Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det R).2 hdet))
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

end LoraRank
