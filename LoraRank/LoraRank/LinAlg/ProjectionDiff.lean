import LoraRank.LinAlg.HilbertSchmidt

/-!
# `‖PPᵀ − QQᵀ‖_F ≤ 2 ‖P − Q‖_F` for matrices with orthonormal columns

Used in Theorem A(ii), Step 3. Also: `‖P X‖_F = ‖X‖_F` and `‖X Qᵀ‖_F = ‖X‖_F` when `PᵀP = QᵀQ = I`,
and `‖P‖_F² = r` for `P ∈ ℝ^{m×r}` with orthonormal columns.
-/

open scoped Matrix

namespace LoraRank

variable {m r k : Type*} [Fintype m] [Fintype r] [Fintype k]
  [DecidableEq m] [DecidableEq r] [DecidableEq k]

/-- `‖P X‖_F = ‖X‖_F` when `Pᵀ P = I`. -/
lemma frobSq_mul_left_of_orthonormal {P : Matrix m r ℝ} (hP : Pᵀ * P = 1) (X : Matrix r k ℝ) :
    frobSq (P * X) = frobSq X := by
  rw [frobSq_eq_trace_transpose_mul, frobSq_eq_trace_transpose_mul, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hP, Matrix.one_mul]

/-- `‖X Qᵀ‖_F = ‖X‖_F` when `Qᵀ Q = I`. -/
lemma frobSq_mul_transpose_of_orthonormal {Q : Matrix m r ℝ} (hQ : Qᵀ * Q = 1)
    (X : Matrix k r ℝ) : frobSq (X * Qᵀ) = frobSq X := by
  rw [frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]

/-- `‖P‖_F² = r` for `P` with orthonormal columns. -/
lemma frobSq_of_orthonormal {P : Matrix m r ℝ} (hP : Pᵀ * P = 1) :
    frobSq P = Fintype.card r := by
  rw [frobSq_eq_trace_transpose_mul, hP, Matrix.trace_one]

/-- **`‖PPᵀ − QQᵀ‖_F ≤ 2‖P − Q‖_F`** for `P, Q` with orthonormal columns. -/
theorem frob_proj_sub_le {P Q : Matrix m r ℝ} (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) :
    frob (P * Pᵀ - Q * Qᵀ) ≤ 2 * frob (P - Q) := by
  have e : P * Pᵀ - Q * Qᵀ = P * (P - Q)ᵀ + (P - Q) * Qᵀ := by
    simp only [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
  have h1 : frob (P * (P - Q)ᵀ) = frob (P - Q) := by
    rw [frob, frobSq_mul_left_of_orthonormal hP, frobSq_transpose, frob]
  have h2 : frob ((P - Q) * Qᵀ) = frob (P - Q) := by
    rw [frob, frobSq_mul_transpose_of_orthonormal hQ, frob]
  rw [e]
  calc frob (P * (P - Q)ᵀ + (P - Q) * Qᵀ) ≤ frob (P * (P - Q)ᵀ) + frob ((P - Q) * Qᵀ) :=
        frob_add_le _ _
    _ = 2 * frob (P - Q) := by rw [h1, h2]; ring

end LoraRank
