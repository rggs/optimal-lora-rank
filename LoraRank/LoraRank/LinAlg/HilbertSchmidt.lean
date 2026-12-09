import LoraRank.LinAlg.Weyl

/-!
# Hilbert–Schmidt (Frobenius) norm, and the matrix ↔ linear-map bridge

* `hsSq T = tr(T† T) = ‖T‖_F²`, computable in any orthonormal basis (`hsSq_eq_sum_norm_sq`)
  and equal to `∑ᵢ σᵢ(T)²` (`hsSq_eq_sum_sv_sq`).
* `hsInner S T = tr(S† T) = ⟨S, T⟩_F`.
* For matrices: `frobSq A = ∑ᵢⱼ Aᵢⱼ²`, `frob A = √(frobSq A)`, `msv A i = σᵢ(A)`, and the bridges
  `hsSq (toEuclideanLin A) = frobSq A`, `A.rank = finrank (range (toEuclideanLin A))`.
-/

open Module InnerProductSpace LinearMap
open scoped RealInnerProductSpace Matrix

set_option linter.unusedSectionVars false

namespace LoraRank

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Squared Hilbert–Schmidt (Frobenius) norm `‖T‖_F² = tr(T† T)`. -/
noncomputable def hsSq (T : E →ₗ[ℝ] F) : ℝ := LinearMap.trace ℝ E (adjoint T ∘ₗ T)

/-- Hilbert–Schmidt (Frobenius) inner product `⟨S, T⟩_F = tr(S† T)`. -/
noncomputable def hsInner (S T : E →ₗ[ℝ] F) : ℝ := LinearMap.trace ℝ E (adjoint S ∘ₗ T)

/-- `⟨S, T⟩_F = ∑ₖ ⟪S bₖ, T bₖ⟫` in any orthonormal basis. -/
lemma hsInner_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (S T : E →ₗ[ℝ] F) :
    hsInner S T = ∑ k, ⟪S (b k), T (b k)⟫ := by
  rw [hsInner, trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [comp_apply, adjoint_inner_right]

/-- `‖T‖_F² = ∑ₖ ‖T bₖ‖²` in any orthonormal basis. -/
lemma hsSq_eq_sum_norm_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : E →ₗ[ℝ] F) : hsSq T = ∑ k, ‖T (b k)‖ ^ 2 := by
  rw [hsSq, ← hsInner, hsInner_eq_sum b]
  simp

lemma hsSq_nonneg (T : E →ₗ[ℝ] F) : 0 ≤ hsSq T := by
  rw [hsSq_eq_sum_norm_sq (stdOrthonormalBasis ℝ E)]
  positivity

/-- `‖T‖_F² = ∑ᵢ σᵢ(T)²`. -/
theorem hsSq_eq_sum_sv_sq (T : E →ₗ[ℝ] F) :
    hsSq T = ∑ i ∈ Finset.range (finrank ℝ E), (sv T i) ^ 2 := by
  rw [hsSq_eq_sum_norm_sq (rsv T)]
  simp_rw [norm_apply_rsv]
  exact Fin.sum_univ_eq_sum_range (fun i => (sv T i) ^ 2) _

/-! ### Matrices -/

section Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Squared Frobenius norm of a real matrix: `‖A‖_F² = ∑ᵢⱼ Aᵢⱼ²`. -/
def frobSq (A : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- Frobenius norm of a real matrix. -/
noncomputable def frob (A : Matrix m n ℝ) : ℝ := √(frobSq A)

/-- `σᵢ(A)` for a real matrix, 0-indexed (via `Matrix.toEuclideanLin`). -/
noncomputable abbrev msv (A : Matrix m n ℝ) (i : ℕ) : ℝ := sv (Matrix.toEuclideanLin A) i

lemma frobSq_nonneg (A : Matrix m n ℝ) : 0 ≤ frobSq A := by unfold frobSq; positivity

lemma frob_sq (A : Matrix m n ℝ) : frob A ^ 2 = frobSq A := Real.sq_sqrt (frobSq_nonneg A)

lemma toEuclideanLin_basisFun (A : Matrix m n ℝ) (j : n) :
    Matrix.toEuclideanLin A (EuclideanSpace.basisFun n ℝ j) = WithLp.toLp 2 (fun i => A i j) := by
  ext i
  simp [Matrix.toLpLin_apply]

/-- **Bridge**: the Hilbert–Schmidt norm of `toEuclideanLin A` is the Frobenius norm of `A`. -/
theorem hsSq_toEuclideanLin (A : Matrix m n ℝ) :
    hsSq (Matrix.toEuclideanLin A) = frobSq A := by
  rw [hsSq_eq_sum_norm_sq (EuclideanSpace.basisFun n ℝ), frobSq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toEuclideanLin_basisFun, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Bridge**: matrix rank is the dimension of the range of `toEuclideanLin A`. -/
theorem rank_eq_finrank_range (A : Matrix m n ℝ) :
    A.rank = finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.rank_eq_finrank_range_toLin A _ _

/-- `‖A‖_F² = ∑ᵢ σᵢ(A)²` for matrices. -/
theorem frobSq_eq_sum_msv_sq (A : Matrix m n ℝ) :
    frobSq A = ∑ i ∈ Finset.range (Fintype.card n), (msv A i) ^ 2 := by
  rw [← hsSq_toEuclideanLin, hsSq_eq_sum_sv_sq, finrank_euclideanSpace]

lemma frobSq_sub_comm (A B : Matrix m n ℝ) : frobSq (A - B) = frobSq (B - A) := by
  unfold frobSq
  congr 1; ext i; congr 1; ext j
  simp only [Matrix.sub_apply]; ring

lemma frobSq_transpose (A : Matrix m n ℝ) : frobSq Aᵀ = frobSq A := by
  unfold frobSq; rw [Finset.sum_comm]; rfl

/-- `frobSq A = tr(A Aᵀ)`. -/
lemma frobSq_eq_trace_mul_transpose (A : Matrix m n ℝ) : frobSq A = (A * Aᵀ).trace := by
  simp [frobSq, Matrix.trace, Matrix.mul_apply, sq]

/-- `frobSq A = tr(Aᵀ A)`. -/
lemma frobSq_eq_trace_transpose_mul (A : Matrix m n ℝ) : frobSq A = (Aᵀ * A).trace := by
  rw [← frobSq_transpose, frobSq_eq_trace_mul_transpose, Matrix.transpose_transpose]

/-- The Frobenius norm is the Euclidean norm of the entries. -/
lemma frob_eq_norm (A : Matrix m n ℝ) :
    frob A = ‖(WithLp.toLp 2 (fun p : m × n => A p.1 p.2) : EuclideanSpace ℝ (m × n))‖ := by
  rw [frob, EuclideanSpace.norm_eq, frobSq, ← Finset.univ_product_univ, Finset.sum_product]
  simp [Real.norm_eq_abs, sq_abs]

/-- Triangle inequality for the Frobenius norm. -/
lemma frob_add_le (A B : Matrix m n ℝ) : frob (A + B) ≤ frob A + frob B := by
  rw [frob_eq_norm, frob_eq_norm, frob_eq_norm]
  convert norm_add_le _ _ using 2
  ext p; simp

lemma frob_nonneg (A : Matrix m n ℝ) : 0 ≤ frob A := Real.sqrt_nonneg _

lemma frob_transpose (A : Matrix m n ℝ) : frob Aᵀ = frob A := by
  rw [frob, frob, frobSq_transpose]

end Matrix

end LoraRank
