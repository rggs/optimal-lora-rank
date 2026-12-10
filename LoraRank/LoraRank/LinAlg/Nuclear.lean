import LoraRank.LinAlg.EckartYoung

/-!
# Nuclear norm and trace duality

* `nuc T = ‖T‖_* = ∑ᵢ σᵢ(T)`.
* `nuc_le_sqrt_rank_mul`: `‖T‖_* ≤ √(rank T) · ‖T‖_F`.
* `hsInner_le` (trace duality): `⟨G, V⟩_F ≤ ‖G‖_op · ‖V‖_*`.
* Matrix forms `frobInner_le_msv_mul_mnuc`, `mnuc_le_sqrt_rank_mul`, and the combination used in
  Lemma 2, Step 2: `⟨G, V⟩_F ≤ √(rank V) · ‖G‖_op · ‖V‖_F`.
-/

open Module InnerProductSpace LinearMap
open scoped RealInnerProductSpace Matrix

set_option linter.unusedSectionVars false

namespace LoraRank

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Nuclear (trace) norm `‖T‖_* = ∑ᵢ σᵢ(T)`. -/
noncomputable def nuc (T : E →ₗ[ℝ] F) : ℝ := ∑ i ∈ Finset.range (finrank ℝ E), sv T i

lemma nuc_nonneg (T : E →ₗ[ℝ] F) : 0 ≤ nuc T :=
  Finset.sum_nonneg fun i _ => sv_nonneg T i

/-- `‖T‖_* ≤ √(rank T) · ‖T‖_F`. -/
theorem nuc_le_sqrt_rank_mul (T : E →ₗ[ℝ] F) :
    nuc T ≤ √(finrank ℝ (range T)) * √(hsSq T) := by
  set k := finrank ℝ (range T) with hk_def
  have hk : k ≤ finrank ℝ E := LinearMap.finrank_range_le T
  have h1 : nuc T = ∑ i ∈ Finset.range k, sv T i := by
    unfold nuc
    rw [← Finset.sum_range_add_sum_Ico _ hk,
      Finset.sum_eq_zero (fun i hi => sv_eq_zero_of_rank_le T (Finset.mem_Ico.1 hi).1), add_zero]
  have h2 : ∑ i ∈ Finset.range k, sv T i ^ 2 ≤ hsSq T := by
    rw [hsSq_eq_sum_sv_sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hk)
      fun _ _ _ => sq_nonneg _
  have h3 : (∑ i ∈ Finset.range k, sv T i) ^ 2 ≤ k * ∑ i ∈ Finset.range k, sv T i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun i => sv T i)
  rw [h1, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  calc (∑ i ∈ Finset.range k, sv T i) ^ 2 ≤ k * ∑ i ∈ Finset.range k, sv T i ^ 2 := h3
    _ ≤ k * hsSq T := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- **Trace duality**: `⟨G, V⟩_F ≤ ‖G‖_op · ‖V‖_*`. -/
theorem hsInner_le (G V : E →ₗ[ℝ] F) : hsInner G V ≤ sv G 0 * nuc V := by
  rw [hsInner_eq_sum (rsv V), nuc, ← Fin.sum_univ_eq_sum_range (fun i => sv V i), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  calc ⟪G (rsv V k), V (rsv V k)⟫ ≤ ‖G (rsv V k)‖ * ‖V (rsv V k)‖ := real_inner_le_norm _ _
    _ ≤ sv G 0 * sv V k := by
        rw [norm_apply_rsv]
        refine mul_le_mul_of_nonneg_right ?_ (sv_nonneg V k)
        simpa [(rsv V).orthonormal.1 k] using norm_apply_le_sv_zero G (rsv V k)

section Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Frobenius inner product `⟨A, B⟩_F = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`. -/
def frobInner (A B : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- Nuclear norm of a matrix. -/
noncomputable abbrev mnuc (A : Matrix m n ℝ) : ℝ := nuc (Matrix.toEuclideanLin A)

lemma hsInner_toEuclideanLin (A B : Matrix m n ℝ) :
    hsInner (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) = frobInner A B := by
  rw [hsInner_eq_sum (EuclideanSpace.basisFun n ℝ), frobInner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toEuclideanLin_basisFun, toEuclideanLin_basisFun]
  simp [PiLp.inner_apply, mul_comm]

/-- **Trace duality, matrix form**: `⟨G, V⟩_F ≤ ‖G‖_op · ‖V‖_*`. -/
theorem frobInner_le_msv_mul_mnuc (G V : Matrix m n ℝ) : frobInner G V ≤ msv G 0 * mnuc V := by
  rw [← hsInner_toEuclideanLin]; exact hsInner_le _ _

/-- `‖B‖_* ≤ √(rank B) · ‖B‖_F` for matrices. -/
theorem mnuc_le_sqrt_rank_mul (B : Matrix m n ℝ) : mnuc B ≤ √(B.rank) * frob B := by
  rw [rank_eq_finrank_range, frob, ← hsSq_toEuclideanLin]
  exact nuc_le_sqrt_rank_mul _

/-- Lemma 2, Step 2 (deterministic part): `⟨G, V⟩_F ≤ √(rank V) · ‖G‖_op · ‖V‖_F`. -/
theorem frobInner_le_sqrt_rank (G V : Matrix m n ℝ) :
    frobInner G V ≤ √(V.rank) * msv G 0 * frob V := by
  calc frobInner G V ≤ msv G 0 * mnuc V := frobInner_le_msv_mul_mnuc G V
    _ ≤ msv G 0 * (√(V.rank) * frob V) :=
        mul_le_mul_of_nonneg_left (mnuc_le_sqrt_rank_mul V) (sv_nonneg _ 0)
    _ = √(V.rank) * msv G 0 * frob V := by ring

lemma frobInner_comm (A B : Matrix m n ℝ) : frobInner A B = frobInner B A := by
  simp only [frobInner, mul_comm]

/-- `⟨QᵀX, T⟩_F = ⟨X, QT⟩_F`. -/
lemma frobInner_transpose_mul {k : Type*} [Fintype k] (Q : Matrix m k ℝ) (X : Matrix m n ℝ)
    (T : Matrix k n ℝ) : frobInner (Qᵀ * X) T = frobInner X (Q * T) := by
  simp only [frobInner, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ l : k, ∑ j : n, ∑ i : m, Q i l * X i j * T l j
        = ∑ l : k, ∑ i : m, ∑ j : n, Q i l * X i j * T l j :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ i : m, ∑ l : k, ∑ j : n, Q i l * X i j * T l j := Finset.sum_comm
    _ = ∑ i : m, ∑ j : n, ∑ l : k, X i j * (Q i l * T l j) :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- `‖A − B‖_F² = ‖A‖_F² − 2⟨A, B⟩_F + ‖B‖_F²`. -/
lemma frobSq_sub_eq (A B : Matrix m n ℝ) :
    frobSq (A - B) = frobSq A - 2 * frobInner A B + frobSq B := by
  simp only [frobSq, frobInner, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobInner_sub_right (A B C : Matrix m n ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp only [frobInner, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- `rank (A + B) ≤ rank A + rank B`. -/
lemma rank_add_le (A B : Matrix m n ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  have hadd : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := by
    ext x : 1; simp
  rw [Matrix.rank, Matrix.rank, Matrix.rank, hadd]
  calc finrank ℝ (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ finrank ℝ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

lemma rank_sub_le (A B : Matrix m n ℝ) : (A - B).rank ≤ A.rank + B.rank := by
  have h := rank_add_le A (-B)
  have hneg : (-B).rank = B.rank := by
    have : (-B).mulVecLin = -B.mulVecLin := by ext x : 1; simp
    rw [Matrix.rank, Matrix.rank, this, LinearMap.range_neg]
  rwa [← sub_eq_add_neg, hneg] at h

end Matrix

end LoraRank
