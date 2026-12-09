import LoraRank.LinAlg.MinMax
import LoraRank.LinAlg.HilbertSchmidt

/-!
# Singular values of the adjoint and the transpose

* `sv_adjoint`   : `σᵢ(T*) = σᵢ(T)`;
* `msv_transpose`: `σᵢ(Aᵀ) = σᵢ(A)`;
* `msv_bounds_of_mul_transpose`: if `a xᵀx ≤ xᵀ(G Gᵀ)x ≤ b xᵀx` for all `x`, then every singular
  value of the square matrix `G` lies in `[√a, √b]`.

Proof of `σᵢ(T) ≤ σᵢ(T*)` (min-max): on the `(i+1)`-dimensional subspace `V` where
`‖T x‖ ≥ σᵢ ‖x‖`, `T` is injective, and for `y = T x`,
`‖y‖² = ⟪T* y, x⟫ ≤ ‖T* y‖ ‖x‖`, so `‖T* y‖ ≥ ‖y‖²/‖x‖ ≥ σᵢ ‖y‖` on the `(i+1)`-dimensional
`T(V)`.
-/

open Module InnerProductSpace LinearMap
open scoped RealInnerProductSpace Matrix

set_option linter.unusedSectionVars false

namespace LoraRank

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- `σᵢ(T) ≤ σᵢ(T*)`. -/
lemma sv_le_sv_adjoint (T : E →ₗ[ℝ] F) (i : ℕ) : sv T i ≤ sv (LinearMap.adjoint T) i := by
  rcases (sv_nonneg T i).eq_or_lt with h0 | hpos
  · rw [← h0]; exact sv_nonneg _ _
  have hi : i < finrank ℝ E := by
    by_contra h
    rw [sv_of_le T (not_lt.1 h)] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨V, hV, hT⟩ := exists_head T hi
  set f := T ∘ₗ V.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have h1 := hT x x.2
    rw [LinearMap.mem_ker] at hx
    change T x = 0 at hx
    rw [hx, norm_zero] at h1
    have : ‖(x : E)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (x : E)]) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.1 this)
  refine le_sv_of_forall _ (range f) ?_ fun y hy => ?_
  · rw [LinearMap.finrank_range_of_inj hinj]; exact hV
  · obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hy
    change sv T i * ‖T x‖ ≤ ‖LinearMap.adjoint T (T x)‖
    have hx := hT x x.2
    have hin : ‖T x‖ ^ 2 ≤ ‖LinearMap.adjoint T (T x)‖ * ‖(x : E)‖ := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left]
      exact real_inner_le_norm _ _
    rcases (norm_nonneg (x : E)).eq_or_lt with hx0 | hxpos
    · have : (x : E) = 0 := norm_eq_zero.1 hx0.symm
      rw [this, map_zero, norm_zero, mul_zero]
      exact norm_nonneg _
    · have h2 := mul_le_mul_of_nonneg_left hx (norm_nonneg (T x))
      have : sv T i * ‖T x‖ * ‖(x : E)‖ ≤ ‖LinearMap.adjoint T (T x)‖ * ‖(x : E)‖ := by
        nlinarith
      exact le_of_mul_le_mul_right this hxpos

/-- `σᵢ(T*) = σᵢ(T)`. -/
theorem sv_adjoint (T : E →ₗ[ℝ] F) (i : ℕ) : sv (LinearMap.adjoint T) i = sv T i := by
  have h := sv_le_sv_adjoint (LinearMap.adjoint T) i
  rw [LinearMap.adjoint_adjoint] at h
  exact le_antisymm h (sv_le_sv_adjoint T i)

section Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `σᵢ(Aᵀ) = σᵢ(A)`. -/
theorem msv_transpose (A : Matrix m n ℝ) (i : ℕ) : msv Aᵀ i = msv A i := by
  rw [msv, msv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, sv_adjoint]

/-- `‖Gᵀ x‖² = xᵀ (G Gᵀ) x`. -/
lemma norm_sq_toEuclideanLin_transpose (G : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin Gᵀ x‖ ^ 2 = x.ofLp ⬝ᵥ ((G * Gᵀ) *ᵥ x.ofLp) := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [Matrix.toLpLin_apply, dotProduct, sq]

lemma norm_sq_eq_dotProduct (x : EuclideanSpace ℝ n) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, sq]

/-- If `a xᵀx ≤ xᵀ(G Gᵀ)x ≤ b xᵀx` for all `x`, with `0 ≤ a, b`, then
`√a ≤ σᵢ(G) ≤ √b` for every `i < n` (the upper bound holds for every `i`). -/
theorem msv_bounds_of_mul_transpose (G : Matrix n n ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x : n → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((G * Gᵀ) *ᵥ x) ∧ x ⬝ᵥ ((G * Gᵀ) *ᵥ x) ≤ b * (x ⬝ᵥ x)) :
    (∀ i, msv G i ≤ √b) ∧ (∀ i < Fintype.card n, √a ≤ msv G i) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [← msv_transpose]
    refine sv_le_of_forall _ ⊤ (by simp) (Real.sqrt_nonneg b) fun x _ => ?_
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
      Real.sq_sqrt hb, norm_sq_toEuclideanLin_transpose, norm_sq_eq_dotProduct]
    exact (h x.ofLp).2
  · rw [← msv_transpose]
    refine le_sv_of_forall _ ⊤ (by simp; omega) fun x _ => ?_
    rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, mul_pow,
      Real.sq_sqrt ha, norm_sq_toEuclideanLin_transpose, norm_sq_eq_dotProduct]
    exact (h x.ofLp).1

end Matrix

end LoraRank
