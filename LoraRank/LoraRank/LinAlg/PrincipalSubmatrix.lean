import LoraRank.LinAlg.Defs

/-!
# Principal submatrices inherit quadratic-form bounds

If `a ‖x‖² ≤ xᵀ S x ≤ b ‖x‖²` for all `x`, the same holds for every principal submatrix
`S_{e,e}` (`e` injective); in particular every eigenvalue of a symmetric principal submatrix lies
in `[a, b]`. This is the "interlacing" step of Proposition B4 (diagonal blocks `S_ℓℓ` of
`S = Σ^{-1/2} Σ̂ Σ^{-1/2}` have eigenvalues in `[1/2, 3/2]`).
-/

open scoped Matrix

namespace LoraRank

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Zero-extension along an injection `e`: `∑ᵢ (ext y)ᵢ hᵢ = ∑ₖ yₖ h_{e k}`. -/
lemma dotProduct_extend {e : κ → ι} (he : Function.Injective e) (y : κ → ℝ) (h : ι → ℝ) :
    Function.extend e y 0 ⬝ᵥ h = ∑ k, y k * h (e k) := by
  classical
  rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [he.extend_apply]
  · intro i _ hi
    have : ¬ ∃ k, e k = i := by
      rintro ⟨k, rfl⟩; exact hi (Finset.mem_map_of_mem _ (Finset.mem_univ k))
    simp [Function.extend_apply' _ _ _ this]

/-- **Principal-submatrix bound** (quadratic-form version). -/
theorem submatrix_quadForm_bounds (S : Matrix ι ι ℝ) {e : κ → ι} (he : Function.Injective e)
    {a b : ℝ} (h : ∀ x : ι → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) ∧ x ⬝ᵥ (S *ᵥ x) ≤ b * (x ⬝ᵥ x))
    (y : κ → ℝ) :
    a * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S.submatrix e e *ᵥ y) ∧ y ⬝ᵥ (S.submatrix e e *ᵥ y) ≤ b * (y ⬝ᵥ y) := by
  set x := Function.extend e y 0
  have hxx : x ⬝ᵥ x = y ⬝ᵥ y := by
    rw [dotProduct_extend he]; simp [dotProduct, he.extend_apply, x]
  have hSx : ∀ k, (S *ᵥ x) (e k) = (S.submatrix e e *ᵥ y) k := fun k => by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [show (∑ j, S (e k) j * x j) = x ⬝ᵥ (fun j => S (e k) j) by
      simp [dotProduct, mul_comm], dotProduct_extend he]
    simp [mul_comm]
  have hq : x ⬝ᵥ (S *ᵥ x) = y ⬝ᵥ (S.submatrix e e *ᵥ y) := by
    rw [dotProduct_extend he]; simp [dotProduct, hSx]
  rw [← hxx, ← hq]
  exact h x

/-- **Principal-submatrix eigenvalue bound.** If `a ‖x‖² ≤ xᵀSx ≤ b ‖x‖²` for all `x`, every
eigenvalue of a symmetric principal submatrix of `S` lies in `[a, b]`. -/
theorem submatrix_eigenvalues_mem (S : Matrix ι ι ℝ) {e : κ → ι} (he : Function.Injective e)
    {a b : ℝ} (h : ∀ x : ι → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) ∧ x ⬝ᵥ (S *ᵥ x) ≤ b * (x ⬝ᵥ x))
    (hS : (S.submatrix e e).IsHermitian) (k : κ) :
    a ≤ hS.eigenvalues k ∧ hS.eigenvalues k ≤ b := by
  set v : κ → ℝ := WithLp.ofLp (hS.eigenvectorBasis k)
  have hv : S.submatrix e e *ᵥ v = hS.eigenvalues k • v := hS.mulVec_eigenvectorBasis k
  have hvv : v ⬝ᵥ v = 1 := by
    have h1 := (hS.eigenvectorBasis).orthonormal.1 k
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq, v] using h1
  have hq : v ⬝ᵥ (S.submatrix e e *ᵥ v) = hS.eigenvalues k := by
    rw [hv, dotProduct_smul, hvv, smul_eq_mul, mul_one]
  have := submatrix_quadForm_bounds S he h v
  rw [hq, hvv, mul_one, mul_one] at this
  exact this

end LoraRank
