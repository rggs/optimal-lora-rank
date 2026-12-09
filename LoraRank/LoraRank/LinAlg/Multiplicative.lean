import LoraRank.LinAlg.HilbertSchmidt

/-!
# Multiplicative singular-value bounds

* `sv_comp_le_right`  : `‖G x‖ ≤ C ‖x‖ ⇒ σᵢ(T G) ≤ σᵢ(T) C`;
* `le_sv_comp_right`  : `G` onto, `c ‖x‖ ≤ ‖G x‖ ⇒ σᵢ(T) c ≤ σᵢ(T G)`;
* `sv_comp_le_left`, `le_sv_comp_left` : the same for `G ∘ T`;
* `sv_comp_square_bounds` (paper form): for square `G`,
  `σᵢ(T) σ_min(G) ≤ σᵢ(T G) ≤ σᵢ(T) ‖G‖`, and its matrix form `msv_mul_bounds`.
-/

open Module InnerProductSpace LinearMap
open scoped RealInnerProductSpace Matrix

set_option linter.unusedSectionVars false

namespace LoraRank

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']

/-- `‖G x‖ ≤ C ‖x‖ ⇒ σᵢ(T ∘ G) ≤ σᵢ(T) · C`. -/
theorem sv_comp_le_right (T : E →ₗ[ℝ] F) (G : E' →ₗ[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ x, ‖G x‖ ≤ C * ‖x‖) (i : ℕ) : sv (T ∘ₗ G) i ≤ sv T i * C := by
  obtain ⟨V, hV, hT⟩ := exists_tail T i
  refine sv_le_of_forall _ (V.comap G) (finrank_comap_add_ge G V hV)
    (mul_nonneg (sv_nonneg T i) hC) fun x hx => ?_
  calc ‖(T ∘ₗ G) x‖ = ‖T (G x)‖ := rfl
    _ ≤ sv T i * ‖G x‖ := hT _ hx
    _ ≤ sv T i * (C * ‖x‖) := mul_le_mul_of_nonneg_left (hG x) (sv_nonneg _ _)
    _ = sv T i * C * ‖x‖ := by ring

/-- `G` onto and `c ‖x‖ ≤ ‖G x‖ ⇒ σᵢ(T) · c ≤ σᵢ(T ∘ G)`. -/
theorem le_sv_comp_right (T : E →ₗ[ℝ] F) (G : E' →ₗ[ℝ] E) (hsurj : Function.Surjective G)
    {c : ℝ} (hG : ∀ x, c * ‖x‖ ≤ ‖G x‖) (i : ℕ) :
    sv T i * c ≤ sv (T ∘ₗ G) i := by
  by_cases hi : i < finrank ℝ E
  · obtain ⟨V, hV, hT⟩ := exists_head T hi
    have hfin : i + 1 ≤ finrank ℝ (V.comap G) := by
      have hmap : (V.comap G).map G = V := Submodule.map_comap_eq_of_surjective hsurj V
      calc i + 1 ≤ finrank ℝ V := hV
        _ = finrank ℝ ((V.comap G).map G) := by rw [hmap]
        _ ≤ finrank ℝ (V.comap G) := Submodule.finrank_map_le _ _
    refine le_sv_of_forall _ _ hfin fun x hx => ?_
    calc sv T i * c * ‖x‖ = sv T i * (c * ‖x‖) := by ring
      _ ≤ sv T i * ‖G x‖ := mul_le_mul_of_nonneg_left (hG x) (sv_nonneg _ _)
      _ ≤ ‖T (G x)‖ := hT _ hx
  · rw [sv_of_le T (not_lt.1 hi), zero_mul]; exact sv_nonneg _ _

/-- `‖G y‖ ≤ C ‖y‖ ⇒ σᵢ(G ∘ T) ≤ C · σᵢ(T)`. -/
theorem sv_comp_le_left (T : E →ₗ[ℝ] F) (G : F →ₗ[ℝ] F') {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ y, ‖G y‖ ≤ C * ‖y‖) (i : ℕ) : sv (G ∘ₗ T) i ≤ C * sv T i := by
  obtain ⟨V, hV, hT⟩ := exists_tail T i
  refine sv_le_of_forall _ V hV (mul_nonneg hC (sv_nonneg T i)) fun x hx => ?_
  calc ‖(G ∘ₗ T) x‖ = ‖G (T x)‖ := rfl
    _ ≤ C * ‖T x‖ := hG _
    _ ≤ C * (sv T i * ‖x‖) := mul_le_mul_of_nonneg_left (hT x hx) hC
    _ = C * sv T i * ‖x‖ := by ring

/-- `c ‖y‖ ≤ ‖G y‖ ⇒ c · σᵢ(T) ≤ σᵢ(G ∘ T)`. -/
theorem le_sv_comp_left (T : E →ₗ[ℝ] F) (G : F →ₗ[ℝ] F') {c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ y, c * ‖y‖ ≤ ‖G y‖) (i : ℕ) : c * sv T i ≤ sv (G ∘ₗ T) i := by
  by_cases hi : i < finrank ℝ E
  · obtain ⟨V, hV, hT⟩ := exists_head T hi
    refine le_sv_of_forall _ V hV fun x hx => ?_
    calc c * sv T i * ‖x‖ = c * (sv T i * ‖x‖) := by ring
      _ ≤ c * ‖T x‖ := mul_le_mul_of_nonneg_left (hT x hx) hc
      _ ≤ ‖G (T x)‖ := hG _
  · rw [sv_of_le T (not_lt.1 hi), mul_zero]; exact sv_nonneg _ _

/-- **Multiplicative bounds** (paper form). For a square `G`,
`σᵢ(T) · σ_min(G) ≤ σᵢ(T ∘ G) ≤ σᵢ(T) · ‖G‖_op`, with `σ_min(G) = σ_{dim E − 1}(G)` and
`‖G‖_op = σ₀(G)`. -/
theorem sv_comp_square_bounds (T : E →ₗ[ℝ] F) (G : E →ₗ[ℝ] E) (i : ℕ) :
    sv T i * sv G (finrank ℝ E - 1) ≤ sv (T ∘ₗ G) i ∧ sv (T ∘ₗ G) i ≤ sv T i * sv G 0 := by
  refine ⟨?_, sv_comp_le_right T G (sv_nonneg G 0) (norm_apply_le_sv_zero G) i⟩
  rcases (sv_nonneg G (finrank ℝ E - 1)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact sv_nonneg _ _
  · have hinj : Function.Injective G := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have h := sv_min_mul_norm_le G x
      rw [LinearMap.mem_ker.1 hx, norm_zero] at h
      have hx0 : ‖x‖ ≤ 0 := by nlinarith [norm_nonneg x]
      exact norm_le_zero_iff.1 hx0
    exact le_sv_comp_right T G (LinearMap.injective_iff_surjective.1 hinj)
      (sv_min_mul_norm_le G) i

section Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Multiplicative bounds, matrix form.** For `A ∈ ℝ^{m×n}` and square `G ∈ ℝ^{n×n}`,
`σᵢ(A) σ_min(G) ≤ σᵢ(A G) ≤ σᵢ(A) ‖G‖_op`. -/
theorem msv_mul_bounds (A : Matrix m n ℝ) (G : Matrix n n ℝ) (i : ℕ) :
    msv A i * msv G (Fintype.card n - 1) ≤ msv (A * G) i ∧ msv (A * G) i ≤ msv A i * msv G 0 := by
  have h := sv_comp_square_bounds (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin G) i
  rw [finrank_euclideanSpace] at h
  simpa [msv, Matrix.toLpLin_mul] using h

end Matrix

end LoraRank
