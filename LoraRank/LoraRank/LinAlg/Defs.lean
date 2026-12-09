import Mathlib

/-!
# Basic definitions for singular values of linear maps

Throughout, `E`, `F` are finite-dimensional real inner product spaces and `T : E →ₗ[ℝ] F`.

* `LoraRank.sv T i` — the `i`-th singular value `σᵢ(T)`, **0-indexed** (Mathlib convention;
  the paper's `σᵢ` is our `sv T (i-1)`).
* `LoraRank.rsv T` — an orthonormal basis of right singular vectors (eigenvectors of `T†T`),
  ordered so that `‖T (rsv T k)‖ = σ_k(T)`.
* `LoraRank.bspan b p` — span of the basis vectors `b k` with `p k`.

The key identity is `norm_sq_apply`: `‖T x‖² = ∑ₖ σₖ² ⟪eₖ, x⟫²`.
-/

open Module InnerProductSpace LinearMap
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace LoraRank

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- `sv T i = σᵢ(T)`, the `i`-th singular value, 0-indexed, zero for `i ≥ dim E`. -/
noncomputable abbrev sv (T : E →ₗ[ℝ] F) (i : ℕ) : ℝ := T.singularValues i

lemma sv_nonneg (T : E →ₗ[ℝ] F) (i : ℕ) : 0 ≤ sv T i := T.singularValues_nonneg i

lemma sv_antitone (T : E →ₗ[ℝ] F) : Antitone (sv T) := T.singularValues_antitone

lemma sv_of_le (T : E →ₗ[ℝ] F) {i : ℕ} (hi : finrank ℝ E ≤ i) : sv T i = 0 :=
  T.singularValues_of_finrank_le hi

/-- Right singular vectors: the eigenvector basis of `T† ∘ T`, sorted by decreasing eigenvalue. -/
noncomputable def rsv (T : E →ₗ[ℝ] F) : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

/-- `T† T eₖ = σₖ² eₖ`. -/
lemma adjoint_apply_rsv (T : E →ₗ[ℝ] F) (k : Fin (finrank ℝ E)) :
    adjoint T (T (rsv T k)) = (sv T k) ^ 2 • rsv T k := by
  have h := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl k
  have h2 := T.sq_singularValues_fin rfl k
  rw [rsv, ← comp_apply (adjoint T) T, h, ← h2]
  simp

/-- **Spectral expansion of `‖T x‖²`**: `‖T x‖² = ∑ₖ σₖ² ⟪eₖ, x⟫²` in the right singular basis. -/
lemma norm_sq_apply (T : E →ₗ[ℝ] F) (x : E) :
    ‖T x‖ ^ 2 = ∑ k : Fin (finrank ℝ E), (sv T k) ^ 2 * ⟪rsv T k, x⟫ ^ 2 := by
  have h1 : ‖T x‖ ^ 2 = ⟪x, adjoint T (T x)⟫ := by
    rw [adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [h1, ← (rsv T).sum_inner_mul_inner x (adjoint T (T x))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : ⟪rsv T k, adjoint T (T x)⟫ = (sv T k) ^ 2 * ⟪rsv T k, x⟫ := by
    rw [adjoint_inner_right, ← adjoint_inner_left, adjoint_apply_rsv, real_inner_smul_left]
  rw [h2, real_inner_comm x]
  ring

/-- `‖x‖² = ∑ₖ ⟪eₖ, x⟫²` for any orthonormal basis (Parseval). -/
lemma norm_sq_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (x : E) :
    ‖x‖ ^ 2 = ∑ k, ⟪b k, x⟫ ^ 2 := by
  rw [← b.sum_sq_norm_inner_right x]
  simp [Real.norm_eq_abs, sq_abs]

/-- `‖T eₖ‖ = σₖ(T)`. -/
lemma norm_apply_rsv (T : E →ₗ[ℝ] F) (k : Fin (finrank ℝ E)) : ‖T (rsv T k)‖ = sv T k := by
  have h : ‖T (rsv T k)‖ ^ 2 = (sv T k) ^ 2 := by
    rw [norm_sq_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [(rsv T).orthonormal.2 hj]
    · simp
  exact (sq_eq_sq₀ (norm_nonneg _) (sv_nonneg T k)).1 h

/-! ### Spans of sub-families of an orthonormal basis -/

/-- `bspan b p = span {b k | p k}`. -/
noncomputable def bspan {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (p : ι → Prop) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun k : {k // p k} => b k)

lemma finrank_bspan {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (p : ι → Prop)
    [DecidablePred p] : finrank ℝ (bspan b p) = Fintype.card {k // p k} :=
  finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)

lemma inner_eq_zero_of_mem_bspan {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {p : ι → Prop}
    {x : E} (hx : x ∈ bspan b p) {k : ι} (hk : ¬ p k) : ⟪b k, x⟫ = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    have : k ≠ j.1 := fun h => hk (h ▸ j.2)
    exact b.orthonormal.2 this
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
  | smul a y _ hy => rw [real_inner_smul_right, hy, mul_zero]

lemma mem_bspan {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {p : ι → Prop} {k : ι} (hk : p k) :
    b k ∈ bspan b p :=
  Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩

lemma bspan_eq_top {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {p : ι → Prop}
    (h : ∀ k, p k) : bspan b p = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rw [← b.sum_repr' y]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (mem_bspan b (h k))

/-! ### Dimension counting -/

/-- Two subspaces whose dimensions add up to more than `dim E` meet nontrivially. -/
lemma exists_mem_inf_ne_zero (V W : Submodule ℝ E)
    (h : finrank ℝ E < finrank ℝ V + finrank ℝ W) : ∃ x ∈ V, x ∈ W ∧ x ≠ 0 := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hle := Submodule.finrank_le (V ⊔ W)
  have hpos : 0 < finrank ℝ (V ⊓ W : Submodule ℝ E) := by omega
  have hne : V ⊓ W ≠ ⊥ := fun h' => by rw [h', finrank_bot] at hpos; exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff (V ⊓ W)).1 hne
  exact ⟨x, hx.1, hx.2, hx0⟩

/-- Codimensions are subadditive under intersection. -/
lemma finrank_inf_add_ge (V W : Submodule ℝ E) {i j : ℕ}
    (hV : finrank ℝ E ≤ finrank ℝ V + i) (hW : finrank ℝ E ≤ finrank ℝ W + j) :
    finrank ℝ E ≤ finrank ℝ (V ⊓ W : Submodule ℝ E) + (i + j) := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hle := Submodule.finrank_le (V ⊔ W)
  omega

/-- Preimages do not increase codimension. -/
lemma finrank_comap_add_ge {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (G : E' →ₗ[ℝ] E) (V : Submodule ℝ E) {i : ℕ}
    (hV : finrank ℝ E ≤ finrank ℝ V + i) :
    finrank ℝ E' ≤ finrank ℝ (V.comap G) + i := by
  have hker : (V.mkQ ∘ₗ G).ker = V.comap G := by
    ext x; simp [Submodule.Quotient.mk_eq_zero]
  have hrn := (V.mkQ ∘ₗ G).finrank_range_add_finrank_ker
  have hq := Submodule.finrank_quotient_add_finrank V
  have hr := Submodule.finrank_le (V.mkQ ∘ₗ G).range
  rw [hker] at hrn
  omega

end LoraRank
