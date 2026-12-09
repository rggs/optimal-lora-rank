import LoraRank.LinAlg.Defs

/-!
# Courant–Fischer (min-max) for singular values

Mathlib has no Courant–Fischer theorem. We prove the four one-sided statements that together say

  `σᵢ(T) = min { max_{x ∈ V, ‖x‖=1} ‖T x‖ : codim V ≤ i }
          = max { min_{x ∈ V, ‖x‖=1} ‖T x‖ : dim V ≥ i + 1 }`

(0-indexed), in the form used downstream:

* `exists_tail`      : some `V` of codim `≤ i` has `‖T x‖ ≤ σᵢ ‖x‖` on `V`;
* `sv_le_of_forall`  : if `V` has codim `≤ i` and `‖T x‖ ≤ c ‖x‖` on `V`, then `σᵢ ≤ c`;
* `exists_head`      : (for `i < dim E`) some `V` of dim `≥ i+1` has `σᵢ ‖x‖ ≤ ‖T x‖` on `V`;
* `le_sv_of_forall`  : if `V` has dim `≥ i+1` and `c ‖x‖ ≤ ‖T x‖` on `V`, then `c ≤ σᵢ`.
-/

open Module InnerProductSpace LinearMap
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace LoraRank

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On the span of `{eₖ : k ≥ i}`, `‖T x‖ ≤ σᵢ ‖x‖`. -/
lemma norm_apply_le_of_mem_tail (T : E →ₗ[ℝ] F) (i : ℕ) {x : E}
    (hx : x ∈ bspan (rsv T) (fun k => i ≤ k.val)) : ‖T x‖ ≤ sv T i * ‖x‖ := by
  have key : ‖T x‖ ^ 2 ≤ (sv T i * ‖x‖) ^ 2 := by
    rw [norm_sq_apply, mul_pow, norm_sq_eq_sum (rsv T) x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : i ≤ k.val
    · have h1 : sv T k ≤ sv T i := sv_antitone T hk
      have h2 : (sv T k) ^ 2 ≤ (sv T i) ^ 2 := pow_le_pow_left₀ (sv_nonneg T k) h1 2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    · rw [inner_eq_zero_of_mem_bspan (rsv T) hx hk]
      simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (sv_nonneg T i) (norm_nonneg _)) two_ne_zero).1 key

/-- On the span of `{eₖ : k ≤ i}`, `σᵢ ‖x‖ ≤ ‖T x‖`. -/
lemma le_norm_apply_of_mem_head (T : E →ₗ[ℝ] F) (i : ℕ) {x : E}
    (hx : x ∈ bspan (rsv T) (fun k => k.val ≤ i)) : sv T i * ‖x‖ ≤ ‖T x‖ := by
  have key : (sv T i * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [norm_sq_apply, mul_pow, norm_sq_eq_sum (rsv T) x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k.val ≤ i
    · have h1 : sv T i ≤ sv T k := sv_antitone T hk
      have h2 : (sv T i) ^ 2 ≤ (sv T k) ^ 2 := pow_le_pow_left₀ (sv_nonneg T i) h1 2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    · rw [inner_eq_zero_of_mem_bspan (rsv T) hx hk]
      simp
  exact (pow_le_pow_iff_left₀ (mul_nonneg (sv_nonneg T i) (norm_nonneg _))
    (norm_nonneg _) two_ne_zero).1 key

lemma card_tail (n i : ℕ) : Fintype.card {k : Fin n // i ≤ k.val} = n - i := by
  rw [Fintype.card_subtype]
  rw [show (Finset.univ.filter fun k : Fin n => i ≤ k.val).card =
      ((Finset.range n).filter fun k => i ≤ k).card from ?_]
  · rw [show (Finset.range n).filter (fun k => i ≤ k) = Finset.Ico i n by
      ext k; simp [Finset.mem_Ico, and_comm]]
    simp
  · rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
    · rintro ⟨hk, hik⟩; exact ⟨⟨k, hk⟩, hik, rfl⟩

lemma card_head (n i : ℕ) (hi : i < n) : Fintype.card {k : Fin n // k.val ≤ i} = i + 1 := by
  rw [Fintype.card_subtype]
  rw [show (Finset.univ.filter fun k : Fin n => k.val ≤ i).card =
      ((Finset.range n).filter fun k => k ≤ i).card from ?_]
  · rw [show (Finset.range n).filter (fun k => k ≤ i) = Finset.range (i + 1) by
      ext k; simp [Finset.mem_range]; omega]
    simp
  · rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
    · rintro ⟨hk, hik⟩; exact ⟨⟨k, hk⟩, hik, rfl⟩

/-- **Min-max, part 1.** A subspace of codimension `≤ i` on which `‖T x‖ ≤ σᵢ(T) ‖x‖`. -/
theorem exists_tail (T : E →ₗ[ℝ] F) (i : ℕ) :
    ∃ V : Submodule ℝ E, finrank ℝ E ≤ finrank ℝ V + i ∧ ∀ x ∈ V, ‖T x‖ ≤ sv T i * ‖x‖ := by
  refine ⟨bspan (rsv T) (fun k => i ≤ k.val), ?_, fun x hx => norm_apply_le_of_mem_tail T i hx⟩
  rw [finrank_bspan, card_tail]
  omega

/-- **Min-max, part 2.** If `‖T x‖ ≤ c ‖x‖` on a subspace of codimension `≤ i`, then `σᵢ(T) ≤ c`. -/
theorem sv_le_of_forall (T : E →ₗ[ℝ] F) {i : ℕ} (V : Submodule ℝ E)
    (hV : finrank ℝ E ≤ finrank ℝ V + i) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ V, ‖T x‖ ≤ c * ‖x‖) : sv T i ≤ c := by
  by_cases hi : i < finrank ℝ E
  · have hH : finrank ℝ (bspan (rsv T) (fun k => k.val ≤ i)) = i + 1 := by
      rw [finrank_bspan, card_head _ _ hi]
    obtain ⟨x, hxV, hxH, hx0⟩ := exists_mem_inf_ne_zero V _ (by rw [hH]; omega)
    have h1 := le_norm_apply_of_mem_head T i hxH
    have h2 := h x hxV
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    exact le_of_mul_le_mul_right (h1.trans h2) hxpos
  · rw [sv_of_le T (not_lt.1 hi)]; exact hc

/-- **Min-max, part 3.** For `i < dim E`, a subspace of dimension `≥ i+1` on which
`σᵢ(T) ‖x‖ ≤ ‖T x‖`. -/
theorem exists_head (T : E →ₗ[ℝ] F) {i : ℕ} (hi : i < finrank ℝ E) :
    ∃ V : Submodule ℝ E, i + 1 ≤ finrank ℝ V ∧ ∀ x ∈ V, sv T i * ‖x‖ ≤ ‖T x‖ := by
  refine ⟨bspan (rsv T) (fun k => k.val ≤ i), ?_, fun x hx => le_norm_apply_of_mem_head T i hx⟩
  rw [finrank_bspan, card_head _ _ hi]

/-- **Min-max, part 4.** If `c ‖x‖ ≤ ‖T x‖` on a subspace of dimension `≥ i+1`, then
`c ≤ σᵢ(T)`. -/
theorem le_sv_of_forall (T : E →ₗ[ℝ] F) {i : ℕ} (V : Submodule ℝ E)
    (hV : i + 1 ≤ finrank ℝ V) {c : ℝ} (h : ∀ x ∈ V, c * ‖x‖ ≤ ‖T x‖) : c ≤ sv T i := by
  have hi : i < finrank ℝ E := lt_of_lt_of_le (Nat.lt_of_succ_le hV) (Submodule.finrank_le V)
  have hT : finrank ℝ (bspan (rsv T) (fun k => i ≤ k.val)) = finrank ℝ E - i := by
    rw [finrank_bspan, card_tail]
  obtain ⟨x, hxV, hxT, hx0⟩ := exists_mem_inf_ne_zero V _ (by rw [hT]; omega)
  have h1 := h x hxV
  have h2 := norm_apply_le_of_mem_tail T i hxT
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  exact le_of_mul_le_mul_right (h1.trans h2) hxpos

/-- Singular values depend only on `x ↦ ‖T x‖`. -/
theorem sv_eq_of_norm_eq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (S : E →ₗ[ℝ] F) (T : E →ₗ[ℝ] G)
    (h : ∀ x, ‖S x‖ = ‖T x‖) (i : ℕ) : sv S i = sv T i := by
  apply le_antisymm
  · obtain ⟨V, hV, hT⟩ := exists_tail T i
    exact sv_le_of_forall S V hV (sv_nonneg T i) fun x hx => (h x).symm ▸ hT x hx
  · obtain ⟨V, hV, hS⟩ := exists_tail S i
    exact sv_le_of_forall T V hV (sv_nonneg S i) fun x hx => h x ▸ hS x hx

/-- `‖T x‖ ≤ σ₀(T) ‖x‖` for all `x`. -/
theorem norm_apply_le_sv_zero (T : E →ₗ[ℝ] F) (x : E) : ‖T x‖ ≤ sv T 0 * ‖x‖ :=
  norm_apply_le_of_mem_tail T 0 (by rw [bspan_eq_top _ fun k => Nat.zero_le _]; trivial)

/-- `σ_min(T) ‖x‖ ≤ ‖T x‖`, where `σ_min = σ_{dim E − 1}`. -/
theorem sv_min_mul_norm_le (T : E →ₗ[ℝ] F) (x : E) :
    sv T (finrank ℝ E - 1) * ‖x‖ ≤ ‖T x‖ :=
  le_norm_apply_of_mem_head T _ (by
    rw [bspan_eq_top _ fun k => by have := k.isLt; omega]; trivial)

end LoraRank
