import LoraRank.LinAlg.HilbertSchmidt

/-!
# Eckart–Young–Mirsky (Frobenius norm)

For `T : E →ₗ[ℝ] F` and `r : ℕ`,

  `min { ‖T − B‖_F² : rank B ≤ r } = ∑_{i ≥ r} σᵢ(T)²`   (0-indexed),

and the minimum is attained at `T ∘ P_r`, where `P_r` is the orthogonal projection onto the top-`r`
right singular vectors (the truncated SVD, without needing an SVD).

The lower bound is via Weyl: `σ_{i+r}(T) ≤ σᵢ(T − B) + σ_r(B) = σᵢ(T − B)`.
-/

open Module InnerProductSpace LinearMap
open scoped RealInnerProductSpace Matrix

set_option linter.unusedSectionVars false

namespace LoraRank

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Tail energy `∑_{i ≥ r} σᵢ(T)²` (0-indexed). The paper's `T(r) = ∑_{i>r} σᵢ²` (1-indexed). -/
noncomputable def tailSq (T : E →ₗ[ℝ] F) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico r (finrank ℝ E), (sv T i) ^ 2

lemma tailSq_nonneg (T : E →ₗ[ℝ] F) (r : ℕ) : 0 ≤ tailSq T r := by
  unfold tailSq; positivity

lemma sv_eq_zero_of_rank_le (B : E →ₗ[ℝ] F) {r : ℕ} (hB : finrank ℝ (range B) ≤ r) :
    sv B r = 0 :=
  B.singularValues_eq_zero_iff_le_finrank_range.2 hB

/-- **Eckart–Young–Mirsky, lower bound.** If `rank B ≤ r` then `∑_{i≥r} σᵢ(T)² ≤ ‖T − B‖_F²`. -/
theorem tailSq_le_hsSq_sub (T B : E →ₗ[ℝ] F) {r : ℕ} (hB : finrank ℝ (range B) ≤ r) :
    tailSq T r ≤ hsSq (T - B) := by
  have key : ∀ i, sv T (r + i) ≤ sv (T - B) i := fun i => by
    have h := sv_add_le (T - B) B i r
    rw [sub_add_cancel, sv_eq_zero_of_rank_le B hB, add_zero, add_comm] at h
    exact h
  rw [hsSq_eq_sum_sv_sq, tailSq]
  by_cases hr : r ≤ finrank ℝ E
  · rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ k ∈ Finset.range (finrank ℝ E - r), sv T (r + k) ^ 2
        ≤ ∑ k ∈ Finset.range (finrank ℝ E - r), sv (T - B) k ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (sv_nonneg _ _) (key k) 2
      _ ≤ ∑ k ∈ Finset.range (finrank ℝ E), sv (T - B) k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.sub_le _ _))
            fun _ _ _ => sq_nonneg _
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- Orthogonal projection onto the span of the top-`r` right singular vectors of `T`. -/
noncomputable def topProj (T : E →ₗ[ℝ] F) (r : ℕ) : E →ₗ[ℝ] E :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (finrank ℝ E) => k.val < r),
    (innerₛₗ ℝ (rsv T k)).smulRight (rsv T k)

/-- Rank-`r` truncation `T ∘ P_r` (the truncated SVD of `T`). -/
noncomputable def trunc (T : E →ₗ[ℝ] F) (r : ℕ) : E →ₗ[ℝ] F := T ∘ₗ topProj T r

lemma topProj_apply (T : E →ₗ[ℝ] F) (r : ℕ) (x : E) :
    topProj T r x = ∑ k ∈ Finset.univ.filter (fun k : Fin (finrank ℝ E) => k.val < r),
      ⟪rsv T k, x⟫ • rsv T k := by
  simp [topProj]

lemma topProj_rsv (T : E →ₗ[ℝ] F) (r : ℕ) (j : Fin (finrank ℝ E)) :
    topProj T r (rsv T j) = if j.val < r then rsv T j else 0 := by
  rw [topProj_apply]
  simp only [orthonormal_iff_ite.1 (rsv T).orthonormal, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp

lemma rank_trunc_le (T : E →ₗ[ℝ] F) (r : ℕ) : finrank ℝ (range (trunc T r)) ≤ r := by
  have h1 : range (topProj T r) ≤ bspan (rsv T) (fun k => k.val < r) := by
    rintro _ ⟨x, rfl⟩
    rw [topProj_apply]
    exact Submodule.sum_mem _ fun k hk =>
      Submodule.smul_mem _ _ (mem_bspan (rsv T) (Finset.mem_filter.1 hk).2)
  have hcard : Fintype.card {k : Fin (finrank ℝ E) // k.val < r} ≤ r := by
    have := Fintype.card_le_of_injective (fun k : {k : Fin (finrank ℝ E) // k.val < r} =>
      (⟨k.1.val, k.2⟩ : Fin r)) (fun a b h => by
        apply Subtype.ext; apply Fin.ext; simpa using congrArg Fin.val h)
    simpa using this
  calc finrank ℝ (range (trunc T r)) = finrank ℝ ((range (topProj T r)).map T) := by
        rw [trunc, range_comp]
    _ ≤ finrank ℝ (range (topProj T r)) := Submodule.finrank_map_le _ _
    _ ≤ finrank ℝ (bspan (rsv T) (fun k => k.val < r)) := Submodule.finrank_mono h1
    _ ≤ r := by rw [finrank_bspan]; exact hcard

/-- The truncation attains the tail: `‖T − T∘P_r‖_F² = ∑_{i≥r} σᵢ(T)²`. -/
theorem hsSq_sub_trunc (T : E →ₗ[ℝ] F) (r : ℕ) : hsSq (T - trunc T r) = tailSq T r := by
  rw [hsSq_eq_sum_norm_sq (rsv T)]
  have h : ∀ j : Fin (finrank ℝ E), ‖(T - trunc T r) (rsv T j)‖ ^ 2 =
      if (j : ℕ) < r then 0 else sv T j ^ 2 := fun j => by
    rw [LinearMap.sub_apply, trunc, comp_apply, topProj_rsv]
    split_ifs
    · simp
    · simp [norm_apply_rsv]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then (0 : ℝ) else sv T i ^ 2), tailSq]
  have hite : ∀ i, (if i < r then (0 : ℝ) else sv T i ^ 2) = if ¬ (i < r) then sv T i ^ 2 else 0 :=
    fun i => by split_ifs <;> simp_all
  simp_rw [hite]
  rw [← Finset.sum_filter]
  congr 1
  ext i; simp [Finset.mem_Ico]; omega

/-- **Eckart–Young–Mirsky (Frobenius).** The least value of `‖T − B‖_F²` over `rank B ≤ r` is
`∑_{i≥r} σᵢ(T)²`. -/
theorem eckart_young (T : E →ₗ[ℝ] F) (r : ℕ) :
    IsLeast {x | ∃ B : E →ₗ[ℝ] F, finrank ℝ (range B) ≤ r ∧ x = hsSq (T - B)} (tailSq T r) :=
  ⟨⟨trunc T r, rank_trunc_le T r, (hsSq_sub_trunc T r).symm⟩,
    fun _ ⟨B, hB, hx⟩ => hx ▸ tailSq_le_hsSq_sub T B hB⟩

/-! ### Matrix form -/

section Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Tail energy of a matrix: `∑_{i ≥ r} σᵢ(A)²` (0-indexed). -/
noncomputable abbrev mtailSq (A : Matrix m n ℝ) (r : ℕ) : ℝ := tailSq (Matrix.toEuclideanLin A) r

/-- **Eckart–Young–Mirsky (Frobenius), matrix form.**
`min { ‖A − B‖_F² : rank B ≤ r } = ∑_{i ≥ r} σᵢ(A)²`. -/
theorem eckart_young_matrix (A : Matrix m n ℝ) (r : ℕ) :
    IsLeast {x | ∃ B : Matrix m n ℝ, B.rank ≤ r ∧ x = frobSq (A - B)} (mtailSq A r) := by
  constructor
  · refine ⟨Matrix.toEuclideanLin.symm (trunc (Matrix.toEuclideanLin A) r), ?_, ?_⟩
    · rw [rank_eq_finrank_range, LinearEquiv.apply_symm_apply]; exact rank_trunc_le _ r
    · rw [← hsSq_toEuclideanLin, map_sub, LinearEquiv.apply_symm_apply, hsSq_sub_trunc]
  · rintro _ ⟨B, hB, rfl⟩
    rw [← hsSq_toEuclideanLin, map_sub]
    exact tailSq_le_hsSq_sub _ _ (by rw [← rank_eq_finrank_range]; exact hB)

end Matrix

end LoraRank
