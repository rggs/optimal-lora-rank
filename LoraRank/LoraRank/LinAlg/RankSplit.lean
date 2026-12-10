import LoraRank.LinAlg.EckartYoung

/-!
# Splitting a matrix of rank `≤ 2q` into two pieces of rank `≤ q`

Lemma B.2, Step 3: "Splitting each block's SVD into its top and bottom halves writes it as
`A + B` with `A, B ∈ ‖V − V′‖_F · 𝒯(2r)`." With `P = [D]_q` (top `q` singular directions) and
`D − P` (the rest):

* `rank P ≤ q`, `rank (D − P) ≤ rank D − q`, so `≤ q` when `rank D ≤ 2q`;
* `‖P‖_F ≤ ‖D‖_F` and `‖D − P‖_F ≤ ‖D‖_F` (termwise in the right singular basis).
-/

open Module InnerProductSpace LinearMap
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace LoraRank

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma trunc_rsv (T : E →ₗ[ℝ] F) (q : ℕ) (j : Fin (finrank ℝ E)) :
    trunc T q (rsv T j) = if j.val < q then T (rsv T j) else 0 := by
  rw [trunc, comp_apply, topProj_rsv]; split_ifs <;> simp

lemma hsSq_trunc_le (T : E →ₗ[ℝ] F) (q : ℕ) : hsSq (trunc T q) ≤ hsSq T := by
  rw [hsSq_eq_sum_norm_sq (rsv T), hsSq_eq_sum_norm_sq (rsv T)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [trunc_rsv]; split_ifs <;> simp

lemma hsSq_sub_trunc_le (T : E →ₗ[ℝ] F) (q : ℕ) : hsSq (T - trunc T q) ≤ hsSq T := by
  rw [hsSq_eq_sum_norm_sq (rsv T), hsSq_eq_sum_norm_sq (rsv T)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [LinearMap.sub_apply, trunc_rsv]; split_ifs <;> simp

/-- The tail `T − [T]_q` has rank at most `q` when `rank T ≤ 2q`. -/
theorem rank_sub_trunc_le (T : E →ₗ[ℝ] F) (q : ℕ) (hT : finrank ℝ (range T) ≤ 2 * q) :
    finrank ℝ (range (T - trunc T q)) ≤ q := by
  classical
  set K := Finset.univ.filter fun k : Fin (finrank ℝ E) => q ≤ k.val ∧ k.val < 2 * q with hK
  have hzero : ∀ k : Fin (finrank ℝ E), 2 * q ≤ k.val → T (rsv T k) = 0 := fun k hk => by
    rw [← norm_eq_zero, norm_apply_rsv]
    exact T.singularValues_eq_zero_iff_le_finrank_range.2 (hT.trans hk)
  have hsub : range (T - trunc T q) ≤ Submodule.span ℝ ((fun k => T (rsv T k)) '' K) := by
    rintro _ ⟨x, rfl⟩
    rw [← (rsv T).sum_repr' x, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul, LinearMap.sub_apply, trunc_rsv]
    refine Submodule.smul_mem _ _ ?_
    split_ifs with h1
    · rw [sub_self]; exact Submodule.zero_mem _
    · rw [sub_zero]
      by_cases h2 : k.val < 2 * q
      · exact Submodule.subset_span ⟨k, by simp [K]; omega, rfl⟩
      · rw [hzero k (by omega)]; exact Submodule.zero_mem _
  have hcard : K.card ≤ q := by
    have := Finset.card_le_card_of_injOn (fun k : Fin (finrank ℝ E) => k.val - q)
      (s := K) (t := Finset.range q) (fun k hk => by
        have hk' : q ≤ k.val ∧ k.val < 2 * q := by
          simpa [hK] using hk
        simp only [Finset.coe_range, Set.mem_Iio]; omega)
      (fun a ha b hb hab => by
        have ha' : q ≤ a.val ∧ a.val < 2 * q := by simpa [hK] using ha
        have hb' : q ≤ b.val ∧ b.val < 2 * q := by simpa [hK] using hb
        have hab' : a.val - q = b.val - q := hab
        exact Fin.ext (by omega))
    simpa using this
  calc finrank ℝ (range (T - trunc T q))
      ≤ finrank ℝ (Submodule.span ℝ ((fun k => T (rsv T k)) '' K)) := Submodule.finrank_mono hsub
    _ ≤ (K.image fun k => T (rsv T k)).card := by
        rw [← Finset.coe_image]; exact finrank_span_finset_le_card _
    _ ≤ K.card := Finset.card_image_le
    _ ≤ q := hcard

section Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Rank split.** A matrix of rank `≤ 2q` is `P + Q` with `rank P, rank Q ≤ q` and
`‖P‖_F, ‖Q‖_F ≤ ‖D‖_F`. -/
theorem exists_rank_split (D : Matrix m n ℝ) {q : ℕ} (hD : D.rank ≤ 2 * q) :
    ∃ P Q : Matrix m n ℝ, D = P + Q ∧ P.rank ≤ q ∧ Q.rank ≤ q ∧
      frobSq P ≤ frobSq D ∧ frobSq Q ≤ frobSq D := by
  set T := Matrix.toEuclideanLin D
  set P := Matrix.toEuclideanLin.symm (trunc T q)
  refine ⟨P, D - P, by abel, ?_, ?_, ?_, ?_⟩
  · rw [rank_eq_finrank_range, LinearEquiv.apply_symm_apply]; exact rank_trunc_le _ q
  · rw [rank_eq_finrank_range, map_sub, LinearEquiv.apply_symm_apply]
    exact rank_sub_trunc_le T q (by rw [← rank_eq_finrank_range]; exact hD)
  · rw [← hsSq_toEuclideanLin, ← hsSq_toEuclideanLin, LinearEquiv.apply_symm_apply]
    exact hsSq_trunc_le T q
  · rw [← hsSq_toEuclideanLin, ← hsSq_toEuclideanLin, map_sub, LinearEquiv.apply_symm_apply]
    exact hsSq_sub_trunc_le T q

end Matrix

end LoraRank
