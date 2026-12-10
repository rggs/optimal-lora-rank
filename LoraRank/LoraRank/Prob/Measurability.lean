import LoraRank.Prob.Lemma2
import LoraRank.PartB.LemmaB1

/-!
# Measurability of the "every minimizer" events

The good events of Lemma 2, Lemma B.2 and their corollaries quantify over all minimizers:
`{p | ∀ m ∈ C, (∀ m' ∈ C, L p m ≤ L p m') → f m ≤ c}`. Its complement is the projection of
`⋃ₖ {(p, m) | m ∈ C, m minimizes L p over C, f m ≥ c + 1/(k+1)}`, a countable union of closed
sets in a σ-compact space; projections of σ-compact sets are σ-compact, hence Borel
(`measurableSet_forall_min`). So the joint events are measurable and Fubini applies.

* `continuous_msv`: `A ↦ σᵢ(A)` is continuous (Weyl: `|σᵢ(A) − σᵢ(B)| ≤ ‖A − B‖_F`).
* `isClosed_rank_le`, `isClosed_blockRank_le`: rank sublevel sets are closed.
* `continuous_empLoss`, `continuous_wSq`: the loss and the risk are continuous.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace LoraRank

/-- Every σ-compact set in a Hausdorff Borel space is measurable. -/
lemma IsSigmaCompact.measurableSet' {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {s : Set X} (hs : IsSigmaCompact s) : MeasurableSet s := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

/-- **The "every minimizer" event is measurable.** For a closed constraint set `C`, a loss `L`
jointly continuous in `(p, m)`, and a continuous risk `f`, the set of parameters `p` at which
every minimizer of `L p` over `C` has `f ≤ c` is measurable. -/
theorem measurableSet_forall_min {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [SigmaCompactSpace P] [SigmaCompactSpace M] [T2Space P] [MeasurableSpace P] [BorelSpace P]
    {C : Set M} (hC : IsClosed C) {L : P → M → ℝ} (hL : Continuous fun q : P × M => L q.1 q.2)
    {f : M → ℝ} (hf : Continuous f) (c : ℝ) :
    MeasurableSet {p | ∀ m ∈ C, (∀ m' ∈ C, L p m ≤ L p m') → f m ≤ c} := by
  set T : ℕ → Set (P × M) := fun k =>
    {q : P × M | q.2 ∈ C ∧ (∀ m' ∈ C, L q.1 q.2 ≤ L q.1 m') ∧ c + 1 / ((k : ℝ) + 1) ≤ f q.2}
  have h2 : IsClosed {q : P × M | ∀ m' ∈ C, L q.1 q.2 ≤ L q.1 m'} := by
    have : {q : P × M | ∀ m' ∈ C, L q.1 q.2 ≤ L q.1 m'} =
        ⋂ m' ∈ C, {q : P × M | L q.1 q.2 ≤ L q.1 m'} := by ext; simp
    rw [this]
    exact isClosed_biInter fun m' _ => isClosed_le hL
      (hL.comp ((continuous_fst (X := P) (Y := M)).prodMk (continuous_const (y := m'))))
  have hT : ∀ k, IsClosed (T k) := fun k =>
    (hC.preimage (continuous_snd (X := P) (Y := M))).inter (h2.inter
      (isClosed_le continuous_const (hf.comp (continuous_snd (X := P) (Y := M)))))
  have hcompl : {p | ∀ m ∈ C, (∀ m' ∈ C, L p m ≤ L p m') → f m ≤ c}ᶜ =
      ⋃ k, Prod.fst '' T k := by
    ext p
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le, exists_prop, mem_iUnion,
      mem_image, Prod.exists, exists_and_right, exists_eq_right, T]
    constructor
    · rintro ⟨m, hm, hmin, hfc⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hfc)
      exact ⟨k, m, hm, hmin, by linarith⟩
    · rintro ⟨k, m, hm, hmin, hfc⟩
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨m, hm, hmin, by linarith⟩
  rw [← compl_compl {p | _}, hcompl]
  exact (MeasurableSet.iUnion fun k => IsSigmaCompact.measurableSet'
    ((isSigmaCompact_univ.of_isClosed_subset (hT k) (subset_univ _)).image continuous_fst)).compl

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `σ₀(A) ≤ ‖A‖_F`. -/
lemma msv_zero_le_frob (A : Matrix m n ℝ) : msv A 0 ≤ frob A := by
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
  · rw [msv, sv_of_le _ (by simp [h])]; exact frob_nonneg A
  · rw [frob, Real.le_sqrt (sv_nonneg _ _) (frobSq_nonneg A), frobSq_eq_sum_msv_sq]
    exact Finset.single_le_sum (f := fun i => msv A i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_range.2 h)

lemma continuous_frob : Continuous (frob : Matrix m n ℝ → ℝ) := by
  unfold frob frobSq
  fun_prop

/-- **Singular values are continuous** (Weyl). -/
lemma continuous_msv (i : ℕ) : Continuous fun A : Matrix m n ℝ => msv A i := by
  rw [continuous_iff_continuousAt]
  intro A
  have h0 : Tendsto (fun B : Matrix m n ℝ => frob (B - A)) (𝓝 A) (𝓝 0) := by
    have hc : Continuous fun B : Matrix m n ℝ => frob (B - A) :=
      continuous_frob.comp (continuous_id.sub continuous_const)
    simpa [frob, frobSq] using hc.tendsto A
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun B => ?_) h0)
  rw [Real.dist_eq]
  have h := abs_sv_add_sub_le (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin (B - A)) i
  rw [← map_add, add_sub_cancel] at h
  exact h.trans (msv_zero_le_frob _)

/-- `{A | rank A ≤ r}` is closed. -/
lemma isClosed_rank_le (r : ℕ) : IsClosed {A : Matrix m n ℝ | A.rank ≤ r} := by
  have : {A : Matrix m n ℝ | A.rank ≤ r} = (fun A => msv A r) ⁻¹' {0} := by
    ext A
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, rank_eq_finrank_range]
    exact Iff.symm (LinearMap.singularValues_eq_zero_iff_le_finrank_range _)
  rw [this]
  exact isClosed_singleton.preimage (continuous_msv r)

variable {ι : Type} [Fintype ι] {κ : Type} [Fintype κ] [DecidableEq κ] {d : ι → Type} [∀ ℓ, Fintype (d ℓ)]
  [∀ ℓ, DecidableEq (d ℓ)]

/-- `{Δ | rank Δ_ℓ ≤ r_ℓ ∀ℓ}` is closed. -/
lemma isClosed_blockRank_le (r : ι → ℕ) :
    IsClosed {Δ : Matrix κ (Σ ℓ, d ℓ) ℝ | ∀ ℓ, (blk Δ ℓ).rank ≤ r ℓ} := by
  simp only [ofPred_forall]
  refine isClosed_iInter fun ℓ => (isClosed_rank_le (r ℓ)).preimage ?_
  unfold blk
  fun_prop

end LoraRank
