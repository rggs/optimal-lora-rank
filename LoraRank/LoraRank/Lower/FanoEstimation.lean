import LoraRank.Hypotheses
import LoraRank.Prob.Measurability

/-!
# Fano's inequality, estimation form (Theorem A(ii), Step 5)

From the testing form `Hyp.Fano`: if `θ₁, …, θ_N` are `2s`-separated in Frobenius norm and
`KL(P_j ‖ P_k) ≤ b`, then every measurable estimator `f` has
`(1/N) ∑_j E_j ‖f − θ_j‖_F² ≥ s² (1 − (b + log 2)/log N)`.

The test is "the first `j` with `‖f − θ_j‖_F < s`" (`nearestIdx`); by separation it returns `j`
whenever `‖f − θ_j‖_F < s`, so its error under `P_j` is at most `P_j(‖f − θ_j‖_F ≥ s)`, and Markov's
inequality finishes.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace LoraRank

/-- The first index `k` with `d k < s` (or `0` if there is none). -/
noncomputable def nearestIdx {N : ℕ} (h0 : 0 < N) (d : Fin N → ℝ) (s : ℝ) : Fin N :=
  if h : ∃ k, d k < s then Fin.find (fun k => d k < s) h else ⟨0, h0⟩

lemma nearestIdx_eq_iff {N : ℕ} (h0 : 0 < N) (d : Fin N → ℝ) (s : ℝ) (j : Fin N) :
    nearestIdx h0 d s = j ↔ ((∃ k, d k < s) ∧ d j < s ∧ ∀ k < j, ¬ d k < s) ∨
      ((¬ ∃ k, d k < s) ∧ j = ⟨0, h0⟩) := by
  unfold nearestIdx
  split_ifs with h
  · rw [Fin.find_eq_iff]; tauto
  · constructor
    · intro hj; exact Or.inr ⟨h, hj.symm⟩
    · rintro (⟨h', -⟩ | ⟨-, hj⟩)
      · exact absurd h' h
      · exact hj.symm

lemma nearestIdx_eq_of_lt {N : ℕ} (h0 : 0 < N) {d : Fin N → ℝ} {s : ℝ} {j : Fin N}
    (hj : d j < s) (huniq : ∀ k, d k < s → k = j) : nearestIdx h0 d s = j := by
  unfold nearestIdx
  rw [dite_cond_eq_true (eq_true ⟨j, hj⟩)]
  exact huniq _ (Fin.find_spec (p := fun k => d k < s) ⟨j, hj⟩)

variable {𝒳 : Type} [MeasurableSpace 𝒳] {q p : Type} [Fintype q] [Fintype p] [DecidableEq q]
  [DecidableEq p]

lemma measurable_nearestIdx {N : ℕ} (h0 : 0 < N) {d : Fin N → 𝒳 → ℝ}
    (hd : ∀ k, Measurable (d k)) (s : ℝ) :
    Measurable fun x => nearestIdx h0 (fun k => d k x) s := by
  refine measurable_to_countable' fun j => ?_
  have hlt : ∀ k, MeasurableSet {x | d k x < s} := fun k => measurableSet_lt (hd k) measurable_const
  have e : (fun x => nearestIdx h0 (fun k => d k x) s) ⁻¹' {j} =
      ({x | ∃ k, d k x < s} ∩ ({x | d j x < s} ∩ ⋂ k ∈ {k | k < j}, {x | d k x < s}ᶜ)) ∪
      ({x | ∃ k, d k x < s}ᶜ ∩ {_x | j = ⟨0, h0⟩}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, nearestIdx_eq_iff, Set.mem_union,
      Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
  rw [e]
  have hex : MeasurableSet {x | ∃ k, d k x < s} := by
    rw [Set.setOf_exists]; exact MeasurableSet.iUnion hlt
  exact (hex.inter ((hlt j).inter (MeasurableSet.biInter (Set.to_countable _)
    fun k _ => (hlt k).compl))).union (hex.compl.inter (MeasurableSet.const _))

/-- **Fano's inequality, estimation form.** -/
theorem fano_estimation (hF : Hyp.Fano) {N : ℕ} (hN : 2 ≤ N) (P : Fin N → Measure 𝒳)
    [hP : ∀ j, IsProbabilityMeasure (P j)] {b : ℝ} (hb : 0 ≤ b)
    (hKL : ∀ j k, InformationTheory.klDiv (P j) (P k) ≤ ENNReal.ofReal b)
    (θ : Fin N → Matrix q p ℝ) {s : ℝ} (hs : 0 < s)
    (hsep : ∀ j k, j ≠ k → 2 * s ≤ frob (θ j - θ k))
    (f : 𝒳 → Matrix q p ℝ) (hf : Measurable f) :
    ENNReal.ofReal (s ^ 2 * (1 - (b + Real.log 2) / Real.log N)) ≤
      (N : ℝ≥0∞)⁻¹ * ∑ j, ∫⁻ x, ENNReal.ofReal (frobSq (f x - θ j)) ∂(P j) := by
  have h0 : 0 < N := by omega
  have hdm : ∀ k, Measurable fun x => frob (f x - θ k) := fun k =>
    (continuous_frob.comp (continuous_id.sub continuous_const)).measurable.comp hf
  set ψ := fun x => nearestIdx h0 (fun k => frob (f x - θ k)) s
  have hψ : Measurable ψ := measurable_nearestIdx h0 hdm s
  have hfano := hF.bound N hN P hP b hb hKL ψ hψ
  -- the test errs under `P_j` only when `‖f − θ_j‖_F ≥ s`
  have hsub : ∀ j, {x | ψ x ≠ j} ⊆ {x | ENNReal.ofReal (s ^ 2) ≤
      ENNReal.ofReal (frobSq (f x - θ j))} := fun j x hx => by
    simp only [Set.mem_setOf_eq] at hx ⊢
    by_contra hlt
    rw [not_le, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
    have hd : frob (f x - θ j) < s := by
      rw [frob, Real.sqrt_lt' hs]; exact hlt
    refine hx (nearestIdx_eq_of_lt h0 hd fun k hk => ?_)
    by_contra hkj
    have h1 := hsep k j hkj
    have h2 : frob (θ k - θ j) ≤ frob (f x - θ k) + frob (f x - θ j) := by
      have e1 : frob (θ k - f x) = frob (f x - θ k) := by
        simp only [frob, frobSq_sub_comm (θ k) (f x)]
      have := frob_add_le (θ k - f x) (f x - θ j)
      rw [sub_add_sub_cancel, e1] at this
      exact this
    linarith
  have hmark : ∀ j, ENNReal.ofReal (s ^ 2) * P j {x | ψ x ≠ j} ≤
      ∫⁻ x, ENNReal.ofReal (frobSq (f x - θ j)) ∂(P j) := fun j =>
    (show ENNReal.ofReal (s ^ 2) * P j {x | ψ x ≠ j} ≤ ENNReal.ofReal (s ^ 2) *
      P j {x | ENNReal.ofReal (s ^ 2) ≤ ENNReal.ofReal (frobSq (f x - θ j))} by
        exact mul_le_mul_right (measure_mono (hsub j)) _).trans
      (mul_meas_ge_le_lintegral (ENNReal.measurable_ofReal.comp
        ((show Continuous fun A : Matrix q p ℝ => frobSq (A - θ j) by
          unfold frobSq; fun_prop).measurable.comp hf)) _)
  set c := 1 - (b + Real.log 2) / Real.log N
  rcases le_or_gt c 0 with hc | hc
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hc)]
    exact zero_le
  have hfin : ∀ j, P j {x | ψ x ≠ j} ≠ ∞ := fun j => measure_ne_top _ _
  calc ENNReal.ofReal (s ^ 2 * c)
      ≤ ENNReal.ofReal (s ^ 2 * ((1 / (N : ℝ)) * ∑ j, (P j {x | ψ x ≠ j}).toReal)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hfano (sq_nonneg s))
    _ = (N : ℝ≥0∞)⁻¹ * ∑ j, ENNReal.ofReal (s ^ 2) * P j {x | ψ x ≠ j} := by
        rw [ENNReal.ofReal_mul (sq_nonneg s), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun j _ => ENNReal.toReal_nonneg, ← mul_sum,
          ← mul_assoc, mul_comm (ENNReal.ofReal (s ^ 2)), mul_assoc]
        congr 1
        · rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast h0), ENNReal.ofReal_natCast]
        · congr 1
          exact sum_congr rfl fun j _ => ENNReal.ofReal_toReal (hfin j)
    _ ≤ (N : ℝ≥0∞)⁻¹ * ∑ j, ∫⁻ x, ENNReal.ofReal (frobSq (f x - θ j)) ∂(P j) :=
        by gcongr with j; exact hmark j

end LoraRank
