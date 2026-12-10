import LoraRank.Hypotheses

/-!
# Discharging `GaussianMaxBound`

If each `X_j ~ N(0, v_j)` with `v_j ≤ v`, then `P{maxⱼ X_j ≥ t} ≤ N exp(−t²/(2v))`.

* `hasSubgaussianMGF_of_hasLaw_gaussian`: `X ~ N(0, v')`, `v' ≤ v` ⇒ `X` is sub-Gaussian with
  parameter `v` (its MGF is `exp(v' λ²/2) ≤ exp(v λ²/2)`, `mgf_gaussianReal`);
* the Chernoff bound `HasSubgaussianMGF.measure_ge_le`, then the union bound over `j`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LoraRank

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A centred Gaussian `N(0, v')` with `v' ≤ v` is sub-Gaussian with parameter `v`. -/
lemma hasSubgaussianMGF_of_hasLaw_gaussian {X : Ω → ℝ} {v' v : ℝ≥0} (hv : v' ≤ v)
    (hX : HasLaw X (gaussianReal 0 v') μ) : HasSubgaussianMGF X v μ where
  integrable_exp_mul s := by
    have hint := integrable_exp_mul_gaussianReal (μ := 0) (v := v') s
    rw [← hX.map_eq] at hint
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).1 hint
  mgf_le s := by
    rw [mgf_gaussianReal hX s, zero_mul, zero_add]
    gcongr

/-- **`GaussianMaxBound` holds.** -/
theorem gaussianMaxBound_holds : Hyp.GaussianMaxBound := ⟨by
  intro Ω _ μ _ ι _ X v hX t ht
  have hj : ∀ j, μ {ω | t ≤ X j ω} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * v))) := by
    intro j
    obtain ⟨vj, hvj, hlaw⟩ := hX j
    have h := (hasSubgaussianMGF_of_hasLaw_gaussian hvj hlaw).measure_ge_le ht
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal h
  have hU : {ω | ∃ j, t ≤ X j ω} = ⋃ j, {ω | t ≤ X j ω} := by ext; simp
  rw [hU]
  calc μ (⋃ j, {ω | t ≤ X j ω}) ≤ ∑ j, μ {ω | t ≤ X j ω} := measure_iUnion_fintype_le μ _
    _ ≤ ∑ _j : ι, ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * v))) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]⟩

end LoraRank
