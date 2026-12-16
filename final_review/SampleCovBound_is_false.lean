/-
Refutation probe for `LoraRank.Hyp.SampleCovBound` as stated at tag v1.0-verified (84cd07a),
where the column index `n` could be empty.

It intentionally FAILS to typecheck from d455685 (tag v1.1-verified) on: `SampleCovBound` now
requires `[Nonempty n]`, so the instantiation with `n = Fin 0` below has no instance. See
LoraRank/notes/discrepancies.md (H1).

Not part of the lake build (it lives outside LoraRank/). To check it against the old statement,
in a checkout of v1.0-verified:
  cd LoraRank && lake build LoraRank.Hypotheses && lake env lean <path to this file>
-/
import LoraRank.Hypotheses

open MeasureTheory ProbabilityTheory LoraRank.Hyp

/-- Probe: `SampleCovBound` is inconsistent. Instantiate with `m = Fin 1` rows, `n = Fin 0`
columns (an empty column index), a small `K`, and `t = 1`. -/
theorem sampleCovBound_false (h : SampleCovBound) : False := by
  obtain ⟨C, hC, hb⟩ := h.bound
  let μ : Measure Unit := Measure.dirac ()
  let A : Unit → Matrix (Fin 1) (Fin 0) ℝ := fun _ => 0
  set K : ℝ := 1 / (2 * Real.sqrt C) with hK
  have hKpos : 0 < K := by positivity
  have hsv : ∀ ω, sv0 (A ω) 0 = 0 := by
    intro ω
    simp [sv0, A, LinearMap.singularValues_zero]
  have key := hb μ A K hKpos (fun _ => measurable_const) iIndepFun.of_subsingleton
    (by intro i x; simp [A]) (by intro i x; simp [A])
    (by intro i x hx; simp [dotProduct] at hx) 1 zero_le_one
  -- the event is empty: √1 - C K² (√0 + 1) = 1 - 1/4 > 0 = s₀
  have hCK : C * K ^ 2 = 1 / 4 := by
    rw [hK, div_pow, mul_pow, Real.sq_sqrt hC.le]; field_simp; ring
  have hempty : {ω : Unit | √(Fintype.card (Fin 1) : ℝ) - C * K ^ 2 * (√(Fintype.card (Fin 0) : ℝ) + 1) ≤
      sv0 (A ω) (Fintype.card (Fin 0) - 1) ∧
      sv0 (A ω) 0 ≤ √(Fintype.card (Fin 1) : ℝ) + C * K ^ 2 * (√(Fintype.card (Fin 0) : ℝ) + 1)} = ∅ := by
    ext ω
    simp only [Fintype.card_fin, Nat.zero_sub, hsv, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, hCK]
    intro h1; norm_num at h1
  rw [hempty, measure_empty] at key
  -- so 1 - 2e⁻¹ ≤ 0, i.e. 1 ≤ 2/e, false
  have h2 : 2 * Real.exp (-(1:ℝ) ^ 2) < 1 := by
    have := Real.exp_one_gt_d9
    rw [show -(1:ℝ) ^ 2 = -1 by norm_num, Real.exp_neg]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
  have : ENNReal.ofReal (2 * Real.exp (-(1:ℝ) ^ 2)) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 h2
  have := tsub_pos_of_lt this
  exact absurd key (not_le.2 this)
