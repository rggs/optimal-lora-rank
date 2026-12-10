import LoraRank.Prob.LemmaB2

/-!
# Proposition B4, Step 4 (uniform oracle inequality by a weighted union bound)

`r̂` depends on the data, so Lemma B.2 is needed for all `r` at once. Apply it to each `r` (with
`0 ≤ r_ℓ ≤ m_ℓ`) at confidence `δ e^{−|r|_w}`. The failure probabilities sum to at most

  `δ ∏_ℓ 1/(1 − e^{−w_ℓ}) ≤ δ exp(2 ∑_ℓ e^{−w_ℓ}) ≤ e^{2/e} δ < 2.1 δ`,

using `1/(1 − x) ≤ e^{2x}` for `0 ≤ x ≤ 1/2` and `w_ℓ ≥ log L + 1` (from `log(L/δ) ≤ w_ℓ` and
`δ ≤ 1/e`). So, simultaneously for all such `r`,

  `R(Δ̂_r) ≤ 12 ∑_ℓ T_ℓ(r_ℓ) + c₂ σ² (2|r|_w + log(1/δ))/n`.

* `inv_one_sub_le_exp_two_mul`, `exp_two_div_e_lt`: the scalar inequalities.
* `sum_exp_neg_wcount_le`: `∑_r e^{−|r|_w} < 2.1`.
* `B4_step4`: the uniform oracle inequality.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Matrix ENNReal NNReal MatrixOrder

namespace LoraRank

/-- `1/(1 − x) ≤ e^{2x}` for `0 ≤ x ≤ 1/2`. -/
lemma inv_one_sub_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    1 / (1 - x) ≤ Real.exp (2 * x) := by
  have h1 : (1 + x) ^ 2 ≤ Real.exp (2 * x) := by
    rw [show 2 * x = x + x by ring, Real.exp_add, sq]
    have := Real.add_one_le_exp x
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos x).le
  rw [div_le_iff₀ (by linarith)]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - x by linarith)
  have h4 : 0 ≤ 1 - x - x ^ 2 := by nlinarith
  have h3 : 1 ≤ (1 - x) * (1 + x) ^ 2 := by nlinarith [mul_nonneg hx0 h4]
  nlinarith

/-- `e^{2/e} < 2.1`. -/
lemma exp_two_div_e_lt : Real.exp (2 / Real.exp 1) < 2.1 := by
  have he := Real.exp_one_gt_d9
  have hl2 := Real.log_two_gt_d9
  have hl : (1 : ℝ) / 21 ≤ Real.log (21 / 20) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 21 / 20 by norm_num)
    norm_num at this ⊢; linarith
  have hlog : Real.log 2.1 = Real.log 2 + Real.log (21 / 20) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h1 : 2 / Real.exp 1 < Real.log 2.1 := by
    rw [hlog, div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith
  calc Real.exp (2 / Real.exp 1) < Real.exp (Real.log 2.1) := Real.exp_lt_exp.2 h1
    _ = 2.1 := Real.exp_log (by norm_num)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The weighted sum.** If `w_ℓ ≥ log L + 1` for all `ℓ` (`L = |ι|`), then
`∑_{r ≤ m} e^{−∑_ℓ r_ℓ w_ℓ} < 2.1`. -/
theorem sum_exp_neg_wcount_le (w : ι → ℝ) (hw : ∀ ℓ, Real.log (Fintype.card ι) + 1 ≤ w ℓ)
    (m : ι → ℕ) :
    ∑ r ∈ Fintype.piFinset (fun ℓ => range (m ℓ + 1)),
      Real.exp (-∑ ℓ, (r ℓ : ℝ) * w ℓ) < 2.1 := by
  set L := Fintype.card ι
  have hw1 : ∀ ℓ, 1 ≤ w ℓ := fun ℓ => by
    have : 0 ≤ Real.log L := Real.log_natCast_nonneg L
    linarith [hw ℓ]
  set x : ι → ℝ := fun ℓ => Real.exp (-w ℓ)
  have hx0 : ∀ ℓ, 0 ≤ x ℓ := fun ℓ => (Real.exp_pos _).le
  have hxhalf : ∀ ℓ, x ℓ ≤ 1 / 2 := fun ℓ => by
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc x ℓ ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith [hw1 ℓ])
      _ = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  -- factor the sum over `r` into a product of geometric sums
  have hfac : ∑ r ∈ Fintype.piFinset (fun ℓ => range (m ℓ + 1)),
      Real.exp (-∑ ℓ, (r ℓ : ℝ) * w ℓ) =
      ∏ ℓ, ∑ j ∈ range (m ℓ + 1), x ℓ ^ j := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hgeom : ∀ ℓ, ∑ j ∈ range (m ℓ + 1), x ℓ ^ j ≤ 1 / (1 - x ℓ) := fun ℓ => by
    have hlt : x ℓ < 1 := by linarith [hxhalf ℓ]
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    linarith [pow_nonneg (hx0 ℓ) (m ℓ + 1)]
  have hsumx : ∑ ℓ, x ℓ ≤ 1 / Real.exp 1 := by
    rcases Nat.eq_zero_or_pos L with hL | hL
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hL
      simp [Finset.univ_eq_empty]; positivity
    · have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
      calc ∑ ℓ, x ℓ ≤ ∑ _ℓ : ι, 1 / (L * Real.exp 1) := Finset.sum_le_sum fun ℓ _ => by
            calc x ℓ ≤ Real.exp (-(Real.log L + 1)) := Real.exp_le_exp.2 (by linarith [hw ℓ])
              _ = 1 / (L * Real.exp 1) := by
                rw [Real.exp_neg, Real.exp_add, Real.exp_log hLpos, one_div]
        _ = 1 / Real.exp 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change (L : ℝ) * (1 / (L * Real.exp 1)) = _
            field_simp
  calc ∑ r ∈ Fintype.piFinset (fun ℓ => range (m ℓ + 1)), Real.exp (-∑ ℓ, (r ℓ : ℝ) * w ℓ)
      = ∏ ℓ, ∑ j ∈ range (m ℓ + 1), x ℓ ^ j := hfac
    _ ≤ ∏ ℓ, Real.exp (2 * x ℓ) := Finset.prod_le_prod₀
          (fun ℓ _ => Finset.sum_nonneg fun j _ => pow_nonneg (hx0 ℓ) j)
          (fun ℓ _ => (hgeom ℓ).trans (inv_one_sub_le_exp_two_mul (hx0 ℓ) (hxhalf ℓ)))
    _ = Real.exp (2 * ∑ ℓ, x ℓ) := by rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (2 / Real.exp 1) := Real.exp_le_exp.2 (by
          have := mul_le_mul_of_nonneg_left hsumx (show (0 : ℝ) ≤ 2 by norm_num)
          rwa [mul_one_div] at this)
    _ < 2.1 := exp_two_div_e_lt

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {d : ι → Type} [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)]
  {s : Type} [Fintype s] [DecidableEq s]

/-- *Superseded by `B4_step4_bad_uncond`, which drops `Hyp.LowRankNet`
(discharged by `lowRankNet_holds`); kept unchanged, as the form proved from the hypothesis.*

**Proposition B4, Step 4, bad-set form**: a failure set of measure at most `2.1δ` off which
the uniform oracle inequality holds. -/
theorem B4_step4_bad (hNet : Hyp.LowRankNet)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ)
    (hδe : δ ≤ Real.exp (-1))
    (hw : ∀ ℓ, Real.log (Fintype.card ι / δ) ≤ Fintype.card (d ℓ) + Fintype.card κ)
    (m : ι → ℕ) :
    ∃ bad : Set Ω, μ bad ≤ ENNReal.ofReal (2.1 * δ) ∧ ∀ ω ∉ bad, ∀ r : ι → ℕ, (∀ ℓ, r ℓ ≤ m ℓ) →
      ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δh ℓ).rank ≤ r ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ r ℓ) →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) (blockDiagonal' S) ≤ 12 * ∑ ℓ, mtailSq (blk Δs ℓ * R ℓ) (r ℓ) +
        3072 * σ ^ 2 * (2 * wcount κ d r + Real.log (1 / δ)) / Fintype.card s := by
  classical
  set w : ι → ℝ := fun ℓ => Fintype.card (d ℓ) + Fintype.card κ
  have hδ1 : δ ≤ 1 := hδe.trans (by
    rw [Real.exp_le_one_iff]; norm_num)
  have hlogδ : Real.log δ ≤ -1 := by
    rw [← Real.log_exp (-1)]; exact Real.log_le_log hδ hδe
  -- `w_ℓ ≥ log L + 1`
  have hwL : ∀ ℓ, Real.log (Fintype.card ι) + 1 ≤ w ℓ := fun ℓ => by
    have hL : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨ℓ⟩
    have := hw ℓ
    rw [Real.log_div (by exact_mod_cast hL.ne') hδ.ne'] at this
    simp only [w]; linarith
  -- Lemma B.2 at confidence `δ e^{−|r|_w}` for each `r`
  have hbad : ∀ r : ι → ℕ, ∃ bad : Set Ω,
      μ bad ≤ ENNReal.ofReal (δ * Real.exp (-wcount κ d r)) ∧ ∀ ω ∉ bad,
      ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δh ℓ).rank ≤ r ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ r ℓ) →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) (blockDiagonal' S) ≤ 12 * ∑ ℓ, mtailSq (blk Δs ℓ * R ℓ) (r ℓ) +
        3072 * σ ^ 2 * (2 * wcount κ d r + Real.log (1 / δ)) / Fintype.card s := fun r => by
    have hw0 : 0 ≤ wcount κ d r := Finset.sum_nonneg fun ℓ _ => by positivity
    have hδr : 0 < δ * Real.exp (-wcount κ d r) := by positivity
    have hδr1 : δ * Real.exp (-wcount κ d r) ≤ 1 := by
      calc δ * Real.exp (-wcount κ d r) ≤ 1 * 1 :=
            mul_le_mul hδ1 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
              zero_le_one
        _ = 1 := one_mul 1
    obtain ⟨bad, hb, hg⟩ := lemmaB2_bad hNet μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδr hδr1 r
    have hlog : Real.log (1 / (δ * Real.exp (-wcount κ d r))) =
        Real.log (1 / δ) + wcount κ d r := by
      rw [one_div, Real.log_inv, Real.log_mul hδ.ne' (Real.exp_pos _).ne', Real.log_exp,
        one_div, Real.log_inv]; ring
    refine ⟨bad, hb, fun ω hω Δh hΔh hmin => ?_⟩
    have := hg ω hω Δh hΔh hmin
    rw [hlog] at this
    calc wSq (Δh - Δs) (blockDiagonal' S) ≤ _ := this
      _ = _ := by ring
  choose bad hbadμ hbadgood using hbad
  set Rset := Fintype.piFinset (fun ℓ => range (m ℓ + 1))
  have hsum := sum_exp_neg_wcount_le w hwL m
  have hμ : μ (⋃ r ∈ Rset, bad r) ≤ ENNReal.ofReal (2.1 * δ) := by
    calc μ (⋃ r ∈ Rset, bad r) ≤ ∑ r ∈ Rset, μ (bad r) := measure_biUnion_finset_le _ _
      _ ≤ ∑ r ∈ Rset, ENNReal.ofReal (δ * Real.exp (-wcount κ d r)) :=
          Finset.sum_le_sum fun r _ => hbadμ r
      _ = ENNReal.ofReal (∑ r ∈ Rset, δ * Real.exp (-wcount κ d r)) :=
          (ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity).symm
      _ ≤ ENNReal.ofReal (2.1 * δ) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.mul_sum, mul_comm]
          exact mul_le_mul_of_nonneg_right hsum.le hδ.le
  refine ⟨⋃ r ∈ Rset, bad r, hμ, fun ω hω => ?_⟩
  intro r hr
  have hmem : r ∈ Rset := Fintype.mem_piFinset.2 fun ℓ => Finset.mem_range.2 (by
    have := hr ℓ; omega)
  have hω' : ω ∉ bad r := fun h => hω (Set.mem_biUnion hmem h)
  exact hbadgood r ω hω'

/-- *Superseded by `B4_step4_uncond`, which drops `Hyp.LowRankNet`
(discharged by `lowRankNet_holds`); kept unchanged, as the form proved from the hypothesis.*

**Proposition B4, Step 4 (uniform oracle inequality).** Assume `δ ≤ 1/e` and
`log(L/δ) ≤ w_ℓ` for every `ℓ`. On `ℰ₀`, with probability at least `1 − 2.1δ` over the noise,
simultaneously for every `r` with `r_ℓ ≤ m_ℓ`, every block-rank-`r` empirical risk minimizer
satisfies `R(Δ̂_r) ≤ 12 ∑_ℓ T_ℓ(r_ℓ) + 3072 σ² (2|r|_w + log(1/δ))/n`. -/
theorem B4_step4 (hNet : Hyp.LowRankNet)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ)
    (hδe : δ ≤ Real.exp (-1))
    (hw : ∀ ℓ, Real.log (Fintype.card ι / δ) ≤ Fintype.card (d ℓ) + Fintype.card κ)
    (m : ι → ℕ) :
    1 - ENNReal.ofReal (2.1 * δ) ≤ μ {ω | ∀ r : ι → ℕ, (∀ ℓ, r ℓ ≤ m ℓ) →
      ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δh ℓ).rank ≤ r ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ r ℓ) →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) (blockDiagonal' S) ≤ 12 * ∑ ℓ, mtailSq (blk Δs ℓ * R ℓ) (r ℓ) +
        3072 * σ ^ 2 * (2 * wcount κ d r + Real.log (1 / δ)) / Fintype.card s} := by
  obtain ⟨bad, hbad, hgood⟩ := B4_step4_bad hNet μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδe hw m
  exact one_sub_le_of_compl μ hgood hbad

/-- *Superseded by `B4_step4_sqrt_uncond`, which drops `Hyp.LowRankNet`
(discharged by `lowRankNet_holds`); kept unchanged, as the form proved from the hypothesis.*

**Proposition B4, Step 4 with `R_ℓ = Σ_ℓ^{1/2}`** (the paper's form). -/
theorem B4_step4_sqrt (hNet : Hyp.LowRankNet)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ} (hS : ∀ ℓ, (S ℓ).PosDef)
    (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ)
    (hδe : δ ≤ Real.exp (-1))
    (hw : ∀ ℓ, Real.log (Fintype.card ι / δ) ≤ Fintype.card (d ℓ) + Fintype.card κ)
    (m : ι → ℕ) :
    1 - ENNReal.ofReal (2.1 * δ) ≤ μ {ω | ∀ r : ι → ℕ, (∀ ℓ, r ℓ ≤ m ℓ) →
      ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δh ℓ).rank ≤ r ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ r ℓ) →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) (blockDiagonal' S) ≤
        12 * ∑ ℓ, mtailSq (blk Δs ℓ * CFC.sqrt (S ℓ)) (r ℓ) +
        3072 * σ ^ 2 * (2 * wcount κ d r + Real.log (1 / δ)) / Fintype.card s} :=
  B4_step4 hNet μ X (fun ℓ => sqrt_mul_transpose_sqrt (hS ℓ).posSemidef)
    (fun ℓ => isUnit_det_sqrt (hS ℓ)) hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδe hw m

end LoraRank
