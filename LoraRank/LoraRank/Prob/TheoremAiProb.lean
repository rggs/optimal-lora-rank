import LoraRank.Prob.Lemma2ViaB2
import LoraRank.Prob.Lemma2
import LoraRank.PartA.TheoremAi
import LoraRank.LinAlg.Sqrt

/-!
# Theorem A(i), conditional on the design

Fix `X` on `ℰ₀` (`½Σ ≼ Σ̂ ≼ (3/2)Σ`). Let `ν = σ² D_δ / n`, `ρ = (C² n/(σ² D_δ))^{1/(2α)}`,
`r̄ = ⌈ρ⌉`, and suppose `M* = Δ* R` (`RRᵀ = Σ`) satisfies (A3) and `ρ ≥ 1`. Then with
probability at least `1 − δ` over the noise, every rank-`≤ r̄` minimizer satisfies

* `theoremA_i_cond` (from `Hyp.GaussianOpNormBound`, sharp Lemma 2):
  `R(Δ̂_{r̄}) ≤ (12/(2α − 1) + 144) C^{1/α} ν^{1 − 1/(2α)}`, the paper's constant;
* `theoremA_i_uncond` (no hypotheses, Lemma 2 via Lemma B.2):
  `R(Δ̂_{r̄}) ≤ (12/(2α − 1) + 6144) C^{1/α} ν^{1 − 1/(2α)}`.

`_sqrt` versions take `R = Σ^{1/2}`.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal MatrixOrder

namespace LoraRank

variable {s d₁ d₂ : Type} [Fintype s] [Fintype d₁] [Fintype d₂]
  [DecidableEq s] [DecidableEq d₁] [DecidableEq d₂]

/-- `ρ ≥ 1` forces `D_δ > 0` (else `ρ = 0`). -/
lemma Ddelta_pos_of_rho {σ C α δ : ℝ} (hα : 1 / 2 < α) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hρ : 1 ≤ (C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))) :
    0 < Ddelta d₁ d₂ δ := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have h0 : 0 ≤ Ddelta d₁ d₂ δ := by rw [Ddelta]; positivity
  refine lt_of_le_of_ne h0 fun h => ?_
  rw [← h, mul_zero, div_zero, Real.zero_rpow (by positivity)] at hρ
  linarith

lemma one_le_ceil_of_one_le {ρ : ℝ} (hρ : 1 ≤ ρ) : 1 ≤ ⌈ρ⌉₊ :=
  Nat.one_le_iff_ne_zero.2 fun h => by rw [Nat.ceil_eq_zero] at h; linarith

/-- **Theorem A(i), conditional on `ℰ₀`, from `GaussianOpNormBound`.** With probability at
least `1 − δ` over the noise, every rank-`≤ r̄` minimizer has
`R(Δ̂_{r̄}) ≤ (12/(2α − 1) + 144) C^{1/α} (σ² D_δ/n)^{1 − 1/(2α)}`. -/
theorem theoremA_i_cond (hGauss : Hyp.GaussianOpNormBound)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s d₁ ℝ) {S R : Matrix d₁ d₁ ℝ} (hS : S.PosDef) (hR : R * Rᵀ = S)
    (hdet : IsUnit R.det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • S - empCov X).PosSemidef)
    (Δs : Matrix d₂ d₁ ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s d₂ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s d₂) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {α C : ℝ} (hα : 1 / 2 < α) (hC : 0 < C)
    (hA3 : ∀ i : ℕ, msv (Δs * R) i ≤ C * ((i : ℝ) + 1) ^ (-α))
    (hρ : 1 ≤ (C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δh : Matrix d₂ d₁ ℝ,
      Δh.rank ≤ ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊ →
      (∀ Δ : Matrix d₂ d₁ ℝ,
        Δ.rank ≤ ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊ →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) S ≤ (12 / (2 * α - 1) + 144) * C ^ (1 / α) *
        (σ ^ 2 * Ddelta d₁ d₂ δ / Fintype.card s) ^ (1 - 1 / (2 * α))} := by
  have hD := Ddelta_pos_of_rho hα hδ hδ1 hρ
  have hn' : (0 : ℝ) < Fintype.card s := by exact_mod_cast hn
  refine (lemma2 hGauss μ X hS hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδ1
    ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊).trans
    (measure_mono fun ω hω Δh hΔh hmin => ?_)
  exact theoremA_i _ hα hC hσ hD hn' hA3 hρ (hω Δh hΔh hmin)

/-- **Theorem A(i), conditional on `ℰ₀`, no hypotheses.** With probability at least `1 − δ`
over the noise, every rank-`≤ r̄` minimizer has
`R(Δ̂_{r̄}) ≤ (12/(2α − 1) + 6144) C^{1/α} (σ² D_δ/n)^{1 − 1/(2α)}`. -/
theorem theoremA_i_uncond
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s d₁ ℝ) {S R : Matrix d₁ d₁ ℝ} (hR : R * Rᵀ = S)
    (hdet : IsUnit R.det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • S - empCov X).PosSemidef)
    (Δs : Matrix d₂ d₁ ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s d₂ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s d₂) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {α C : ℝ} (hα : 1 / 2 < α) (hC : 0 < C)
    (hA3 : ∀ i : ℕ, msv (Δs * R) i ≤ C * ((i : ℝ) + 1) ^ (-α))
    (hρ : 1 ≤ (C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δh : Matrix d₂ d₁ ℝ,
      Δh.rank ≤ ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊ →
      (∀ Δ : Matrix d₂ d₁ ℝ,
        Δ.rank ≤ ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊ →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) S ≤ (12 / (2 * α - 1) + 6144) * C ^ (1 / α) *
        (σ ^ 2 * Ddelta d₁ d₂ δ / Fintype.card s) ^ (1 - 1 / (2 * α))} := by
  have hD := Ddelta_pos_of_rho hα hδ hδ1 hρ
  have hn' : (0 : ℝ) < Fintype.card s := by exact_mod_cast hn
  refine (lemma2_viaB2_Ddelta μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδ1
    (one_le_ceil_of_one_le hρ)).trans (measure_mono fun ω hω Δh hΔh hmin => ?_)
  have := theoremA_i_gen _ hα hC hσ hD hn' (by norm_num : (0 : ℝ) ≤ 3072) hA3 hρ
    (hω Δh hΔh hmin)
  norm_num at this ⊢
  exact this

/-- **Theorem A(i), conditional on `ℰ₀`, from `GaussianOpNormBound`, with `R = Σ^{1/2}`.** -/
theorem theoremA_i_cond_sqrt (hGauss : Hyp.GaussianOpNormBound)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s d₁ ℝ) {S : Matrix d₁ d₁ ℝ} (hS : S.PosDef) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • S - empCov X).PosSemidef)
    (Δs : Matrix d₂ d₁ ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s d₂ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s d₂) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {α C : ℝ} (hα : 1 / 2 < α) (hC : 0 < C)
    (hA3 : ∀ i : ℕ, msv (Δs * CFC.sqrt S) i ≤ C * ((i : ℝ) + 1) ^ (-α))
    (hρ : 1 ≤ (C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δh : Matrix d₂ d₁ ℝ,
      Δh.rank ≤ ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊ →
      (∀ Δ : Matrix d₂ d₁ ℝ,
        Δ.rank ≤ ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊ →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) S ≤ (12 / (2 * α - 1) + 144) * C ^ (1 / α) *
        (σ ^ 2 * Ddelta d₁ d₂ δ / Fintype.card s) ^ (1 - 1 / (2 * α))} :=
  theoremA_i_cond hGauss μ X hS (sqrt_mul_transpose_sqrt hS.posSemidef) (isUnit_det_sqrt hS) hn
    hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδ1 hα hC hA3 hρ

/-- **Theorem A(i), conditional on `ℰ₀`, no hypotheses, with `R = Σ^{1/2}`.** -/
theorem theoremA_i_uncond_sqrt
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s d₁ ℝ) {S : Matrix d₁ d₁ ℝ} (hS : S.PosDef) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • S - empCov X).PosSemidef)
    (Δs : Matrix d₂ d₁ ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s d₂ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s d₂) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {α C : ℝ} (hα : 1 / 2 < α) (hC : 0 < C)
    (hA3 : ∀ i : ℕ, msv (Δs * CFC.sqrt S) i ≤ C * ((i : ℝ) + 1) ^ (-α))
    (hρ : 1 ≤ (C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δh : Matrix d₂ d₁ ℝ,
      Δh.rank ≤ ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊ →
      (∀ Δ : Matrix d₂ d₁ ℝ,
        Δ.rank ≤ ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊ →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) S ≤ (12 / (2 * α - 1) + 6144) * C ^ (1 / α) *
        (σ ^ 2 * Ddelta d₁ d₂ δ / Fintype.card s) ^ (1 - 1 / (2 * α))} :=
  theoremA_i_uncond μ X (sqrt_mul_transpose_sqrt hS.posSemidef) (isUnit_det_sqrt hS) hn
    hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδ1 hα hC hA3 hρ

end LoraRank
