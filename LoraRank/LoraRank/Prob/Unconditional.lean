import LoraRank.Prob.LowRankNet
import LoraRank.Prob.B4Step4

/-!
# Hypothesis-free forms of Lemma B.N, Lemma B.2 and Proposition B4, Step 4

`LowRankNet` is discharged (`lowRankNet_holds`), so each theorem below is the corresponding
theorem with that hypothesis supplied. The statements are otherwise identical to the originals,
which are kept unchanged.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Matrix ENNReal NNReal MatrixOrder

namespace LoraRank

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
  {d : ι → Type} [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)]

/-- **Lemma B.N, cardinality form, unconditional.**
    Same statement as `lemmaBN_card`, without `Hyp.LowRankNet`. -/
theorem lemmaBN_card_uncond (s : ι → ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (∀ ℓ, Matrix κ (d ℓ) ℝ), (∀ V ∈ N, V ∈ blockSet κ d s) ∧
      (∀ V ∈ blockSet κ d s, ∃ V' ∈ N, ∑ ℓ, frobSq (V ℓ - V' ℓ) ≤ ε ^ 2) ∧
      (N.card : ℝ) ≤ (6 / ε) ^ (activeSet κ d s).card *
        ∏ ℓ ∈ activeSet κ d s, (18 / ε) ^ ((Fintype.card κ + Fintype.card (d ℓ) + 1) * s ℓ) :=
  lemmaBN_card lowRankNet_holds s hε hε1

/-- **Lemma B.N (block-rank net), unconditional.**
    Same statement as `lemmaBN`, without `Hyp.LowRankNet`. -/
theorem lemmaBN_uncond (s : ι → ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (∀ ℓ, Matrix κ (d ℓ) ℝ), (∀ V ∈ N, V ∈ blockSet κ d s) ∧
      (∀ V ∈ blockSet κ d s, ∃ V' ∈ N, ∑ ℓ, frobSq (V ℓ - V' ℓ) ≤ ε ^ 2) ∧
      Real.log N.card ≤ ∑ ℓ, (s ℓ : ℝ) * ((Fintype.card (d ℓ) + Fintype.card κ : ℝ) + 1) *
        Real.log (18 / ε) + (activeCount s : ℝ) * Real.log (6 / ε) :=
  lemmaBN lowRankNet_holds s hε hε1

variable {s : Type} [Fintype s] [DecidableEq s]

/-- **Lemma B.2 (oracle inequality, c₂ = 3072), unconditional.**
    Same statement as `lemmaB2`, without `Hyp.LowRankNet`. -/
theorem lemmaB2_uncond {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (r : ι → ℕ) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δh ℓ).rank ≤ r ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ r ℓ) →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) (blockDiagonal' S) ≤ 12 * ∑ ℓ, mtailSq (blk Δs ℓ * R ℓ) (r ℓ) +
        3072 * σ ^ 2 * (wcount κ d r + Real.log (1 / δ)) / Fintype.card s} :=
  lemmaB2 lowRankNet_holds μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδ1 r

/-- **Lemma B.2 with `R_ℓ = Σ_ℓ^{1/2}`, unconditional.**
    Same statement as `lemmaB2_sqrt`, without `Hyp.LowRankNet`. -/
theorem lemmaB2_sqrt_uncond {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ} (hS : ∀ ℓ, (S ℓ).PosDef)
    (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (r : ι → ℕ) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δh ℓ).rank ≤ r ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ r ℓ) →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) (blockDiagonal' S) ≤
        12 * ∑ ℓ, mtailSq (blk Δs ℓ * CFC.sqrt (S ℓ)) (r ℓ) +
        3072 * σ ^ 2 * (wcount κ d r + Real.log (1 / δ)) / Fintype.card s} :=
  lemmaB2_sqrt lowRankNet_holds μ X hS hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδ1 r

/-- **Proposition B4, Step 4 (uniform oracle inequality), unconditional.**
    Same statement as `B4_step4`, without `Hyp.LowRankNet`. -/
theorem B4_step4_uncond {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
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
        3072 * σ ^ 2 * (2 * wcount κ d r + Real.log (1 / δ)) / Fintype.card s} :=
  B4_step4 lowRankNet_holds μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδe hw m

/-- **Proposition B4, Step 4 with `R_ℓ = Σ_ℓ^{1/2}`, unconditional.**
    Same statement as `B4_step4_sqrt`, without `Hyp.LowRankNet`. -/
theorem B4_step4_sqrt_uncond {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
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
  B4_step4_sqrt lowRankNet_holds μ X hS hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδe hw m

/-- **Lemma B.2, bad-event form, unconditional.**
    Same statement as `lemmaB2_bad`, without `Hyp.LowRankNet`. -/
theorem lemmaB2_bad_uncond {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (r : ι → ℕ) :
    ∃ bad : Set Ω, μ bad ≤ ENNReal.ofReal δ ∧ ∀ ω ∉ bad,
      ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δh ℓ).rank ≤ r ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ r ℓ) →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) (blockDiagonal' S) ≤ 12 * ∑ ℓ, mtailSq (blk Δs ℓ * R ℓ) (r ℓ) +
        3072 * σ ^ 2 * (wcount κ d r + Real.log (1 / δ)) / Fintype.card s :=
  lemmaB2_bad lowRankNet_holds μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδ1 r

/-- **Proposition B4, Step 4, bad-set form, unconditional.**
    Same statement as `B4_step4_bad`, without `Hyp.LowRankNet`. -/
theorem B4_step4_bad_uncond {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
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
        3072 * σ ^ 2 * (2 * wcount κ d r + Real.log (1 / δ)) / Fintype.card s :=
  B4_step4_bad lowRankNet_holds μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδe hw m

/-- **Lemma B.2, bad-event form, uniform in `Δ*`, unconditional.**
    `lemmaB2_bad_unif` without `Hyp.LowRankNet`: one noise event of probability at most `δ`
    on which the oracle inequality holds for every target `Δ*` simultaneously. -/
theorem lemmaB2_bad_unif_uncond {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (r : ι → ℕ) :
    ∃ bad : Set Ω, μ bad ≤ ENNReal.ofReal δ ∧ ∀ ω ∉ bad, ∀ Δs : Matrix κ (Σ ℓ, d ℓ) ℝ,
      ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δh ℓ).rank ≤ r ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ r ℓ) →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) (blockDiagonal' S) ≤ 12 * ∑ ℓ, mtailSq (blk Δs ℓ * R ℓ) (r ℓ) +
        3072 * σ ^ 2 * (wcount κ d r + Real.log (1 / δ)) / Fintype.card s :=
  lemmaB2_bad_unif lowRankNet_holds μ X hR hdet hn hS₁ hS₂ hσ E₀ hE₀ hδ hδ1 r

end LoraRank
