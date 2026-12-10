import LoraRank.PartA.Lemma2Det
import LoraRank.PartA.Lemma1
import LoraRank.Prob.GaussianMatrix
import LoraRank.LinAlg.Weyl

/-!
# Lemma 2 (oracle inequality), from `GaussianOpNormBound`

Fix the design `X` on the event `ℰ₀` of Lemma 0 (`½Σ ≼ Σ̂ ≼ (3/2)Σ`). The noise is `E = σE₀`,
`E₀` with independent `N(0,1)` entries. Then with probability at least `1 − δ` over the noise,
**every** minimizer `Δ̂_r` of the empirical loss over rank `≤ r` satisfies

  `R(Δ̂_r) = ‖Δ̂_r − Δ*‖_Σ² ≤ 12 T(r) + 72 σ² r D_δ / n`,

with `T(r) = ∑_{i>r} σᵢ(Δ*R)²` (`RRᵀ = Σ`) and `D_δ = d₁ + d₂ + 2 log(1/δ)`.

The good event is stated for every minimizer, so it depends only on the noise (no measurable
selection); its probability is an outer-measure lower bound.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal MatrixOrder

namespace LoraRank

variable {s d₁ d₂ : Type} [Fintype s] [Fintype d₁] [Fintype d₂]
  [DecidableEq s] [DecidableEq d₁] [DecidableEq d₂]

/-- `σ₁(cB) = c σ₁(B)` for `c ≥ 0`. -/
lemma msv_smul_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℝ)
    {c : ℝ} (hc : 0 ≤ c) : msv (c • B) 0 = c * msv B 0 := by
  rw [msv, msv, sv_zero_eq_opNorm, sv_zero_eq_opNorm, map_smul, map_smul,
    norm_smul, Real.norm_of_nonneg hc]

/-- The empirical loss (times `n`) of `Δ` with response `Z = XΔ*ᵀ + E`. -/
noncomputable def empLoss (X : Matrix s d₁ ℝ) (Δs : Matrix d₂ d₁ ℝ) (E : Matrix s d₂ ℝ)
    (Δ : Matrix d₂ d₁ ℝ) : ℝ :=
  frobSq (X * Δsᵀ + E - X * Δᵀ)

/-- `D_δ = d₁ + d₂ + 2 log(1/δ)`. -/
noncomputable def Ddelta (d₁ d₂ : Type) [Fintype d₁] [Fintype d₂] (δ : ℝ) : ℝ :=
  Fintype.card d₁ + Fintype.card d₂ + 2 * Real.log (1 / δ)

/-- `1 − P(bad) ≤ P(good)` when `bad ∪ good` is everything (outer measure; no measurability). -/
lemma one_sub_le_of_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {good bad : Set Ω} (h : ∀ ω, ω ∉ bad → ω ∈ good) {p : ℝ≥0∞} (hbad : μ bad ≤ p) :
    1 - p ≤ μ good := by
  have hU : (Set.univ : Set Ω) ⊆ good ∪ bad := fun ω _ => by
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · exact Or.inl (h ω hb)
  have : 1 ≤ μ good + p := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ (good ∪ bad) := measure_mono hU
      _ ≤ μ good + μ bad := measure_union_le _ _
      _ ≤ μ good + p := add_le_add le_rfl hbad
  exact tsub_le_iff_right.2 this

/-- **Lemma 2 (oracle inequality).** On `ℰ₀`, for every `r`, with probability at least `1 − δ`
over the noise, every rank-`r` empirical risk minimizer `Δ̂_r` satisfies
`‖Δ̂_r − Δ*‖_Σ² ≤ 12 T(r) + 72 σ² r D_δ / n`. -/
theorem lemma2 (hGauss : Hyp.GaussianOpNormBound)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s d₁ ℝ) {S R : Matrix d₁ d₁ ℝ} (hS : S.PosDef) (hR : R * Rᵀ = S)
    (hdet : IsUnit R.det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • S - empCov X).PosSemidef)
    (Δs : Matrix d₂ d₁ ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s d₂ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s d₂) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (r : ℕ) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δh : Matrix d₂ d₁ ℝ, Δh.rank ≤ r →
      (∀ Δ : Matrix d₂ d₁ ℝ, Δ.rank ≤ r → empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) S ≤
        12 * mtailSq (Δs * R) r + 72 * σ ^ 2 * r * Ddelta d₁ d₂ δ / Fintype.card s} := by
  -- `XᵀX ≻ 0` on `ℰ₀`, hence an orthonormal basis `Q` of `col(X)`
  have hn' : (0 : ℝ) < Fintype.card s := Nat.cast_pos.2 hn
  have hXX : (Xᵀ * X).PosDef := by
    have hpd : (empCov X).PosDef := by
      have := (hS.smul (by norm_num : (0 : ℝ) < 1 / 2)).add_posSemidef hS₁
      rwa [add_sub_cancel] at this
    have := hpd.smul hn'
    rwa [empCov, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul] at this
  obtain ⟨Q, hQ, hQX⟩ := exists_orthonormal_colspace X hXX
  -- the Gaussian event
  set t := √(2 * Real.log (1 / δ))
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 2 * Real.log (1 / δ) := Real.sq_sqrt (by linarith)
  have hexp : Real.exp (-t ^ 2 / 2) = δ := by
    rw [ht2, show -(2 * Real.log (1 / δ)) / 2 = -Real.log (1 / δ) by ring, Real.exp_neg,
      Real.exp_log (by positivity), one_div, inv_inv]
  have hlaw := hasLaw_transpose_mul hE₀ Q hQ
  have hbad := hGauss.bound μ (fun ω => Qᵀ * E₀ ω) hlaw t ht
  rw [hexp] at hbad
  refine one_sub_le_of_compl μ (fun ω hω => ?_) hbad
  simp only [Set.mem_ofPred_eq, not_lt] at hω
  intro Δh hΔh hmin
  -- the deterministic chain, with `g = σ(√d₁ + √d₂ + t)` and `Δ_r` from Lemma 1
  set g := σ * (√(Fintype.card d₁ : ℝ) + √(Fintype.card d₂ : ℝ) + t)
  have hG : msv (Qᵀ * (σ • E₀ ω)) 0 ≤ g := by
    rw [Matrix.mul_smul, msv_smul_zero _ hσ.le]
    exact mul_le_mul_of_nonneg_left hω hσ.le
  obtain ⟨hΔr, hT⟩ := lemma1_attained Δs hR hdet r
  set Δr := Matrix.toEuclideanLin.symm (trunc (Matrix.toEuclideanLin (Δs * R)) r) * R⁻¹
  have hdet' := lemma2_det X (σ • E₀ ω) S hn hΔh hΔr (hmin Δr hΔr) Q hQX hG hS₁ hS₂
  rw [hT] at hdet'
  have hg2 : g ^ 2 ≤ 3 * σ ^ 2 * Ddelta d₁ d₂ δ := by
    have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card d₁))
    have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card d₂))
    have hp : (√(Fintype.card d₁ : ℝ) + √(Fintype.card d₂ : ℝ) + t) ^ 2 ≤
        3 * (Fintype.card d₁ + Fintype.card d₂ + t ^ 2) := by
      nlinarith [sq_nonneg (√(Fintype.card d₁ : ℝ) - √(Fintype.card d₂ : ℝ)),
        sq_nonneg (√(Fintype.card d₁ : ℝ) - t), sq_nonneg (√(Fintype.card d₂ : ℝ) - t)]
    rw [Ddelta, ← ht2, show g ^ 2 = σ ^ 2 * (√(Fintype.card d₁ : ℝ) + √(Fintype.card d₂ : ℝ)
      + t) ^ 2 by ring]
    nlinarith [sq_nonneg σ]
  have : 24 * (r : ℝ) * g ^ 2 / Fintype.card s ≤
      72 * σ ^ 2 * r * Ddelta d₁ d₂ δ / Fintype.card s := by
    apply div_le_div_of_nonneg_right _ hn'.le
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc 24 * (r : ℝ) * g ^ 2 ≤ 24 * r * (3 * σ ^ 2 * Ddelta d₁ d₂ δ) :=
          mul_le_mul_of_nonneg_left hg2 (by positivity)
      _ = 72 * σ ^ 2 * r * Ddelta d₁ d₂ δ := by ring
  linarith

/-- **Lemma 2 with `R = Σ^{1/2}`** (the paper's form, `T(r) = ∑_{i>r} σᵢ(Δ*Σ^{1/2})²`). -/
theorem lemma2_sqrt (hGauss : Hyp.GaussianOpNormBound)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s d₁ ℝ) {S : Matrix d₁ d₁ ℝ} (hS : S.PosDef) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • S - empCov X).PosSemidef)
    (Δs : Matrix d₂ d₁ ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s d₂ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s d₂) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (r : ℕ) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δh : Matrix d₂ d₁ ℝ, Δh.rank ≤ r →
      (∀ Δ : Matrix d₂ d₁ ℝ, Δ.rank ≤ r → empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) S ≤ 12 * mtailSq (Δs * CFC.sqrt S) r +
        72 * σ ^ 2 * r * Ddelta d₁ d₂ δ / Fintype.card s} :=
  lemma2 hGauss μ X hS (sqrt_mul_transpose_sqrt hS.posSemidef) (isUnit_det_sqrt hS) hn hS₁ hS₂
    Δs hσ E₀ hE₀ hδ hδ1 r

end LoraRank
