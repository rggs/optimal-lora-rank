import LoraRank.Prob.Joint
import LoraRank.Prob.TheoremAiProb
import LoraRank.Prob.B1Risk

/-!
# End-to-end statements: design and noise both random

Under `DesignModel` (whitened design `W` with independent isotropic `K`-sub-Gaussian rows,
`X = WRᵀ`, `Σ = RRᵀ`, standard Gaussian noise `E₀ ⊥ W`) and `n ≥ C₀K⁴(d + log(1/δ))`, Lemma 0
(from `SampleCovBound`) holds with probability at least `1 − δ`, and on it each conditional
statement holds with probability at least `1 − δ` over the noise; Fubini gives `1 − 2δ`.

* `theoremA_i_joint` (`SampleCovBound`, `GaussianOpNormBound`): Theorem A(i) with the paper's
  constant `12/(2α − 1) + 144`;
* `theoremA_i_joint_uncond` (`SampleCovBound` only): constant `12/(2α − 1) + 6144`;
* `B1i_risk_joint`, `B1iii_upper_risk_joint` (`SampleCovBound` only).

The comparator `r ∈ ℛ_P` is fixed before the data (it is deterministic), so taking it to be a
minimizer of `F` over `ℛ_P` gives the paper's `min_{ℛ_P} F` form.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Matrix ENNReal MatrixOrder

namespace LoraRank

section single

variable {s d₁ d₂ : Type} [Fintype s] [Fintype d₁] [Fintype d₂]
  [DecidableEq s] [DecidableEq d₁] [DecidableEq d₂]

/-- **Theorem A(i), end to end**, from `SampleCovBound` and `GaussianOpNormBound`. With
probability at least `1 − 2δ` over design and noise, every rank-`≤ r̄` minimizer has
`R(Δ̂_{r̄}) ≤ (12/(2α − 1) + 144) C^{1/α} (σ² D_δ/n)^{1 − 1/(2α)}`. -/
theorem theoremA_i_joint (hcov : Hyp.SampleCovBound) (hGauss : Hyp.GaussianOpNormBound)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Matrix s d₁ ℝ} {E₀ : Ω → Matrix s d₂ ℝ} {K : ℝ} (hM : DesignModel μ W E₀ K)
    {R : Matrix d₁ d₁ ℝ} (hdet : IsUnit R.det) (hn : 0 < Fintype.card s)
    (Δs : Matrix d₂ d₁ ℝ) {σ : ℝ} (hσ : 0 < σ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 1 ≤ Fintype.card d₁)
    (hN : lemma0Const hcov * K ^ 4 * (Fintype.card d₁ + Real.log (1 / δ)) ≤ Fintype.card s)
    {α C : ℝ} (hα : 1 / 2 < α) (hC : 0 < C)
    (hA3 : ∀ i : ℕ, msv (Δs * R) i ≤ C * ((i : ℝ) + 1) ^ (-α))
    (hρ : 1 ≤ (C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))) :
    1 - ENNReal.ofReal (2 * δ) ≤ μ {ω | ∀ Δh : Matrix d₂ d₁ ℝ,
      Δh.rank ≤ ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊ →
      (∀ Δ : Matrix d₂ d₁ ℝ,
        Δ.rank ≤ ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊ →
        empLoss (W ω * Rᵀ) Δs (σ • E₀ ω) Δh ≤ empLoss (W ω * Rᵀ) Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) (R * Rᵀ) ≤ (12 / (2 * α - 1) + 144) * C ^ (1 / α) *
        (σ ^ 2 * Ddelta d₁ d₂ δ / Fintype.card s) ^ (1 - 1 / (2 * α))} :=
  model_joint hcov hM R hδ hδ1 hd hN (measurableSet_good_rank R (R * Rᵀ) Δs σ _ _)
    fun w h₁ h₂ => theoremA_i_cond hGauss (Hyp.stdGaussMatrix s d₂) (w * Rᵀ)
      (posDef_mul_transpose_self hdet) rfl hdet hn h₁ h₂ Δs hσ id HasLaw.id hδ hδ1 hα hC hA3 hρ

/-- **Theorem A(i), end to end**, from `SampleCovBound` only (Lemma 2 via Lemma B.2). With
probability at least `1 − 2δ` over design and noise, every rank-`≤ r̄` minimizer has
`R(Δ̂_{r̄}) ≤ (12/(2α − 1) + 6144) C^{1/α} (σ² D_δ/n)^{1 − 1/(2α)}`. -/
theorem theoremA_i_joint_uncond (hcov : Hyp.SampleCovBound)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Matrix s d₁ ℝ} {E₀ : Ω → Matrix s d₂ ℝ} {K : ℝ} (hM : DesignModel μ W E₀ K)
    {R : Matrix d₁ d₁ ℝ} (hdet : IsUnit R.det) (hn : 0 < Fintype.card s)
    (Δs : Matrix d₂ d₁ ℝ) {σ : ℝ} (hσ : 0 < σ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 1 ≤ Fintype.card d₁)
    (hN : lemma0Const hcov * K ^ 4 * (Fintype.card d₁ + Real.log (1 / δ)) ≤ Fintype.card s)
    {α C : ℝ} (hα : 1 / 2 < α) (hC : 0 < C)
    (hA3 : ∀ i : ℕ, msv (Δs * R) i ≤ C * ((i : ℝ) + 1) ^ (-α))
    (hρ : 1 ≤ (C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))) :
    1 - ENNReal.ofReal (2 * δ) ≤ μ {ω | ∀ Δh : Matrix d₂ d₁ ℝ,
      Δh.rank ≤ ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊ →
      (∀ Δ : Matrix d₂ d₁ ℝ,
        Δ.rank ≤ ⌈(C ^ 2 * Fintype.card s / (σ ^ 2 * Ddelta d₁ d₂ δ)) ^ (1 / (2 * α))⌉₊ →
        empLoss (W ω * Rᵀ) Δs (σ • E₀ ω) Δh ≤ empLoss (W ω * Rᵀ) Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) (R * Rᵀ) ≤ (12 / (2 * α - 1) + 6144) * C ^ (1 / α) *
        (σ ^ 2 * Ddelta d₁ d₂ δ / Fintype.card s) ^ (1 - 1 / (2 * α))} :=
  model_joint hcov hM R hδ hδ1 hd hN (measurableSet_good_rank R (R * Rᵀ) Δs σ _ _)
    fun w h₁ h₂ => theoremA_i_uncond (Hyp.stdGaussMatrix s d₂) (w * Rᵀ) rfl hdet hn h₁ h₂ Δs hσ
      id HasLaw.id hδ hδ1 hα hC hA3 hρ

end single

section block

variable {ι : Type} [Fintype ι] [LinearOrder ι] {κ : Type} [Fintype κ] [DecidableEq κ]
  {d : ι → Type} [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)]
  {s : Type} [Fintype s] [DecidableEq s]

/-- **Theorem B1(i), risk form, end to end** (`SampleCovBound` only). For every `r ∈ ℛ_P`, with
probability at least `1 − 2δ` over design and noise, every minimizer at the greedy ranks `r^G`
has `R(Δ̂_{r^G}) ≤ 12(F(r) + v_rej) + c₂σ² log(1/δ)/n`. -/
theorem B1i_risk_joint (hcov : Hyp.SampleCovBound)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Matrix s (Σ ℓ, d ℓ) ℝ} {E₀ : Ω → Matrix s κ ℝ} {K : ℝ} (hM : DesignModel μ W E₀ K)
    {R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ} (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 1 ≤ Fintype.card (Σ ℓ, d ℓ))
    (hN : lemma0Const hcov * K ^ 4 * (Fintype.card (Σ ℓ, d ℓ) + Real.log (1 / δ)) ≤
      Fintype.card s)
    (hk : 0 < Fintype.card κ) {P : ℝ} (hP : 0 ≤ P) (r : ι → ℕ)
    (hr : (matProblem κ d Δs R σ (Fintype.card s) hk).Feasible r)
    (hc : (matProblem κ d Δs R σ (Fintype.card s) hk).cost r ≤ P) :
    1 - ENNReal.ofReal (2 * δ) ≤ μ {ω | ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
      (∀ ℓ, (blk Δh ℓ).rank ≤ (matProblem κ d Δs R σ (Fintype.card s) hk).rG P ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ,
        (∀ ℓ, (blk Δ ℓ).rank ≤ (matProblem κ d Δs R σ (Fintype.card s) hk).rG P ℓ) →
        empLoss (W ω * (blockDiagonal' R)ᵀ) Δs (σ • E₀ ω) Δh ≤
          empLoss (W ω * (blockDiagonal' R)ᵀ) Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) (blockDiagonal' fun ℓ => R ℓ * (R ℓ)ᵀ) ≤
        12 * ((matProblem κ d Δs R σ (Fintype.card s) hk).F r +
          (matProblem κ d Δs R σ (Fintype.card s) hk).vRej P) +
        3072 * σ ^ 2 * Real.log (1 / δ) / Fintype.card s} := by
  have hBD := blockDiagonal'_mul_transpose (R := R) (S := fun ℓ => R ℓ * (R ℓ)ᵀ) fun _ => rfl
  refine model_joint hcov hM (blockDiagonal' R) hδ hδ1 hd hN
    (measurableSet_good_blockRank (blockDiagonal' R) _ Δs σ _ _) fun w h₁ h₂ => ?_
  rw [hBD] at h₁ h₂
  exact (B1i_risk (hk := hk) (Hyp.stdGaussMatrix s κ) (w * (blockDiagonal' R)ᵀ) (fun _ => rfl)
    hdet hn h₁ h₂ hσ id HasLaw.id hδ hδ1 hP).trans
    (measure_mono fun e he Δh hΔh hmin => he Δh hΔh hmin r hr hc)

/-- **Theorem B1(iii), upper bound, risk form, end to end** (`SampleCovBound` only). For every
`Δ*` in the envelope class and every `r^P ∈ ℛ_P`, with probability at least `1 − 2δ` over design
and noise, every minimizer at the envelope ranks `r^E` has
`R(Δ̂_{r^E}) ≤ 12(∑_ℓ T̄_ℓ(r^P_ℓ) + K_α U₀ + v̄_rej) + c₂σ² log(1/δ)/n`. -/
theorem B1iii_upper_risk_joint [Nonempty ι] (hcov : Hyp.SampleCovBound)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Matrix s (Σ ℓ, d ℓ) ℝ} {E₀ : Ω → Matrix s κ ℝ} {K : ℝ} (hM : DesignModel μ W E₀ K)
    {R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ} (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 1 ≤ Fintype.card (Σ ℓ, d ℓ))
    (hN : lemma0Const hcov * K ^ 4 * (Fintype.card (Σ ℓ, d ℓ) + Real.log (1 / δ)) ≤
      Fintype.card s)
    (E : Envelope ι) (hEm : ∀ ℓ, E.m ℓ = min (Fintype.card (d ℓ)) (Fintype.card κ))
    (hEw : ∀ ℓ, E.w ℓ = Fintype.card (d ℓ) + Fintype.card κ)
    (hEβ : E.β = 256 * σ ^ 2 / Fintype.card s)
    (hA : ∀ ℓ (i : ℕ), msv (blk Δs ℓ * R ℓ) i ≤ E.C ℓ * ((i : ℝ) + 1) ^ (-E.α ℓ))
    (h1 : ∀ ℓ, 1 ≤ E.rhoL ℓ) {P : ℝ} (hP : 0 ≤ P) (hk : 0 < Fintype.card κ)
    (rP : ι → ℕ) (hrP : E.toProblem.Feasible rP) (hcP : E.toProblem.cost rP ≤ P) :
    1 - ENNReal.ofReal (2 * δ) ≤ μ {ω | ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
      (∀ ℓ, (blk Δh ℓ).rank ≤ E.rE P ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ E.rE P ℓ) →
        empLoss (W ω * (blockDiagonal' R)ᵀ) Δs (σ • E₀ ω) Δh ≤
          empLoss (W ω * (blockDiagonal' R)ᵀ) Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) (blockDiagonal' fun ℓ => R ℓ * (R ℓ)ᵀ) ≤
        12 * (∑ ℓ, E.toProblem.tail ℓ (rP ℓ) +
          256 * (2 + univ.sup' univ_nonempty (fun ℓ => 1 / (2 * E.α ℓ - 1))) * E.U0 +
          E.toProblem.vRej P) +
        3072 * σ ^ 2 * Real.log (1 / δ) / Fintype.card s} := by
  have hBD := blockDiagonal'_mul_transpose (R := R) (S := fun ℓ => R ℓ * (R ℓ)ᵀ) fun _ => rfl
  refine model_joint hcov hM (blockDiagonal' R) hδ hδ1 hd hN
    (measurableSet_good_blockRank (blockDiagonal' R) _ Δs σ _ _) fun w h₁ h₂ => ?_
  rw [hBD] at h₁ h₂
  exact (B1iii_upper_risk (Hyp.stdGaussMatrix s κ) (w * (blockDiagonal' R)ᵀ) (fun _ => rfl)
    hdet hn h₁ h₂ hσ id HasLaw.id hδ hδ1 E hEm hEw hEβ hA h1 hP hk).trans
    (measure_mono fun e he Δh hΔh hmin => he Δh hΔh hmin rP hrP hcP)

end block

end LoraRank
