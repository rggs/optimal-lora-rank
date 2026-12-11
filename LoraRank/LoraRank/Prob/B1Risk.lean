import LoraRank.Prob.Unconditional
import LoraRank.Alloc.TheoremB1iiiUpper

/-!
# Theorem B1(i) and B1(iii) (upper bound): the risk forms, conditional on the design

`matProblem` is the allocation problem of the matrix model: energies `s_{ℓ,i}² = σᵢ(Δ*_ℓ R_ℓ)²`,
`m_ℓ = min(d_ℓ, k)`, `w_ℓ = d_ℓ + k`, `β = 256σ²/n = c₂σ²/(12n)`. Its tail is the matrix tail
(`matProblem_tail`), so Lemma B.2 reads `R(Δ̂_r) ≤ 12 F(r) + c₂σ² log(1/δ)/n`
(`lemmaB2_F`).

* `B1i_risk`: on `ℰ₀`, with probability at least `1 − δ` over the noise, every minimizer at
  the greedy ranks `r^G` has `R ≤ 12(F(r) + v_rej) + c₂σ² log(1/δ)/n` for every `r ∈ ℛ_P`.
* `B1iii_upper_risk`: for `Δ*` in the class `𝒜` (`σᵢ(Δ*_ℓ R_ℓ) ≤ C_ℓ i^{−α_ℓ}`), with
  probability at least `1 − δ` over the noise, every minimizer at the envelope ranks `r^E` has
  `R ≤ 12(∑_ℓ T̄_ℓ(r^P_ℓ) + K U₀ + v̄_rej) + c₂σ² log(1/δ)/n` for every `r^P ∈ ℛ_P`, with
  `K = 256(2 + max_ℓ 1/(2α_ℓ − 1))`.

Both are stated for each fixed `Δ*` (see `notes/discrepancies.md`, C6).
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Matrix ENNReal MatrixOrder

namespace LoraRank

/-- `σᵢ(M) = 0` for `i ≥ min(#cols, #rows)`. -/
lemma msv_eq_zero_of_min_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {i : ℕ} (hi : min (Fintype.card n) (Fintype.card m) ≤ i) : msv M i = 0 := by
  refine sv_eq_zero_of_rank_le _ (le_trans (le_min ?_ ?_) hi)
  · exact (LinearMap.finrank_range_le _).trans (by simp)
  · exact (Submodule.finrank_le _).trans (by simp)

variable {ι : Type} [Fintype ι] [LinearOrder ι] {κ : Type} [Fintype κ] [DecidableEq κ]
  {d : ι → Type} [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)]
  {s : Type} [Fintype s] [DecidableEq s]

variable (κ d) in
/-- The allocation problem of the matrix model (Theorem B1): `e_{ℓ,i} = σᵢ(Δ*_ℓ R_ℓ)²`,
`m_ℓ = min(d_ℓ, k)`, `w_ℓ = d_ℓ + k`, `β = 256σ²/n`. Needs `k ≥ 1` for `w_ℓ > 0`. -/
noncomputable def matProblem (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) (R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ)
    (σ : ℝ) (n : ℕ) (hk : 0 < Fintype.card κ) : AllocProblem ι where
  m ℓ := min (Fintype.card (d ℓ)) (Fintype.card κ)
  w ℓ := Fintype.card (d ℓ) + Fintype.card κ
  e ℓ i := msv (blk Δs ℓ * R ℓ) i ^ 2
  β := 256 * σ ^ 2 / n
  w_pos ℓ := by have : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hk
                positivity
  β_nonneg := by positivity
  e_anti ℓ i j hij := pow_le_pow_left₀ (sv_nonneg _ _) (sv_antitone _ hij) 2

variable {Δs : Matrix κ (Σ ℓ, d ℓ) ℝ} {R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ} {σ : ℝ} {n : ℕ}
  {hk : 0 < Fintype.card κ}

/-- The allocation tail is the matrix tail: `T_ℓ(r) = ∑_{i ≥ r} σᵢ(Δ*_ℓ R_ℓ)²`. -/
lemma matProblem_tail (ℓ : ι) (r : ℕ) :
    (matProblem κ d Δs R σ n hk).tail ℓ r = mtailSq (blk Δs ℓ * R ℓ) r := by
  rw [AllocProblem.tail, mtailSq, tailSq]
  refine sum_subset (Ico_subset_Ico_right ?_) fun i hi hni => ?_
  · simp [matProblem]
  · have : min (Fintype.card (d ℓ)) (Fintype.card κ) ≤ i := by
      simp only [mem_Ico, not_and, not_lt] at hni; exact hni (mem_Ico.1 hi).1
    change msv _ i ^ 2 = 0
    rw [msv_eq_zero_of_min_le _ this]; simp

lemma matProblem_cost (r : ι → ℕ) : (matProblem κ d Δs R σ n hk).cost r = wcount κ d r := by
  simp only [AllocProblem.cost, wcount, matProblem]
  exact sum_congr rfl fun ℓ _ => mul_comm _ _

/-- Lemma B.2's right side is `12 F(r) + c₂σ² log(1/δ)/n`. -/
lemma lemmaB2_F (r : ι → ℕ) {δ : ℝ} (hn : 0 < n) :
    12 * ∑ ℓ, mtailSq (blk Δs ℓ * R ℓ) (r ℓ) + 3072 * σ ^ 2 * (wcount κ d r + Real.log (1 / δ)) / n
      = 12 * (matProblem κ d Δs R σ n hk).F r + 3072 * σ ^ 2 * Real.log (1 / δ) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [AllocProblem.F, matProblem_cost]
  simp only [matProblem_tail]
  change _ = 12 * (_ + 256 * σ ^ 2 / n * _) + _
  field_simp
  ring

/-- **Theorem B1(i), risk form, conditional on `ℰ₀`.** With probability at least `1 − δ` over
the noise, every minimizer at the greedy ranks `r^G` satisfies, for every `r ∈ ℛ_P`,
`R(Δ̂_{r^G}) ≤ 12(F(r) + v_rej) + c₂σ² log(1/δ)/n`. -/
theorem B1i_risk {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {P : ℝ} (hP : 0 ≤ P) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
      (∀ ℓ, (blk Δh ℓ).rank ≤ (matProblem κ d Δs R σ (Fintype.card s) hk).rG P ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ,
        (∀ ℓ, (blk Δ ℓ).rank ≤ (matProblem κ d Δs R σ (Fintype.card s) hk).rG P ℓ) →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      ∀ r, (matProblem κ d Δs R σ (Fintype.card s) hk).Feasible r →
        (matProblem κ d Δs R σ (Fintype.card s) hk).cost r ≤ P →
        wSq (Δh - Δs) (blockDiagonal' S) ≤
          12 * ((matProblem κ d Δs R σ (Fintype.card s) hk).F r +
            (matProblem κ d Δs R σ (Fintype.card s) hk).vRej P) +
          3072 * σ ^ 2 * Real.log (1 / δ) / Fintype.card s} := by
  set A := matProblem κ d Δs R σ (Fintype.card s) hk
  refine (lemmaB2_uncond μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδ1 (A.rG P)).trans
    (measure_mono fun ω hω Δh hΔh hmin r hr hc => ?_)
  have h := hω Δh hΔh hmin
  rw [lemmaB2_F (hk := hk) _ hn] at h
  have := (A.B1i_near P hP).2 r hr hc
  linarith

/-- `F(r) ≤ F̄(r)` when the energies are below the envelope and `m, w, β` agree. -/
lemma F_le_of_energy_le (A B : AllocProblem ι) (hm : A.m = B.m) (hw : A.w = B.w) (hβ : A.β = B.β)
    (he : ∀ ℓ i, A.e ℓ i ≤ B.e ℓ i) (r : ι → ℕ) : A.F r ≤ B.F r := by
  simp only [AllocProblem.F, AllocProblem.cost, AllocProblem.tail, hm, hw, hβ]
  gcongr with ℓ _ i _
  exact he ℓ i

/-- **Theorem B1(iii), upper bound, risk form, conditional on `ℰ₀`.** Let `E` be the envelope
with the model's `m_ℓ, w_ℓ, β`, and `Δ*` in its class: `σᵢ(Δ*_ℓ R_ℓ) ≤ C_ℓ (i+1)^{−α_ℓ}`.
If every `ρ_ℓ ≥ 1`, then with probability at least `1 − δ` over the noise every minimizer at the
envelope ranks `r^E` satisfies, for every `r^P ∈ ℛ_P`,
`R(Δ̂_{r^E}) ≤ 12(∑_ℓ T̄_ℓ(r^P_ℓ) + K_α U₀ + v̄_rej) + c₂σ² log(1/δ)/n`. -/
theorem B1iii_upper_risk [Nonempty ι] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (E : Envelope ι) (hEm : ∀ ℓ, E.m ℓ = min (Fintype.card (d ℓ)) (Fintype.card κ))
    (hEw : ∀ ℓ, E.w ℓ = Fintype.card (d ℓ) + Fintype.card κ)
    (hEβ : E.β = 256 * σ ^ 2 / Fintype.card s)
    (hA : ∀ ℓ (i : ℕ), msv (blk Δs ℓ * R ℓ) i ≤ E.C ℓ * ((i : ℝ) + 1) ^ (-E.α ℓ))
    (h1 : ∀ ℓ, 1 ≤ E.rhoL ℓ) {P : ℝ} (hP : 0 ≤ P) (hk' : 0 < Fintype.card κ) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
      (∀ ℓ, (blk Δh ℓ).rank ≤ E.rE P ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ E.rE P ℓ) →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      ∀ rP, E.toProblem.Feasible rP → E.toProblem.cost rP ≤ P →
        wSq (Δh - Δs) (blockDiagonal' S) ≤
          12 * (∑ ℓ, E.toProblem.tail ℓ (rP ℓ) +
            256 * (2 + univ.sup' univ_nonempty (fun ℓ => 1 / (2 * E.α ℓ - 1))) * E.U0 +
            E.toProblem.vRej P) +
          3072 * σ ^ 2 * Real.log (1 / δ) / Fintype.card s} := by
  set A := matProblem κ d Δs R σ (Fintype.card s) hk'
  refine (lemmaB2_uncond μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδ1 (E.rE P)).trans
    (measure_mono fun ω hω Δh hΔh hmin rP hrP hcP => ?_)
  have h := hω Δh hΔh hmin
  rw [lemmaB2_F (hk := hk') _ hn] at h
  have hle : A.F (E.rE P) ≤ E.toProblem.F (E.rE P) := by
    refine F_le_of_energy_le A E.toProblem (funext fun ℓ => (hEm ℓ).symm)
      (funext fun ℓ => (hEw ℓ).symm) hEβ.symm (fun ℓ i => ?_) _
    change msv (blk Δs ℓ * R ℓ) i ^ 2 ≤ E.energy ℓ i
    have h0 : 0 ≤ msv (blk Δs ℓ * R ℓ) i := sv_nonneg _ _
    calc msv (blk Δs ℓ * R ℓ) i ^ 2 ≤ (E.C ℓ * ((i : ℝ) + 1) ^ (-E.α ℓ)) ^ 2 :=
          pow_le_pow_left₀ h0 (hA ℓ i) 2
      _ = E.energy ℓ i := by
          rw [Envelope.energy, mul_pow, ← Real.rpow_natCast (((i : ℝ) + 1) ^ _),
            ← Real.rpow_mul (by positivity)]
          norm_num [mul_comm]
  have := E.B1iii_upper_max hP h1 rP hrP hcP
  linarith

/-- **Theorem B1(iii), upper bound, risk form, uniform over the class (coupled noise).** On one
noise event of probability at least `1 − δ`, for *every* `Δ*` in the envelope class
(`σᵢ(Δ*_ℓ R_ℓ) ≤ C_ℓ (i+1)^{−α_ℓ}`), with observations `Y = XΔ*ᵀ + σE₀` built from the same
noise, every minimizer at the envelope ranks `r^E` satisfies, for every `r^P ∈ ℛ_P`,
`R(Δ̂_{r^E}) ≤ 12(∑_ℓ T̄_ℓ(r^P_ℓ) + K_α U₀ + v̄_rej) + c₂σ² log(1/δ)/n`.
The ranks `r^E` depend only on the envelope, so `lemmaB2_bad_unif_uncond` applies at once (C6). -/
theorem B1iii_upper_risk_unif [Nonempty ι] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (E : Envelope ι) (hEm : ∀ ℓ, E.m ℓ = min (Fintype.card (d ℓ)) (Fintype.card κ))
    (hEw : ∀ ℓ, E.w ℓ = Fintype.card (d ℓ) + Fintype.card κ)
    (hEβ : E.β = 256 * σ ^ 2 / Fintype.card s)
    (h1 : ∀ ℓ, 1 ≤ E.rhoL ℓ) {P : ℝ} (hP : 0 ≤ P) (hk' : 0 < Fintype.card κ) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δs : Matrix κ (Σ ℓ, d ℓ) ℝ,
      (∀ ℓ (i : ℕ), msv (blk Δs ℓ * R ℓ) i ≤ E.C ℓ * ((i : ℝ) + 1) ^ (-E.α ℓ)) →
      ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
      (∀ ℓ, (blk Δh ℓ).rank ≤ E.rE P ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ E.rE P ℓ) →
        empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      ∀ rP, E.toProblem.Feasible rP → E.toProblem.cost rP ≤ P →
        wSq (Δh - Δs) (blockDiagonal' S) ≤
          12 * (∑ ℓ, E.toProblem.tail ℓ (rP ℓ) +
            256 * (2 + univ.sup' univ_nonempty (fun ℓ => 1 / (2 * E.α ℓ - 1))) * E.U0 +
            E.toProblem.vRej P) +
          3072 * σ ^ 2 * Real.log (1 / δ) / Fintype.card s} := by
  obtain ⟨bad, hbad, hgood⟩ :=
    lemmaB2_bad_unif_uncond μ X hR hdet hn hS₁ hS₂ hσ E₀ hE₀ hδ hδ1 (E.rE P)
  refine one_sub_le_of_compl μ (fun ω hω Δs hA Δh hΔh hmin rP hrP hcP => ?_) hbad
  have h := hgood ω hω Δs Δh hΔh hmin
  set A := matProblem κ d Δs R σ (Fintype.card s) hk'
  rw [lemmaB2_F (hk := hk') _ hn] at h
  have hle : A.F (E.rE P) ≤ E.toProblem.F (E.rE P) := by
    refine F_le_of_energy_le A E.toProblem (funext fun ℓ => (hEm ℓ).symm)
      (funext fun ℓ => (hEw ℓ).symm) hEβ.symm (fun ℓ i => ?_) _
    change msv (blk Δs ℓ * R ℓ) i ^ 2 ≤ E.energy ℓ i
    have h0 : 0 ≤ msv (blk Δs ℓ * R ℓ) i := sv_nonneg _ _
    calc msv (blk Δs ℓ * R ℓ) i ^ 2 ≤ (E.C ℓ * ((i : ℝ) + 1) ^ (-E.α ℓ)) ^ 2 :=
          pow_le_pow_left₀ h0 (hA ℓ i) 2
      _ = E.energy ℓ i := by
          rw [Envelope.energy, mul_pow, ← Real.rpow_natCast (((i : ℝ) + 1) ^ _),
            ← Real.rpow_mul (by positivity)]
          norm_num [mul_comm]
  have := E.B1iii_upper_max hP h1 rP hrP hcP
  linarith

end LoraRank
