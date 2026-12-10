import LoraRank.PartB.PilotAlgebra
import LoraRank.Prob.B4Step4
import LoraRank.Prob.B1Risk

/-!
# Proposition B4: Step 1 and items 1–2, conditional on the design

Fix `X` on `ℰ₀`. Noise `E = σE₀`, response `Z = XΔ*ᵀ + E`.

* `B4_step1_bad` / `B4_step1` (from `GaussianOpNormBound`): with probability at least `1 − δ`,
  for every layer, `η_ℓ² = ‖(Δ̂^OLS_ℓ − Δ*_ℓ)Σ̂_ℓ^{1/2}‖_op² ≤ 27σ²w_ℓ/n`. Proof: `N_ℓ = EᵀY_ℓ`
  (`pilotN_eq`), `Y_ℓ = Q_ℓQ_ℓᵀY_ℓ` with `Q_ℓ` orthonormal, `Q_ℓᵀE₀` is standard Gaussian
  (`d_ℓ × k`), `‖Y_ℓ‖² ≤ 3/n` (`msv_pilotY_le`), and a union bound over the `L` layers at
  `t = √(2 log(L/δ))`.
* `B4_cond` (from `GaussianOpNormBound`; `LowRankNet` is discharged): with probability at least
  `1 − 3.1δ` over the noise, (1) `F(r̂) ≤ 4 F(r)` for every admissible `r`, and (2) every
  block-rank-`r̂` minimizer has `R(Δ̂_{r̂}) ≤ 96 F(r) + c₂σ² log(1/δ)/n` for every admissible `r`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Matrix ENNReal MatrixOrder

namespace LoraRank

/-- `σ₀(AB) ≤ σ₀(A) σ₀(B)`. -/
lemma msv_mul_le {m n p : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) : msv (A * B) 0 ≤ msv A 0 * msv B 0 := by
  have := sv_comp_le_right (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) (sv_nonneg _ 0)
    (norm_apply_le_sv_zero _) 0
  simpa [msv, Matrix.toLpLin_mul] using this

/-- A matrix with orthonormal columns has `σ₀ ≤ 1`. -/
lemma msv_le_one_of_orthonormal {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    {Q : Matrix m n ℝ} (hQ : Qᵀ * Q = 1) : msv Q 0 ≤ 1 := by
  refine msv_zero_le_of_quad Q zero_le_one fun v => ?_
  rw [← dot_transpose_mul_mulVec, hQ, one_mulVec, one_pow, one_mul]

/-- `σ₀(EᵀY) ≤ σ₀(QᵀE) σ₀(Y)` when `QᵀQ = I` and `QQᵀY = Y`. -/
lemma msv_noise_le {s k p : Type} [Fintype s] [Fintype k] [Fintype p] [DecidableEq s]
    [DecidableEq k] [DecidableEq p] (E : Matrix s k ℝ) {Y Q : Matrix s p ℝ}
    (hQ1 : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ * Y = Y) : msv (Eᵀ * Y) 0 ≤ msv (Qᵀ * E) 0 * msv Y 0 := by
  have h : Eᵀ * Y = (Qᵀ * E)ᵀ * (Qᵀ * Y) := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ2]
  rw [h]
  refine (msv_mul_le _ _).trans ?_
  rw [msv_transpose]
  refine mul_le_mul_of_nonneg_left ?_ (sv_nonneg _ _)
  refine (msv_mul_le _ _).trans ?_
  rw [msv_transpose]
  calc msv Q 0 * msv Y 0 ≤ 1 * msv Y 0 :=
        mul_le_mul_of_nonneg_right (msv_le_one_of_orthonormal hQ1) (sv_nonneg _ _)
    _ = msv Y 0 := one_mul _

/-- `(p + q + t)² ≤ 3(p² + q² + t²)`. -/
lemma add_three_sq_le (p q t : ℝ) : (p + q + t) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + t ^ 2) := by
  nlinarith [sq_nonneg (p - q), sq_nonneg (q - t), sq_nonneg (p - t)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
  {d : ι → Type} [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)]
  {s : Type} [Fintype s] [DecidableEq s]

/-- On `ℰ₀`, `XᵀX` is invertible. -/
lemma isUnit_det_XtX {X : Matrix s (Σ ℓ, d ℓ) ℝ} {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef) :
    IsUnit (Xᵀ * X).det := by
  have hn' : (0 : ℝ) < Fintype.card s := Nat.cast_pos.2 hn
  have hS : (blockDiagonal' S).PosDef := by
    rw [← blockDiagonal'_mul_transpose hR]
    exact posDef_mul_transpose_self (isUnit_det_blockDiagonal' hdet)
  have hpd : (empCov X).PosDef := by
    have := (hS.smul (by norm_num : (0 : ℝ) < 1 / 2)).add_posSemidef hS₁
    rwa [add_sub_cancel] at this
  have := hpd.smul hn'
  rw [empCov, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul] at this
  exact isUnit_iff_ne_zero.2 this.det_pos.ne'

/-- **Proposition B4, Step 1, bad-set form** (from `GaussianOpNormBound`). Off a set of
measure at most `δ`, `‖EᵀY_ℓ‖_op² ≤ 27σ²w_ℓ/n` for every layer. -/
theorem B4_step1_bad (hGauss : Hyp.GaussianOpNormBound) [Nonempty ι]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : ∀ ℓ, Real.log (Fintype.card ι / δ) ≤ Fintype.card (d ℓ) + Fintype.card κ) :
    ∃ bad : Set Ω, μ bad ≤ ENNReal.ofReal δ ∧ ∀ ω ∉ bad, ∀ ℓ,
      msv ((σ • E₀ ω)ᵀ * pilotY X ℓ) 0 ^ 2 ≤
        27 * σ ^ 2 * (Fintype.card (d ℓ) + Fintype.card κ) / Fintype.card s := by
  classical
  set L : ℝ := (Fintype.card ι : ℝ)
  have hL : 1 ≤ L := by simp only [L]; exact_mod_cast Fintype.card_pos
  have hn' : (0 : ℝ) < Fintype.card s := Nat.cast_pos.2 hn
  have hX := isUnit_det_XtX hR hdet hn hS₁
  have hlog : 0 ≤ Real.log (L / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  set t := √(2 * Real.log (L / δ))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 2 * Real.log (L / δ) := Real.sq_sqrt (by linarith)
  have hexp : Real.exp (-t ^ 2 / 2) = δ / L := by
    rw [ht2, show -(2 * Real.log (L / δ)) / 2 = -Real.log (L / δ) by ring, Real.exp_neg,
      Real.exp_log (by positivity), inv_div]
  choose Q hQ1 hQ2 using fun ℓ =>
    exists_orthonormal_colspace (pilotY X ℓ) (pilotY_posDef hR hdet hX hS₁ hS₂ ℓ)
  set bad : ι → Set Ω := fun ℓ => {ω | √(Fintype.card (d ℓ) : ℝ) + √(Fintype.card κ : ℝ) + t <
    Hyp.sv0 ((Q ℓ)ᵀ * E₀ ω) 0}
  have hbad : ∀ ℓ, μ (bad ℓ) ≤ ENNReal.ofReal (δ / L) := fun ℓ => by
    have := hGauss.bound μ (fun ω => (Q ℓ)ᵀ * E₀ ω) (hasLaw_transpose_mul hE₀ (Q ℓ) (hQ1 ℓ)) t ht
    rwa [hexp] at this
  refine ⟨⋃ ℓ, bad ℓ, ?_, fun ω hω ℓ => ?_⟩
  · calc μ (⋃ ℓ, bad ℓ) ≤ ∑ ℓ, μ (bad ℓ) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ℓ : ι, ENNReal.ofReal (δ / L) := sum_le_sum fun ℓ _ => hbad ℓ
      _ = ENNReal.ofReal δ := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show ((Fintype.card ι : ℕ) : ℝ) = L from rfl]
          field_simp
  · have hg : Hyp.sv0 ((Q ℓ)ᵀ * E₀ ω) 0 ≤
        √(Fintype.card (d ℓ) : ℝ) + √(Fintype.card κ : ℝ) + t := by
      by_contra h
      exact hω (Set.mem_iUnion.2 ⟨ℓ, not_le.1 h⟩)
    have hY := msv_pilotY_le hR hn hX hS₁ hS₂ ℓ
    have hN := msv_noise_le (E₀ ω) (hQ1 ℓ) (hQ2 ℓ)
    rw [transpose_smul, Matrix.smul_mul, msv_smul_zero _ hσ.le]
    set g := √(Fintype.card (d ℓ) : ℝ) + √(Fintype.card κ : ℝ) + t
    have hg0 : 0 ≤ g := by positivity
    have h1 : msv ((E₀ ω)ᵀ * pilotY X ℓ) 0 ≤ g * √(3 / Fintype.card s) :=
      hN.trans (mul_le_mul hg hY (sv_nonneg _ _) hg0)
    have h2 : (σ * msv ((E₀ ω)ᵀ * pilotY X ℓ) 0) ^ 2 ≤ σ ^ 2 * (g ^ 2 * (3 / Fintype.card s)) := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sv_nonneg _ _) h1 2) (sq_nonneg σ)
      rw [mul_pow g, Real.sq_sqrt (by positivity)] at this
      rw [mul_pow]; exact this
    have hg2 : g ^ 2 ≤ 9 * (Fintype.card (d ℓ) + Fintype.card κ) := by
      have := add_three_sq_le (√(Fintype.card (d ℓ) : ℝ)) (√(Fintype.card κ : ℝ)) t
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ht2] at this
      have := hw ℓ
      linarith
    calc (σ * msv ((E₀ ω)ᵀ * pilotY X ℓ) 0) ^ 2 ≤ σ ^ 2 * (g ^ 2 * (3 / Fintype.card s)) := h2
      _ ≤ σ ^ 2 * (9 * (Fintype.card (d ℓ) + Fintype.card κ) * (3 / Fintype.card s)) := by
          gcongr
      _ = 27 * σ ^ 2 * (Fintype.card (d ℓ) + Fintype.card κ) / Fintype.card s := by ring

/-- **Proposition B4, Step 1** (paper form, from `GaussianOpNormBound`). On `ℰ₀`, with
probability at least `1 − δ` over the noise, for every layer
`η_ℓ² = ‖(Δ̂^OLS_ℓ − Δ*_ℓ)Σ̂_ℓ^{1/2}‖_op² ≤ 27σ²w_ℓ/n`. -/
theorem B4_step1 (hGauss : Hyp.GaussianOpNormBound) [Nonempty ι]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : ∀ ℓ, Real.log (Fintype.card ι / δ) ≤ Fintype.card (d ℓ) + Fintype.card κ) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ ℓ,
      msv (blk (ols X (X * Δsᵀ + σ • E₀ ω) - Δs) ℓ * CFC.sqrt (hatS X ℓ)) 0 ^ 2 ≤
        27 * σ ^ 2 * (Fintype.card (d ℓ) + Fintype.card κ) / Fintype.card s} := by
  obtain ⟨bad, hbad, hgood⟩ :=
    B4_step1_bad hGauss μ X hR hdet hn hS₁ hS₂ hσ E₀ hE₀ hδ hδ1 hw
  refine one_sub_le_of_compl μ (fun ω hω ℓ => ?_) hbad
  rw [pilotN_eq X (isUnit_det_XtX hR hdet hn hS₁)]
  exact hgood ω hω ℓ

section items

variable [LinearOrder ι]

/-- The pilot ranks `r̂_ℓ = #{i < m_ℓ : ŝ²_{ℓ,i} ≥ βw_ℓ}` for the response `Z`. -/
noncomputable def pilotRank (A : AllocProblem ι) (X : Matrix s (Σ ℓ, d ℓ) ℝ) (Z : Matrix s κ ℝ)
    (ℓ : ι) : ℕ :=
  ((range (A.m ℓ)).filter fun i => A.β * A.w ℓ ≤ msv (pilotM X Z ℓ) i ^ 2).card

/-- **Proposition B4, items 1–2, bad-set form, conditional on `ℰ₀`.** -/
theorem B4_cond_bad (hGauss : Hyp.GaussianOpNormBound) [Nonempty ι]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ)
    (hδe : δ ≤ Real.exp (-1))
    (hw : ∀ ℓ, Real.log (Fintype.card ι / δ) ≤ Fintype.card (d ℓ) + Fintype.card κ)
    (hk : 0 < Fintype.card κ) :
    ∃ bad : Set Ω, μ bad ≤ ENNReal.ofReal (3.1 * δ) ∧ ∀ ω ∉ bad,
      (∀ r, (matProblem κ d Δs R σ (Fintype.card s) hk).Feasible r →
        (matProblem κ d Δs R σ (Fintype.card s) hk).F
          (pilotRank (matProblem κ d Δs R σ (Fintype.card s) hk) X (X * Δsᵀ + σ • E₀ ω)) ≤
        4 * (matProblem κ d Δs R σ (Fintype.card s) hk).F r) ∧
      ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
        (∀ ℓ, (blk Δh ℓ).rank ≤ pilotRank (matProblem κ d Δs R σ (Fintype.card s) hk) X
          (X * Δsᵀ + σ • E₀ ω) ℓ) →
        (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤
            pilotRank (matProblem κ d Δs R σ (Fintype.card s) hk) X (X * Δsᵀ + σ • E₀ ω) ℓ) →
          empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
        ∀ r, (matProblem κ d Δs R σ (Fintype.card s) hk).Feasible r →
          wSq (Δh - Δs) (blockDiagonal' S) ≤
            96 * (matProblem κ d Δs R σ (Fintype.card s) hk).F r +
              3072 * σ ^ 2 * Real.log (1 / δ) / Fintype.card s := by
  set A := matProblem κ d Δs R σ (Fintype.card s) hk
  have hδ1 : δ ≤ 1 := hδe.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hn' : (0 : ℝ) < Fintype.card s := Nat.cast_pos.2 hn
  have hX := isUnit_det_XtX hR hdet hn hS₁
  obtain ⟨bad1, hb1, hg1⟩ := B4_step1_bad hGauss μ X hR hdet hn hS₁ hS₂ hσ E₀ hE₀ hδ hδ1 hw
  obtain ⟨bad4, hb4, hg4⟩ :=
    B4_step4_bad lowRankNet_holds μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδe hw A.m
  refine ⟨bad1 ∪ bad4, ?_, fun ω hω => ?_⟩
  · calc μ (bad1 ∪ bad4) ≤ μ bad1 + μ bad4 := measure_union_le _ _
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (2.1 * δ) := add_le_add hb1 hb4
      _ = ENNReal.ofReal (3.1 * δ) := by
          rw [← ENNReal.ofReal_add hδ.le (by positivity)]; ring_nf
  have hω1 : ω ∉ bad1 := fun h => hω (Or.inl h)
  have hω4 : ω ∉ bad4 := fun h => hω (Or.inr h)
  -- item 1, from the deterministic pilot rule
  have hβ : 0 < A.β := by change 0 < 256 * σ ^ 2 / Fintype.card s; positivity
  set Z := X * Δsᵀ + σ • E₀ ω
  set N : ∀ ℓ, Matrix κ (d ℓ) ℝ := fun ℓ => blk (ols X Z - Δs) ℓ * CFC.sqrt (hatS X ℓ)
  set G : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ := fun ℓ => (R ℓ)⁻¹ * CFC.sqrt (hatS X ℓ)
  have hη : ∀ ℓ, msv (N ℓ) 0 ^ 2 ≤ 27 / 256 * (A.β * A.w ℓ) := fun ℓ => by
    simp only [N, Z]
    rw [pilotN_eq X hX]
    refine (hg1 ω hω1 ℓ).trans (le_of_eq ?_)
    change _ = 27 / 256 * (256 * σ ^ 2 / Fintype.card s * (Fintype.card (d ℓ) + Fintype.card κ))
    field_simp
  have item1 := B4_item1 A (fun ℓ i => msv (blk Δs ℓ * R ℓ) i)
    (fun ℓ i => msv (pilotM X Z ℓ) i) (fun ℓ => msv (N ℓ) 0) hβ (fun ℓ i => rfl)
    (fun _ _ => sv_nonneg _ _) (fun _ _ => sv_nonneg _ _) (fun _ => sv_antitone _)
    (fun _ => sv_nonneg _ _) hη (fun ℓ i => by
      rw [pilotM_eq X Z Δs hdet ℓ]
      exact pilot_spectrum_sandwich _ (G ℓ) (N ℓ) (pilotG_quad hR hdet hS₁ hS₂ ℓ) i)
  obtain ⟨hfeas, hF⟩ := item1
  refine ⟨hF, fun Δh hΔh hmin r hr => ?_⟩
  -- item 2: Step 4 at `r̂`, then item 1
  set rhat := pilotRank A X Z
  have h4 := hg4 ω hω4 rhat hfeas Δh hΔh hmin
  have hT : ∀ ℓ, 0 ≤ mtailSq (blk Δs ℓ * R ℓ) (rhat ℓ) := fun ℓ => tailSq_nonneg _ _
  have hF24 : 12 * ∑ ℓ, mtailSq (blk Δs ℓ * R ℓ) (rhat ℓ) +
      3072 * σ ^ 2 * (2 * wcount κ d rhat + Real.log (1 / δ)) / Fintype.card s ≤
      24 * A.F rhat + 3072 * σ ^ 2 * Real.log (1 / δ) / Fintype.card s := by
    have hF' : A.F rhat = ∑ ℓ, mtailSq (blk Δs ℓ * R ℓ) (rhat ℓ) +
        256 * σ ^ 2 / Fintype.card s * wcount κ d rhat := by
      simp only [A, AllocProblem.F, matProblem_cost, matProblem_tail]; rfl
    rw [hF']
    have : 0 ≤ ∑ ℓ, mtailSq (blk Δs ℓ * R ℓ) (rhat ℓ) := sum_nonneg fun ℓ _ => hT ℓ
    have e : 3072 * σ ^ 2 * (2 * wcount κ d rhat + Real.log (1 / δ)) / Fintype.card s =
        24 * (256 * σ ^ 2 / Fintype.card s * wcount κ d rhat) +
          3072 * σ ^ 2 * Real.log (1 / δ) / Fintype.card s := by
      field_simp; ring
    rw [e]; linarith
  have h1 : A.F rhat ≤ 4 * A.F r := hF r hr
  linarith

/-- **Proposition B4, items 1–2, conditional on `ℰ₀`** (from `GaussianOpNormBound`). With
probability at least `1 − 3.1δ` over the noise: (1) `F(r̂) ≤ 4 F(r)` and (2) every block-rank-`r̂`
minimizer has `R(Δ̂_{r̂}) ≤ 96 F(r) + c₂σ² log(1/δ)/n`, for every admissible `r`. -/
theorem B4_cond (hGauss : Hyp.GaussianOpNormBound) [Nonempty ι]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s (Σ ℓ, d ℓ) ℝ) {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s κ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ) {δ : ℝ} (hδ : 0 < δ)
    (hδe : δ ≤ Real.exp (-1))
    (hw : ∀ ℓ, Real.log (Fintype.card ι / δ) ≤ Fintype.card (d ℓ) + Fintype.card κ)
    (hk : 0 < Fintype.card κ) :
    1 - ENNReal.ofReal (3.1 * δ) ≤ μ {ω |
      (∀ r, (matProblem κ d Δs R σ (Fintype.card s) hk).Feasible r →
        (matProblem κ d Δs R σ (Fintype.card s) hk).F
          (pilotRank (matProblem κ d Δs R σ (Fintype.card s) hk) X (X * Δsᵀ + σ • E₀ ω)) ≤
        4 * (matProblem κ d Δs R σ (Fintype.card s) hk).F r) ∧
      ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
        (∀ ℓ, (blk Δh ℓ).rank ≤ pilotRank (matProblem κ d Δs R σ (Fintype.card s) hk) X
          (X * Δsᵀ + σ • E₀ ω) ℓ) →
        (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤
            pilotRank (matProblem κ d Δs R σ (Fintype.card s) hk) X (X * Δsᵀ + σ • E₀ ω) ℓ) →
          empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
        ∀ r, (matProblem κ d Δs R σ (Fintype.card s) hk).Feasible r →
          wSq (Δh - Δs) (blockDiagonal' S) ≤
            96 * (matProblem κ d Δs R σ (Fintype.card s) hk).F r +
              3072 * σ ^ 2 * Real.log (1 / δ) / Fintype.card s} := by
  obtain ⟨bad, hbad, hgood⟩ :=
    B4_cond_bad hGauss μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδe hw hk
  exact one_sub_le_of_compl μ hgood hbad

end items

end LoraRank
