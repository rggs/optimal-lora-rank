import LoraRank.Prob.LemmaB2Det
import LoraRank.Prob.Lemma2
import LoraRank.Prob.GaussianMax

/-!
# Lemma B.2 (oracle inequality for block ranks), from `LowRankNet`

On `ℰ₀` (`½Σ ≼ Σ̂ ≼ (3/2)Σ`, `Σ = diag(Σ_ℓ)`), for every block-rank vector `r`, with probability
at least `1 − δ` over the noise `E = σE₀`, every block-rank-`r` empirical risk minimizer satisfies

  `R(Δ̂_r) ≤ 12 ∑_ℓ T_ℓ(r_ℓ) + c₂ σ² (|r|_w + log(1/δ)) / n`,   `c₂ = 3072`,

with `|r|_w = ∑_ℓ r_ℓ w_ℓ`, `w_ℓ = d_ℓ + k`.

* `log_net_card_le`: Step 4's count `log|𝒩| ≤ (4 log 144 + log 48)|r|_w ≤ 24|r|_w` for the
  `1/8`-net of `𝒯(2r)`.
* `lemmaB2`: the lemma. The Gaussian maximum is `gaussianMaxBound_holds` (discharged).
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Matrix ENNReal NNReal MatrixOrder

namespace LoraRank

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
  {d : ι → Type} [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)]
  {s : Type} [Fintype s] [DecidableEq s]

variable (κ d) in
/-- `|r|_w = ∑_ℓ r_ℓ (d_ℓ + k)`. -/
def wcount (r : ι → ℕ) : ℝ := ∑ ℓ, (r ℓ : ℝ) * (Fintype.card (d ℓ) + Fintype.card κ)

/-- `log 48 + 4 log 144 ≤ 24`. -/
lemma log48_add_four_log144_le : Real.log 48 + 4 * Real.log 144 ≤ 24 := by
  have h1 : (48 : ℝ) * 144 ^ 4 ≤ Real.exp 24 := by
    have := Real.exp_one_gt_d9
    calc (48 : ℝ) * 144 ^ 4 ≤ 2.7182818283 ^ 24 := by norm_num
      _ ≤ Real.exp 1 ^ 24 := pow_le_pow_left₀ (by norm_num) this.le 24
      _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := (Real.log_le_iff_le_exp (by norm_num)).2 h1
  rwa [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h2

/-- **Step 4 count.** For the `1/8`-net of `𝒯(2r)` from Lemma B.N,
`log|𝒩| ≤ (4 log 144 + log 48)|r|_w ≤ 24 |r|_w`. -/
lemma log_net_card_le (r : ι → ℕ) {c : ℕ} (hc : 1 ≤ c)
    (hcard : (c : ℝ) ≤ (6 / (1 / 8 : ℝ)) ^ (activeSet κ d (fun ℓ => 2 * r ℓ)).card *
      ∏ ℓ ∈ activeSet κ d (fun ℓ => 2 * r ℓ),
        (18 / (1 / 8 : ℝ)) ^ ((Fintype.card κ + Fintype.card (d ℓ) + 1) * (2 * r ℓ))) :
    Real.log c ≤ 24 * wcount κ d r := by
  set A := activeSet κ d (fun ℓ => 2 * r ℓ)
  have hA : ∀ ℓ ∈ A, 1 ≤ r ℓ ∧ 1 ≤ Fintype.card κ ∧ 1 ≤ Fintype.card (d ℓ) := fun ℓ hℓ => by
    simp only [A, activeSet, mem_filter, mem_univ, true_and] at hℓ
    omega
  set wA : ℝ := ∑ ℓ ∈ A, (r ℓ : ℝ) * (Fintype.card (d ℓ) + Fintype.card κ)
  have hwA : wA ≤ wcount κ d r :=
    Finset.sum_le_univ_sum_of_nonneg fun ℓ => by positivity
  have hcardA : (A.card : ℝ) ≤ wA := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    obtain ⟨h1, h2, h3⟩ := hA ℓ hℓ
    have : (1 : ℝ) ≤ r ℓ := by exact_mod_cast h1
    have : (1 : ℝ) ≤ Fintype.card (d ℓ) := by exact_mod_cast h3
    push_cast; nlinarith
  have hexp : ∀ ℓ ∈ A, (((Fintype.card κ + Fintype.card (d ℓ) + 1) * (2 * r ℓ) : ℕ) : ℝ) ≤
      4 * ((r ℓ : ℝ) * (Fintype.card (d ℓ) + Fintype.card κ)) := fun ℓ hℓ => by
    obtain ⟨h1, h2, h3⟩ := hA ℓ hℓ
    have : (1 : ℝ) ≤ r ℓ := by exact_mod_cast h1
    have : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
    have : (1 : ℝ) ≤ Fintype.card (d ℓ) := by exact_mod_cast h3
    push_cast; nlinarith
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have hlog48 : 0 ≤ Real.log 48 := Real.log_nonneg (by norm_num)
  have hlog144 : 0 ≤ Real.log 144 := Real.log_nonneg (by norm_num)
  have h1 : Real.log c ≤ A.card * Real.log 48 +
      ∑ ℓ ∈ A, (((Fintype.card κ + Fintype.card (d ℓ) + 1) * (2 * r ℓ) : ℕ) : ℝ) *
        Real.log 144 := by
    have h := Real.log_le_log hcpos hcard
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun _ _ => by positivity),
      Real.log_pow, Real.log_prod (fun _ _ => by positivity)] at h
    simp only [Real.log_pow] at h
    norm_num at h ⊢
    exact h
  calc Real.log c ≤ A.card * Real.log 48 +
        ∑ ℓ ∈ A, (((Fintype.card κ + Fintype.card (d ℓ) + 1) * (2 * r ℓ) : ℕ) : ℝ) *
          Real.log 144 := h1
    _ ≤ wA * Real.log 48 + ∑ ℓ ∈ A, 4 * ((r ℓ : ℝ) * (Fintype.card (d ℓ) + Fintype.card κ)) *
          Real.log 144 := by
        gcongr with ℓ hℓ
        exact hexp ℓ hℓ
    _ = (Real.log 48 + 4 * Real.log 144) * wA := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ 24 * wA := by
        have : 0 ≤ wA := Finset.sum_nonneg fun ℓ _ => by positivity
        exact mul_le_mul_of_nonneg_right log48_add_four_log144_le this
    _ ≤ 24 * wcount κ d r := by gcongr

/-- `⟨(σE)ᵀM, V⟩_F = ⟨E, σ MVᵀ⟩_F`. -/
lemma frobInner_smul_transpose_mul {p q r : Type} [Fintype p] [Fintype q] [Fintype r]
    (σ : ℝ) (E : Matrix p q ℝ) (M : Matrix p r ℝ) (V : Matrix q r ℝ) :
    frobInner ((σ • E)ᵀ * M) V = frobInner E (σ • (M * Vᵀ)) := by
  rw [frobInner_transpose_mul_left]
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Lemma B.2, bad-event form, uniform in `Δ*`.** The bad set of `lemmaB2_bad` is built from
the design, the noise and the net only, so one set of probability at most `δ` serves every
target `Δ*` at once (the observations `Y = XΔ*ᵀ + σE₀` share the noise; C6). -/
theorem lemmaB2_bad_unif (hNet : Hyp.LowRankNet)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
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
        3072 * σ ^ 2 * (wcount κ d r + Real.log (1 / δ)) / Fintype.card s := by
  classical
  set n : ℝ := (Fintype.card s : ℝ) with hn_def
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Rb := blockDiagonal' R
  have hBD : Rb * Rbᵀ = blockDiagonal' S := blockDiagonal'_mul_transpose hR
  have hRb : IsUnit Rb.det := isUnit_det_blockDiagonal' hdet
  -- Lemma B.N at `ε = 1/8` for `𝒯(2r)`
  obtain ⟨N, hNsub, hNapprox, hNcard⟩ :=
    lemmaBN_card (κ := κ) (d := d) hNet (fun ℓ => 2 * r ℓ) (ε := 1 / 8) (by norm_num)
      (by norm_num)
  have hNne : 1 ≤ N.card := by
    obtain ⟨V', hV', -⟩ := hNapprox _ (zero_mem_blockSet (κ := κ) (d := d) _)
    exact Finset.card_pos.2 ⟨V', hV'⟩
  have hlogN : Real.log N.card ≤ 24 * wcount κ d r := log_net_card_le r hNne hNcard
  have hNpos : (0 : ℝ) < N.card := by exact_mod_cast hNne
  have hlogN0 : 0 ≤ Real.log N.card := Real.log_nonneg (by exact_mod_cast hNne)
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  -- the Gaussian process on the net
  let B : N → Matrix s κ ℝ := fun j => σ • (X * (Rbᵀ)⁻¹ * (stack j.1)ᵀ)
  let Y : N → Ω → ℝ := fun j ω => frobInner (E₀ ω) (B j)
  have hY : ∀ ω (j : N), Y j ω = frobInner (whiteNoise X R (σ • E₀ ω)) (stack j.1) :=
    fun ω j => by
      simp only [Y, B, whiteNoise]
      rw [show (σ • E₀ ω)ᵀ * X * (Rbᵀ)⁻¹ = (σ • E₀ ω)ᵀ * (X * (Rbᵀ)⁻¹) from
        Matrix.mul_assoc _ _ _, frobInner_smul_transpose_mul]
  set v : ℝ := 3 / 2 * σ ^ 2 * n
  have hvpos : 0 < v := by positivity
  have hvar : ∀ j : N, frobSq (B j) ≤ v := fun j => by
    have hVn : frobSq (stack j.1) ≤ 1 := by rw [frobSq_stack]; exact (hNsub _ j.2).2
    have ht : X * (Rbᵀ)⁻¹ * (stack j.1)ᵀ = X * (stack j.1 * Rb⁻¹)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
    have h1 : frobSq (X * (stack j.1 * Rb⁻¹)ᵀ) ≤ 3 / 2 * n := by
      rw [frobSq_mul_transpose X _ hn]
      have h2 := (wSq_sandwich (stack j.1 * Rb⁻¹) hS₁ hS₂).2
      rw [wSq_eq_frobSq _ hBD, Matrix.mul_assoc, nonsing_inv_mul _ hRb, Matrix.mul_one] at h2
      nlinarith
    simp only [B]
    rw [frobSq_smul, ht]
    calc σ ^ 2 * frobSq (X * (stack j.1 * Rb⁻¹)ᵀ) ≤ σ ^ 2 * (3 / 2 * n) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg σ)
      _ = v := by ring
  have hlaw : ∀ j : N, ∃ vj : ℝ≥0, vj ≤ v.toNNReal ∧ HasLaw (Y j) (gaussianReal 0 vj) μ :=
    fun j => ⟨(frobSq (B j)).toNNReal, Real.toNNReal_le_toNNReal (hvar j),
      hasLaw_frobInner hE₀ (B j)⟩
  set Lg := Real.log N.card + Real.log (1 / δ)
  set u := √(2 * v * Lg)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 2 * v * Lg := Real.sq_sqrt (by positivity)
  have hbad := gaussianMaxBound_holds.bound μ Y v.toNNReal hlaw u hu
  have hδeq : (Fintype.card N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * v.toNNReal))) =
      ENNReal.ofReal δ := by
    rw [Real.coe_toNNReal _ hvpos.le, hu2,
      show -(2 * v * Lg) / (2 * v) = -Lg by field_simp, Real.exp_neg, Real.exp_add,
      Real.exp_log hNpos, Real.exp_log (by positivity), Fintype.card_coe,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hδeq] at hbad
  refine ⟨_, hbad, fun ω hω => ?_⟩
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hω
  intro Δs Δh hΔh hmin
  -- on the good event: `⟨H, V'⟩ < u` on the net, hence `⟨H, V⟩ ≤ (4/3)u` on `𝒯(2r)`
  have hM : ∀ V' ∈ N, frobInner (whiteNoise X R (σ • E₀ ω)) (stack V') ≤ u := fun V' hV' => by
    rw [← hY ω ⟨V', hV'⟩]; exact (hω ⟨V', hV'⟩).le
  have hset := net_to_set (whiteNoise X R (σ • E₀ ω)) r N hNsub
    (fun V hV => by simpa using hNapprox V hV) hM
  obtain ⟨hΔr, hT⟩ := lemmaB1_attained Δs hR hdet r
  set Δr := stack fun ℓ =>
    Matrix.toEuclideanLin.symm (trunc (Matrix.toEuclideanLin (blk Δs ℓ * R ℓ)) (r ℓ)) * (R ℓ)⁻¹
  have hdetB := lemmaB2_det X (σ • E₀ ω) hR hdet hn r hΔh hΔr (hmin Δr hΔr)
    (φ := 4 / 3 * u) (by positivity) hset hS₁ hS₂
  rw [hT] at hdetB
  -- `24 φ²/n² = 128 σ² Lg / n ≤ 3072 σ² (|r|_w + log(1/δ))/n`
  have hfin : 24 * (4 / 3 * u) ^ 2 / n ^ 2 ≤
      3072 * σ ^ 2 * (wcount κ d r + Real.log (1 / δ)) / n := by
    have e1 : 24 * (4 / 3 * u) ^ 2 / n ^ 2 = 128 * σ ^ 2 * Lg / n := by
      rw [mul_pow, hu2]; simp only [v]; field_simp; ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ hnpos.le
    have : Lg ≤ 24 * wcount κ d r + Real.log (1 / δ) := by simp only [Lg]; linarith
    nlinarith [sq_nonneg σ, mul_nonneg (sq_nonneg σ) hlogδ]
  linarith

/-- *Superseded by `lemmaB2_bad_uncond`, which drops `Hyp.LowRankNet`
(discharged by `lowRankNet_holds`); kept unchanged, as the form proved from the hypothesis.*

**Lemma B.2, bad-event form.** There is a set of noise outcomes of probability at most `δ`
outside of which every block-rank-`r` empirical risk minimizer satisfies the oracle inequality.
(This form is what the union bound of Proposition B4, Step 4 needs.) -/
theorem lemmaB2_bad (hNet : Hyp.LowRankNet)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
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
        3072 * σ ^ 2 * (wcount κ d r + Real.log (1 / δ)) / Fintype.card s := by
  obtain ⟨bad, hbad, hgood⟩ := lemmaB2_bad_unif hNet μ X hR hdet hn hS₁ hS₂ hσ E₀ hE₀ hδ hδ1 r
  exact ⟨bad, hbad, fun ω hω => hgood ω hω Δs⟩

/-- *Superseded by `lemmaB2_uncond`, which drops `Hyp.LowRankNet`
(discharged by `lowRankNet_holds`); kept unchanged, as the form proved from the hypothesis.*

**Lemma B.2 (oracle inequality).** On `ℰ₀`, for every block-rank vector `r`, with
probability at least `1 − δ` over the noise, every block-rank-`r` empirical risk minimizer
satisfies `R(Δ̂_r) ≤ 12 ∑_ℓ T_ℓ(r_ℓ) + 3072 σ² (|r|_w + log(1/δ))/n`. -/
theorem lemmaB2 (hNet : Hyp.LowRankNet)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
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
        3072 * σ ^ 2 * (wcount κ d r + Real.log (1 / δ)) / Fintype.card s} := by
  obtain ⟨bad, hbad, hgood⟩ := lemmaB2_bad hNet μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδ1 r
  exact one_sub_le_of_compl μ hgood hbad

/-- *Superseded by `lemmaB2_sqrt_uncond`, which drops `Hyp.LowRankNet`
(discharged by `lowRankNet_holds`); kept unchanged, as the form proved from the hypothesis.*

**Lemma B.2 with `R_ℓ = Σ_ℓ^{1/2}`** (the paper's form). -/
theorem lemmaB2_sqrt (hNet : Hyp.LowRankNet)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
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
  lemmaB2 hNet μ X (fun ℓ => sqrt_mul_transpose_sqrt (hS ℓ).posSemidef)
    (fun ℓ => isUnit_det_sqrt (hS ℓ)) hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδ1 r

end LoraRank
