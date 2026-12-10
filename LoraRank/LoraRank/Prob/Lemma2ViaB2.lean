import LoraRank.Prob.Unconditional

/-!
# Lemma 2 as the `L = 1` case of Lemma B.2 (no hypotheses)

`lemmaB2_uncond` with one block gives Lemma 2 with `c₂ = 3072` in place of the sharp `72`:
on `ℰ₀`, with probability at least `1 − δ` over the noise, every rank-`≤ r` minimizer satisfies

  `R(Δ̂_r) ≤ 12 T(r) + 3072 σ² (r (d₁ + d₂) + log(1/δ)) / n`

(`lemma2_viaB2`), hence `R(Δ̂_r) ≤ 12 T(r) + 3072 σ² r D_δ / n` for `r ≥ 1`
(`lemma2_viaB2_Ddelta`). Unlike `lemma2`, neither uses `Hyp.GaussianOpNormBound`.

The single-layer matrices are moved to the one-block layout by the column reindexing
`(Σ _ : Unit, d₁) ≃ d₁` (`oneBlk`).
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Matrix ENNReal MatrixOrder

namespace LoraRank

variable {s d₁ d₂ : Type} [Fintype s] [Fintype d₁] [Fintype d₂]
  [DecidableEq s] [DecidableEq d₁] [DecidableEq d₂]

/-- The column reindexing `(Σ _ : Unit, d₁) ≃ d₁`. -/
def unitSigmaEquiv (d₁ : Type) : (Σ _ : Unit, d₁) ≃ d₁ where
  toFun p := p.2
  invFun j := ⟨(), j⟩
  left_inv := fun ⟨(), _⟩ => rfl
  right_inv := fun _ => rfl

/-- A single-layer matrix in the one-block layout `[A]`. -/
def oneBlk {m : Type} (A : Matrix m d₁ ℝ) : Matrix m (Σ _ : Unit, d₁) ℝ :=
  A.submatrix id (unitSigmaEquiv d₁)

@[simp] lemma blk_oneBlk {m : Type} (A : Matrix m d₁ ℝ) : blk (oneBlk A) () = A := rfl

lemma oneBlk_blk {m : Type} (Δ : Matrix m (Σ _ : Unit, d₁) ℝ) : oneBlk (blk Δ ()) = Δ := by
  ext i ⟨⟨⟩, j⟩; rfl

lemma oneBlk_sub {m : Type} (A B : Matrix m d₁ ℝ) : oneBlk A - oneBlk B = oneBlk (A - B) := rfl

/-- `[A][B]ᵀ = ABᵀ`. -/
lemma oneBlk_mul_transpose {m p : Type} [Fintype m] [Fintype p] (A : Matrix m d₁ ℝ)
    (B : Matrix p d₁ ℝ) : oneBlk A * (oneBlk B)ᵀ = A * Bᵀ := by
  rw [oneBlk, oneBlk, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]

/-- `blockDiagonal'` of one block is that block, reindexed. -/
lemma blockDiagonal'_unit (S : Matrix d₁ d₁ ℝ) :
    blockDiagonal' (fun _ : Unit => S) = S.submatrix (unitSigmaEquiv d₁) (unitSigmaEquiv d₁) := by
  ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩; simp [blockDiagonal'_apply, unitSigmaEquiv]

lemma empCov_oneBlk (X : Matrix s d₁ ℝ) :
    empCov (oneBlk X) = (empCov X).submatrix (unitSigmaEquiv d₁) (unitSigmaEquiv d₁) := by
  rw [empCov, empCov, oneBlk, transpose_submatrix,
    show (unitSigmaEquiv d₁ : _ → d₁) = unitSigmaEquiv d₁ from rfl]
  rw [show Xᵀ.submatrix (unitSigmaEquiv d₁) id * X.submatrix id (unitSigmaEquiv d₁) =
    (Xᵀ * X).submatrix (unitSigmaEquiv d₁) (unitSigmaEquiv d₁) from
      submatrix_mul_equiv Xᵀ X _ (Equiv.refl s) _]
  rfl

/-- `‖[A]‖²_{diag(S)} = ‖A‖²_S`. -/
lemma wSq_oneBlk {m : Type} [Fintype m] (A : Matrix m d₁ ℝ) (S : Matrix d₁ d₁ ℝ) :
    wSq (oneBlk A) (blockDiagonal' fun _ : Unit => S) = wSq A S := by
  rw [wSq, wSq, blockDiagonal'_unit, oneBlk, transpose_submatrix,
    submatrix_mul_equiv A S id (unitSigmaEquiv d₁) (unitSigmaEquiv d₁),
    submatrix_mul_equiv (A * S) Aᵀ id (unitSigmaEquiv d₁) id, submatrix_id_id]

lemma empLoss_oneBlk (X : Matrix s d₁ ℝ) (Δs : Matrix d₂ d₁ ℝ) (E : Matrix s d₂ ℝ)
    (Δ : Matrix d₂ d₁ ℝ) : empLoss (oneBlk X) (oneBlk Δs) E (oneBlk Δ) = empLoss X Δs E Δ := by
  rw [empLoss, empLoss, oneBlk_mul_transpose, oneBlk_mul_transpose]

/-- The design condition `½Σ ≼ Σ̂ ≼ (3/2)Σ` transfers to the one-block layout. -/
lemma oneBlk_design {X : Matrix s d₁ ℝ} {S : Matrix d₁ d₁ ℝ} {c : ℝ}
    (h : (empCov X - c • S).PosSemidef) :
    (empCov (oneBlk X) - c • blockDiagonal' fun _ : Unit => S).PosSemidef := by
  rw [empCov_oneBlk, blockDiagonal'_unit]
  exact (posSemidef_submatrix_equiv (M := empCov X - c • S) _).2 h

lemma oneBlk_design' {X : Matrix s d₁ ℝ} {S : Matrix d₁ d₁ ℝ} {c : ℝ}
    (h : (c • S - empCov X).PosSemidef) :
    (c • (blockDiagonal' fun _ : Unit => S) - empCov (oneBlk X)).PosSemidef := by
  rw [empCov_oneBlk, blockDiagonal'_unit]
  exact (posSemidef_submatrix_equiv (M := c • S - empCov X) _).2 h

/-- **Lemma 2 via Lemma B.2 (`L = 1`), no hypotheses.** On `ℰ₀`, with probability at least
`1 − δ` over the noise, every rank-`≤ r` minimizer satisfies
`R(Δ̂_r) ≤ 12 T(r) + 3072 σ² (r(d₁ + d₂) + log(1/δ)) / n`. -/
theorem lemma2_viaB2 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix s d₁ ℝ) {S R : Matrix d₁ d₁ ℝ} (hR : R * Rᵀ = S) (hdet : IsUnit R.det)
    (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • S - empCov X).PosSemidef)
    (Δs : Matrix d₂ d₁ ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s d₂ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s d₂) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (r : ℕ) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δh : Matrix d₂ d₁ ℝ, Δh.rank ≤ r →
      (∀ Δ : Matrix d₂ d₁ ℝ, Δ.rank ≤ r → empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) S ≤ 12 * mtailSq (Δs * R) r +
        3072 * σ ^ 2 * (r * (Fintype.card d₁ + Fintype.card d₂) + Real.log (1 / δ)) /
          Fintype.card s} := by
  have h := lemmaB2_uncond (ι := Unit) (κ := d₂) (d := fun _ => d₁) μ (oneBlk X)
    (S := fun _ => S) (R := fun _ => R) (fun _ => hR) (fun _ => hdet) hn
    (oneBlk_design hS₁) (oneBlk_design' hS₂) (oneBlk Δs) hσ E₀ hE₀ hδ hδ1 (fun _ => r)
  refine h.trans (measure_mono fun ω hω Δh hΔh hmin => ?_)
  have key := hω (oneBlk Δh) (fun _ => hΔh) fun Δ hΔ => by
    rw [← oneBlk_blk Δ, empLoss_oneBlk, empLoss_oneBlk]
    exact hmin _ (hΔ ())
  rw [oneBlk_sub, wSq_oneBlk] at key
  simpa [wcount] using key

/-- **Lemma 2 via Lemma B.2, `D_δ` form.** For `r ≥ 1`,
`R(Δ̂_r) ≤ 12 T(r) + 3072 σ² r D_δ / n`: Lemma 2 with `72` replaced by `3072`. -/
theorem lemma2_viaB2_Ddelta {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (X : Matrix s d₁ ℝ) {S R : Matrix d₁ d₁ ℝ} (hR : R * Rᵀ = S) (hdet : IsUnit R.det)
    (hn : 0 < Fintype.card s)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • S - empCov X).PosSemidef)
    (Δs : Matrix d₂ d₁ ℝ) {σ : ℝ} (hσ : 0 < σ) (E₀ : Ω → Matrix s d₂ ℝ)
    (hE₀ : HasLaw E₀ (Hyp.stdGaussMatrix s d₂) μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {r : ℕ}
    (hr : 1 ≤ r) :
    1 - ENNReal.ofReal δ ≤ μ {ω | ∀ Δh : Matrix d₂ d₁ ℝ, Δh.rank ≤ r →
      (∀ Δ : Matrix d₂ d₁ ℝ, Δ.rank ≤ r → empLoss X Δs (σ • E₀ ω) Δh ≤ empLoss X Δs (σ • E₀ ω) Δ) →
      wSq (Δh - Δs) S ≤
        12 * mtailSq (Δs * R) r + 3072 * σ ^ 2 * r * Ddelta d₁ d₂ δ / Fintype.card s} := by
  refine (lemma2_viaB2 μ X hR hdet hn hS₁ hS₂ Δs hσ E₀ hE₀ hδ hδ1 r).trans
    (measure_mono fun ω hω Δh hΔh hmin => (hω Δh hΔh hmin).trans ?_)
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (0 : ℝ) < Fintype.card s := by exact_mod_cast hn
  have key : (r : ℝ) * (Fintype.card d₁ + Fintype.card d₂) + Real.log (1 / δ) ≤
      r * Ddelta d₁ d₂ δ := by
    rw [Ddelta]; nlinarith
  have : 3072 * σ ^ 2 * ((r : ℝ) * (Fintype.card d₁ + Fintype.card d₂) + Real.log (1 / δ)) ≤
      3072 * σ ^ 2 * r * Ddelta d₁ d₂ δ := by
    rw [mul_assoc (3072 * σ ^ 2)]; gcongr
  gcongr

end LoraRank
