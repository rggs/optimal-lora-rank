import LoraRank.PartA.Lemma1

/-!
# Lemma B.1: approximation splits by layer

Inputs are stacked by block: `Δ ∈ ℝ^{k×D}` is `Matrix m (Σ ℓ, n ℓ) ℝ`, with block
`Δ_ℓ = blk Δ ℓ ∈ ℝ^{k×d_ℓ}`. The covariance is block-diagonal, `Σ = diag(Σ₁, …, Σ_L)`, with
`R_ℓ R_ℓᵀ = Σ_ℓ` and `R_ℓ` invertible (the paper's `R_ℓ = Σ_ℓ^{1/2}`; see C2).

* `wSq_blockDiagonal` (risk split): `‖Δ‖_Σ² = ∑_ℓ ‖Δ_ℓ‖_{Σ_ℓ}²`.
* `lemmaB1`: `min_{Δ ∈ 𝓜(r)} ‖Δ − Δ*‖_Σ² = ∑_ℓ T_ℓ(r_ℓ)`, where `𝓜(r) = {Δ : rank Δ_ℓ ≤ r_ℓ}`
  and `T_ℓ(r) = ∑_{i>r} σᵢ(Δ*_ℓ R_ℓ)²`. The minimizer is the blockwise truncated weighted SVD
  (`lemmaB1_attained`).
* The per-layer tail bound under (S3) is `lemma1_tail`, applied to each block.
-/

open Finset Matrix
open scoped Matrix

namespace LoraRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : Type*} [Fintype m] [DecidableEq m]
  {n : ι → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]

/-- Block `ℓ` of a matrix with block-stacked columns: `Δ_ℓ`. -/
def blk (Δ : Matrix m (Σ ℓ, n ℓ) ℝ) (ℓ : ι) : Matrix m (n ℓ) ℝ := Matrix.of fun i j => Δ i ⟨ℓ, j⟩

/-- Stack blocks `B_ℓ` into `[B₁ | ⋯ | B_L]`. -/
def stack (B : ∀ ℓ, Matrix m (n ℓ) ℝ) : Matrix m (Σ ℓ, n ℓ) ℝ := Matrix.of fun i x => B x.1 i x.2

@[simp] lemma blk_stack (B : ∀ ℓ, Matrix m (n ℓ) ℝ) (ℓ : ι) : blk (stack B) ℓ = B ℓ := rfl

@[simp] lemma blk_sub (A B : Matrix m (Σ ℓ, n ℓ) ℝ) (ℓ : ι) : blk (A - B) ℓ = blk A ℓ - blk B ℓ :=
  rfl

/-- `(Δ · diag(R))_ℓ = Δ_ℓ R_ℓ`. -/
lemma blk_mul_blockDiagonal' (Δ : Matrix m (Σ ℓ, n ℓ) ℝ) (R : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ)
    (ℓ : ι) : blk (Δ * blockDiagonal' R) ℓ = blk Δ ℓ * R ℓ := by
  ext i j
  change ∑ x, Δ i x * blockDiagonal' R x ⟨ℓ, j⟩ = ∑ j', Δ i ⟨ℓ, j'⟩ * R ℓ j' j
  rw [Fintype.sum_sigma, Finset.sum_eq_single ℓ]
  · simp only [blockDiagonal'_apply_eq]
  · intro ℓ' _ hne
    exact sum_eq_zero fun j' _ => by rw [blockDiagonal'_apply_ne _ _ _ hne, mul_zero]
  · intro h; exact absurd (mem_univ ℓ) h

/-- `‖A‖_F² = ∑_ℓ ‖A_ℓ‖_F²`. -/
lemma frobSq_eq_sum_blk (A : Matrix m (Σ ℓ, n ℓ) ℝ) : frobSq A = ∑ ℓ, frobSq (blk A ℓ) := by
  simp only [frobSq, blk, of_apply, Fintype.sum_sigma]
  rw [sum_comm]

/-- **Risk split.** For block-diagonal `Σ = diag(Σ_ℓ)` with `R_ℓ R_ℓᵀ = Σ_ℓ`,
`‖Δ‖_Σ² = ∑_ℓ ‖Δ_ℓ‖_{Σ_ℓ}²`. -/
theorem wSq_blockDiagonal (Δ : Matrix m (Σ ℓ, n ℓ) ℝ) {S R : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) :
    wSq Δ (blockDiagonal' S) = ∑ ℓ, wSq (blk Δ ℓ) (S ℓ) := by
  have hBD : blockDiagonal' R * (blockDiagonal' R)ᵀ = blockDiagonal' S := by
    rw [blockDiagonal'_transpose, ← blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext hR)
  rw [wSq_eq_frobSq _ hBD, frobSq_eq_sum_blk]
  exact sum_congr rfl fun ℓ _ => by rw [blk_mul_blockDiagonal', wSq_eq_frobSq _ (hR ℓ)]

/-- **Lemma B.1.** `min_{Δ ∈ 𝓜(r)} ‖Δ − Δ*‖_Σ² = ∑_ℓ T_ℓ(r_ℓ)` with
`T_ℓ(r) = ∑_{i>r} σᵢ(Δ*_ℓ R_ℓ)²`. -/
theorem lemmaB1 (Δs : Matrix m (Σ ℓ, n ℓ) ℝ) {S R : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (r : ι → ℕ) :
    IsLeast {x | ∃ Δ : Matrix m (Σ ℓ, n ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ r ℓ) ∧
        x = wSq (Δ - Δs) (blockDiagonal' S)}
      (∑ ℓ, mtailSq (blk Δs ℓ * R ℓ) (r ℓ)) := by
  choose B hB hBv using fun ℓ => (lemma1 (blk Δs ℓ) (hR ℓ) (hdet ℓ) (r ℓ)).1
  refine ⟨⟨stack B, fun ℓ => hB ℓ, ?_⟩, ?_⟩
  · rw [wSq_blockDiagonal _ hR]
    exact sum_congr rfl fun ℓ _ => by rw [blk_sub, blk_stack, hBv ℓ]
  · rintro _ ⟨Δ, hΔ, rfl⟩
    rw [wSq_blockDiagonal _ hR]
    exact sum_le_sum fun ℓ _ =>
      (lemma1 (blk Δs ℓ) (hR ℓ) (hdet ℓ) (r ℓ)).2 ⟨blk Δ ℓ, hΔ ℓ, by rw [blk_sub]⟩

/-- **Lemma B.1, minimizer.** The blockwise truncated weighted SVD
`Δ_r = ([Δ*_ℓ R_ℓ]_{r_ℓ} R_ℓ⁻¹)_ℓ` lies in `𝓜(r)` and attains `∑_ℓ T_ℓ(r_ℓ)`. -/
theorem lemmaB1_attained (Δs : Matrix m (Σ ℓ, n ℓ) ℝ) {S R : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det) (r : ι → ℕ) :
    let Δr := stack fun ℓ =>
      Matrix.toEuclideanLin.symm (trunc (Matrix.toEuclideanLin (blk Δs ℓ * R ℓ)) (r ℓ)) * (R ℓ)⁻¹
    (∀ ℓ, (blk Δr ℓ).rank ≤ r ℓ) ∧
      wSq (Δr - Δs) (blockDiagonal' S) = ∑ ℓ, mtailSq (blk Δs ℓ * R ℓ) (r ℓ) := by
  intro Δr
  refine ⟨fun ℓ => (lemma1_attained (blk Δs ℓ) (hR ℓ) (hdet ℓ) (r ℓ)).1, ?_⟩
  rw [wSq_blockDiagonal _ hR]
  exact sum_congr rfl fun ℓ _ => by
    rw [blk_sub]
    exact (lemma1_attained (blk Δs ℓ) (hR ℓ) (hdet ℓ) (r ℓ)).2

end LoraRank
