import LoraRank.PartA.Lemma2Det
import LoraRank.PartB.LemmaB1
import LoraRank.Prob.LemmaBN
import LoraRank.Prob.GaussianMatrix
import LoraRank.LinAlg.RankSplit

/-!
# Lemma B.2, deterministic part

Blocks `ℓ ∈ ι` of widths `d_ℓ`, output dimension `k = |κ|`, design `X ∈ ℝ^{n×D}`, block-diagonal
`Σ = diag(Σ_ℓ)` with `R_ℓR_ℓᵀ = Σ_ℓ`, `R = diag(R_ℓ)`. The (unnormalized) whitened noise process
is `H = EᵀX(Rᵀ)⁻¹ ∈ ℝ^{k×D}`; the paper's `H/√n`.

* `frobInner_noise_eq`: `⟨E, XUᵀ⟩ = ⟨H, UR⟩` (Step 2's trace computation).
* `lemmaB2_det` (Steps 1, 2, 5): if `⟨H, V⟩ ≤ φ` for every `V ∈ 𝒯(2r)` then
  `‖Δ̂ − Δ*‖_Σ² ≤ 12 ‖Δ_r − Δ*‖_Σ² + 24 φ²/n²`.
* `net_to_set` (Step 3): if `⟨H, V'⟩ ≤ M` on a `1/8`-net of `𝒯(2r)`, then `⟨H, V⟩ ≤ (4/3) M`
  on all of `𝒯(2r)`.
-/

open Finset Matrix
open scoped Matrix

namespace LoraRank

section Frob

variable {p q r : Type} [Fintype p] [Fintype q] [Fintype r]

/-- `⟨AB ᵀ, C⟩_F = ⟨A, CB⟩_F`. -/
lemma frobInner_mul_transpose_left (A : Matrix p q ℝ) (B : Matrix r q ℝ) (C : Matrix p r ℝ) :
    frobInner (A * Bᵀ) C = frobInner A (C * B) := by
  simp only [frobInner, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- `⟨EᵀM, V⟩_F = ⟨E, MVᵀ⟩_F`. -/
lemma frobInner_transpose_mul_left (E : Matrix p q ℝ) (M : Matrix p r ℝ) (V : Matrix q r ℝ) :
    frobInner (Eᵀ * M) V = frobInner E (M * Vᵀ) := by
  simp only [frobInner, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ a : q, ∑ j : r, ∑ i : p, E i a * M i j * V a j
        = ∑ a : q, ∑ i : p, ∑ j : r, E i a * M i j * V a j :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i : p, ∑ a : q, ∑ j : r, E i a * (M i j * V a j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun j _ => by ring

lemma frobInner_smul_right (A B : Matrix p q ℝ) (c : ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobInner_add_right (A B C : Matrix p q ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma frobInner_zero_right (A : Matrix p q ℝ) : frobInner A 0 = 0 := by
  simp [frobInner]

lemma eq_zero_of_frobSq_eq_zero {A : Matrix p q ℝ} (h : frobSq A = 0) : A = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    fun j _ => sq_nonneg (A i j))).1 h i (mem_univ _)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j))).1 h1 j (mem_univ _)
  simpa using this

/-- **Cauchy–Schwarz** for the Frobenius inner product. -/
lemma frobInner_le_frob_mul (A B : Matrix p q ℝ) : frobInner A B ≤ frob A * frob B := by
  have hA : frob A = ‖toMatL2 A‖ := by
    rw [frob, ← norm_sq_toMatL2, Real.sqrt_sq (norm_nonneg _)]
  have hB : frob B = ‖toMatL2 B‖ := by
    rw [frob, ← norm_sq_toMatL2, Real.sqrt_sq (norm_nonneg _)]
  rw [← inner_toMatL2, hA, hB, mul_comm]
  exact real_inner_le_norm _ _

end Frob

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
  {d : ι → Type} [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)]
  {s : Type} [Fintype s] [DecidableEq s]

@[simp] lemma stack_blk (V : Matrix κ (Σ ℓ, d ℓ) ℝ) : stack (fun ℓ => blk V ℓ) = V := by
  ext i x; rfl

@[simp] lemma blk_smul (c : ℝ) (V : Matrix κ (Σ ℓ, d ℓ) ℝ) (ℓ : ι) :
    blk (c • V) ℓ = c • blk V ℓ := rfl

@[simp] lemma blk_add (V W : Matrix κ (Σ ℓ, d ℓ) ℝ) (ℓ : ι) :
    blk (V + W) ℓ = blk V ℓ + blk W ℓ := rfl

lemma frobSq_stack (B : ∀ ℓ, Matrix κ (d ℓ) ℝ) : frobSq (stack B) = ∑ ℓ, frobSq (B ℓ) := by
  rw [frobSq_eq_sum_blk]; rfl

/-- The whitened noise process `H = EᵀX(Rᵀ)⁻¹` (unnormalized). -/
noncomputable def whiteNoise (X : Matrix s (Σ ℓ, d ℓ) ℝ) (R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ)
    (E : Matrix s κ ℝ) : Matrix κ (Σ ℓ, d ℓ) ℝ :=
  Eᵀ * X * ((blockDiagonal' R)ᵀ)⁻¹

lemma isUnit_det_blockDiagonal' {R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hdet : ∀ ℓ, IsUnit (R ℓ).det) : IsUnit (blockDiagonal' R).det := by
  have h : blockDiagonal' (fun ℓ => (R ℓ)⁻¹) * blockDiagonal' R = 1 := by
    rw [← blockDiagonal'_mul]
    simp only [nonsing_inv_mul _ (hdet _)]
    exact blockDiagonal'_one
  exact isUnit_det_of_left_inverse h

lemma blockDiagonal'_mul_transpose {R S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) :
    blockDiagonal' R * (blockDiagonal' R)ᵀ = blockDiagonal' S := by
  rw [blockDiagonal'_transpose, ← blockDiagonal'_mul]
  exact congrArg blockDiagonal' (funext hR)

/-- Step 2's trace computation: `⟨E, XUᵀ⟩ = ⟨H, UR⟩`. -/
lemma frobInner_noise_eq (X : Matrix s (Σ ℓ, d ℓ) ℝ) {R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hdet : ∀ ℓ, IsUnit (R ℓ).det) (E : Matrix s κ ℝ) (U : Matrix κ (Σ ℓ, d ℓ) ℝ) :
    frobInner E (X * Uᵀ) = frobInner (whiteNoise X R E) (U * blockDiagonal' R) := by
  have hRt : IsUnit ((blockDiagonal' R)ᵀ).det := by
    rw [det_transpose]; exact isUnit_det_blockDiagonal' hdet
  have hH : whiteNoise X R E * (blockDiagonal' R)ᵀ = Eᵀ * X := by
    rw [whiteNoise, Matrix.mul_assoc, nonsing_inv_mul _ hRt, Matrix.mul_one]
  rw [← frobInner_transpose_mul_left, ← hH, frobInner_mul_transpose_left]

/-- **Lemma B.2, Steps 1, 2, 5 (deterministic).** If `⟨H, V⟩ ≤ φ` on `𝒯(2r)`, every `Δ̂` of
block ranks `≤ r` with empirical loss at most that of `Δ_r` satisfies
`‖Δ̂ − Δ*‖_Σ² ≤ 12 ‖Δ_r − Δ*‖_Σ² + 24 φ²/n²`. -/
theorem lemmaB2_det (X : Matrix s (Σ ℓ, d ℓ) ℝ) (E : Matrix s κ ℝ)
    {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ} (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ)
    (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s) (r : ι → ℕ)
    {Δs Δh Δr : Matrix κ (Σ ℓ, d ℓ) ℝ} (hΔh : ∀ ℓ, (blk Δh ℓ).rank ≤ r ℓ)
    (hΔr : ∀ ℓ, (blk Δr ℓ).rank ≤ r ℓ)
    (hmin : frobSq (X * Δsᵀ + E - X * Δhᵀ) ≤ frobSq (X * Δsᵀ + E - X * Δrᵀ))
    {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ : ∀ V : Matrix κ (Σ ℓ, d ℓ) ℝ, (fun ℓ => blk V ℓ) ∈ blockSet κ d (fun ℓ => 2 * r ℓ) →
      frobInner (whiteNoise X R E) V ≤ φ)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef) :
    wSq (Δh - Δs) (blockDiagonal' S) ≤
      12 * wSq (Δr - Δs) (blockDiagonal' S) + 24 * φ ^ 2 / (Fintype.card s : ℝ) ^ 2 := by
  set n : ℝ := (Fintype.card s : ℝ) with hn_def
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Rb := blockDiagonal' R
  have hBD : Rb * Rbᵀ = blockDiagonal' S := blockDiagonal'_mul_transpose hR
  set U := Δh - Δr
  set A := X * (Δh - Δs)ᵀ
  set B := X * (Δr - Δs)ᵀ
  set W := X * Uᵀ
  have hW : W = A - B := by
    simp only [W, U, A, B, Matrix.transpose_sub, Matrix.mul_sub]; abel
  set V := U * Rb
  -- the block ranks of `V = UR` are at most `2r`
  have hVblk : ∀ ℓ, (blk V ℓ).rank ≤ 2 * r ℓ := fun ℓ => by
    rw [blk_mul_blockDiagonal']
    calc (blk U ℓ * R ℓ).rank ≤ (blk U ℓ).rank := Matrix.rank_mul_le_left _ _
      _ = (blk Δh ℓ - blk Δr ℓ).rank := rfl
      _ ≤ (blk Δh ℓ).rank + (blk Δr ℓ).rank := rank_sub_le _ _
      _ ≤ 2 * r ℓ := by have := hΔh ℓ; have := hΔr ℓ; omega
  -- `‖V‖_F = ‖U‖_Σ ≤ √2 ‖U‖_Σ̂ = √(2/n) ‖W‖_F`
  have hVsq : frobSq V ≤ 2 / n * frobSq W := by
    have h1 : frobSq V = wSq U (blockDiagonal' S) := (wSq_eq_frobSq U hBD).symm
    have h2 := (wSq_sandwich U hS₁ hS₂).1
    have h3 : frobSq W = n * wSq U (empCov X) := frobSq_mul_transpose X U hn
    rw [h1, h3, ← mul_assoc, div_mul_cancel₀ _ hnpos.ne']
    linarith
  have hVn : frob V ≤ √(2 / n) * frob W := by
    rw [frob, frob, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hVsq
  -- `⟨H, V⟩ ≤ φ ‖V‖_F`
  have hHV : frobInner (whiteNoise X R E) V ≤ φ * frob V := by
    by_cases hc : frob V = 0
    · have : frobSq V = 0 := by rw [← frob_sq, hc]; norm_num
      rw [hc, mul_zero, eq_zero_of_frobSq_eq_zero this, frobInner_zero_right]
    · have hcpos : 0 < frob V := lt_of_le_of_ne (frob_nonneg _) (Ne.symm hc)
      have hmem : (fun ℓ => blk ((frob V)⁻¹ • V) ℓ) ∈ blockSet κ d (fun ℓ => 2 * r ℓ) := by
        refine ⟨fun ℓ => ?_, ?_⟩
        · show (blk ((frob V)⁻¹ • V) ℓ).rank ≤ 2 * r ℓ
          rw [blk_smul]; exact (rank_smul_le _ _).trans (hVblk ℓ)
        · show ∑ ℓ, frobSq (blk ((frob V)⁻¹ • V) ℓ) ≤ 1
          simp only [blk_smul, frobSq_smul, ← Finset.mul_sum]
          rw [← frobSq_eq_sum_blk, ← frob_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc)]
      have := hφ _ hmem
      rw [frobInner_smul_right] at this
      rwa [inv_mul_le_iff₀ hcpos, mul_comm] at this
  have hfW : frob W ≤ frob A + frob B := by
    have := frob_add_le A (-B)
    have hnB : frob (-B) = frob B := by simp [frob, frobSq]
    rwa [← sub_eq_add_neg, hnB, ← hW] at this
  have hnoise : frobInner E W ≤ φ * √(2 / n) * (frob A + frob B) := by
    rw [frobInner_noise_eq X hdet E U]
    calc frobInner (whiteNoise X R E) V ≤ φ * frob V := hHV
      _ ≤ φ * (√(2 / n) * frob W) := mul_le_mul_of_nonneg_left hVn hφ0
      _ ≤ φ * √(2 / n) * (frob A + frob B) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hfW (by positivity)
  have h := oracle_core X E (blockDiagonal' S) hn hmin hnoise hS₁ hS₂
  have hl2 : (φ * √(2 / n)) ^ 2 = 2 * φ ^ 2 / n := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hl2] at h
  calc wSq (Δh - Δs) (blockDiagonal' S)
      ≤ 12 * wSq (Δr - Δs) (blockDiagonal' S) + 12 * (2 * φ ^ 2 / n) / n := h
    _ = 12 * wSq (Δr - Δs) (blockDiagonal' S) + 24 * φ ^ 2 / n ^ 2 := by
        ring

lemma zero_mem_blockSet (r : ι → ℕ) :
    (fun ℓ => blk (0 : Matrix κ (Σ ℓ, d ℓ) ℝ) ℓ) ∈ blockSet κ d r := by
  refine ⟨fun ℓ => ?_, ?_⟩
  · show (0 : Matrix κ (d ℓ) ℝ).rank ≤ r ℓ
    rw [Matrix.rank_zero]; exact Nat.zero_le _
  · simp [blk, frobSq]

/-- **Lemma B.2, Step 3 (net to set).** If `⟨H, V'⟩ ≤ M` on a `1/8`-net `𝒩 ⊂ 𝒯(2r)`, then
`⟨H, V⟩ ≤ (4/3) M` for every `V ∈ 𝒯(2r)`. -/
theorem net_to_set (H : Matrix κ (Σ ℓ, d ℓ) ℝ) (r : ι → ℕ)
    (N : Finset (∀ ℓ, Matrix κ (d ℓ) ℝ))
    (hNsub : ∀ V' ∈ N, V' ∈ blockSet κ d (fun ℓ => 2 * r ℓ))
    (hN : ∀ V ∈ blockSet κ d (fun ℓ => 2 * r ℓ), ∃ V' ∈ N,
      ∑ ℓ, frobSq (V ℓ - V' ℓ) ≤ (1 / 8 : ℝ) ^ 2)
    {M : ℝ} (hM : ∀ V' ∈ N, frobInner H (stack V') ≤ M) :
    ∀ V : Matrix κ (Σ ℓ, d ℓ) ℝ, (fun ℓ => blk V ℓ) ∈ blockSet κ d (fun ℓ => 2 * r ℓ) →
      frobInner H V ≤ 4 / 3 * M := by
  classical
  set 𝒯 := blockSet κ d (fun ℓ => 2 * r ℓ)
  set T : Set ℝ := {x | ∃ V : Matrix κ (Σ ℓ, d ℓ) ℝ, (fun ℓ => blk V ℓ) ∈ 𝒯 ∧
    x = frobInner H V}
  have hfrobV : ∀ V : Matrix κ (Σ ℓ, d ℓ) ℝ, (fun ℓ => blk V ℓ) ∈ 𝒯 → frob V ≤ 1 := by
    intro V hV
    rw [frob, Real.sqrt_le_one, frobSq_eq_sum_blk]
    exact hV.2
  have hbdd : BddAbove T := ⟨frob H, by
    rintro _ ⟨V, hV, rfl⟩
    calc frobInner H V ≤ frob H * frob V := frobInner_le_frob_mul H V
      _ ≤ frob H * 1 := mul_le_mul_of_nonneg_left (hfrobV V hV) (frob_nonneg _)
      _ = frob H := mul_one _⟩
  have h0 : (0 : ℝ) ∈ T := ⟨0, zero_mem_blockSet _, (frobInner_zero_right H).symm⟩
  set φ := sSup T
  have hφ : ∀ V : Matrix κ (Σ ℓ, d ℓ) ℝ, (fun ℓ => blk V ℓ) ∈ 𝒯 → frobInner H V ≤ φ :=
    fun V hV => le_csSup hbdd ⟨V, hV, rfl⟩
  have hφ0 : 0 ≤ φ := le_csSup hbdd h0
  -- small pieces of block rank `≤ 2r` contribute at most `φ/8`
  have hsmall : ∀ P : ∀ ℓ, Matrix κ (d ℓ) ℝ, (∀ ℓ, (P ℓ).rank ≤ 2 * r ℓ) →
      ∑ ℓ, frobSq (P ℓ) ≤ (1 / 8 : ℝ) ^ 2 → frobInner H (stack P) ≤ φ / 8 := by
    intro P hPr hPn
    have hmem : (fun ℓ => blk ((8 : ℝ) • stack P) ℓ) ∈ 𝒯 := by
      refine ⟨fun ℓ => ?_, ?_⟩
      · show (blk ((8 : ℝ) • stack P) ℓ).rank ≤ 2 * r ℓ
        rw [blk_smul, blk_stack]; exact (rank_smul_le _ _).trans (hPr ℓ)
      · show ∑ ℓ, frobSq (blk ((8 : ℝ) • stack P) ℓ) ≤ 1
        simp only [blk_smul, blk_stack, frobSq_smul, ← Finset.mul_sum]
        nlinarith
    have := hφ _ hmem
    rw [frobInner_smul_right] at this
    linarith
  have hmain : ∀ V : Matrix κ (Σ ℓ, d ℓ) ℝ, (fun ℓ => blk V ℓ) ∈ 𝒯 →
      frobInner H V ≤ M + φ / 4 := by
    intro V hV
    obtain ⟨V', hV'N, hV'err⟩ := hN _ hV
    have hrank : ∀ ℓ, (blk V ℓ - V' ℓ).rank ≤ 2 * (2 * r ℓ) := fun ℓ => by
      have h1 := hV.1 ℓ
      have h2 := (hNsub V' hV'N).1 ℓ
      have := rank_sub_le (blk V ℓ) (V' ℓ)
      simp only at h1 h2
      omega
    choose P Q hPQ hPr hQr hPn hQn using fun ℓ => exists_rank_split _ (hrank ℓ)
    have hdecomp : V = stack V' + stack P + stack Q := by
      ext i ⟨ℓ, j⟩
      have := congrFun (congrFun (hPQ ℓ) i) j
      simp only [Matrix.sub_apply, Matrix.add_apply] at this
      simp only [Matrix.add_apply, stack, Matrix.of_apply]
      have h' : V i ⟨ℓ, j⟩ - V' ℓ i j = P ℓ i j + Q ℓ i j := this
      linarith
    have hPsum : ∑ ℓ, frobSq (P ℓ) ≤ (1 / 8 : ℝ) ^ 2 :=
      (Finset.sum_le_sum fun ℓ _ => hPn ℓ).trans hV'err
    have hQsum : ∑ ℓ, frobSq (Q ℓ) ≤ (1 / 8 : ℝ) ^ 2 :=
      (Finset.sum_le_sum fun ℓ _ => hQn ℓ).trans hV'err
    rw [hdecomp, frobInner_add_right, frobInner_add_right]
    have := hsmall P hPr hPsum
    have := hsmall Q hQr hQsum
    have := hM V' hV'N
    linarith
  have hφle : φ ≤ M + φ / 4 := csSup_le ⟨0, h0⟩ (by
    rintro _ ⟨V, hV, rfl⟩; exact hmain V hV)
  intro V hV
  have := hφ V hV
  linarith

end LoraRank
