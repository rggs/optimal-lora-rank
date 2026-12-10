import LoraRank.LinAlg.Nuclear
import LoraRank.LinAlg.ProjectionDiff
import LoraRank.LinAlg.WeightedNorm
import LoraRank.LinAlg.Sqrt
import LoraRank.PartA.QuadraticStep

/-!
# Lemma 2, deterministic part

Data: design `X ∈ ℝ^{n×d₁}` (rows indexed by `s`, `n = |s|`), noise `E ∈ ℝ^{n×d₂}`, target `Δ*`,
response `Z = XΔ*ᵀ + E`, empirical covariance `Σ̂ = XᵀX/n`. The empirical loss is
`n · L(Δ) = ‖Z − XΔᵀ‖_F²`.

* `frobSq_mul_transpose`: `‖XAᵀ‖_F² = n ‖A‖_Σ̂²`.
* `oracle_core` (Steps 1, 3, 4, shared with Lemma B.2): from the basic inequality and a noise
  bound `⟨E, XUᵀ⟩ ≤ l(‖A‖_F + ‖B‖_F)`, `‖Δ̂ − Δ*‖_Σ² ≤ 12‖Δ_r − Δ*‖_Σ² + 12 l²/n`.
* `lemma2_det` (Steps 1–4): if `Δ̂` (rank ≤ r) has empirical loss at most that of `Δ_r`
  (rank ≤ r), `QᵀQ = I`, `QQᵀX = X`, `‖QᵀE‖_op ≤ g`, and `½Σ ≼ Σ̂ ≼ (3/2)Σ`, then
  `‖Δ̂ − Δ*‖_Σ² ≤ 12 ‖Δ_r − Δ*‖_Σ² + 24 r g²/n`.
* `exists_orthonormal_colspace`: if `XᵀX ≻ 0`, such a `Q` exists (`Q = X (XᵀX)^{-1/2}`).
-/

open scoped Matrix MatrixOrder

namespace LoraRank

variable {s d₁ d₂ k : Type*} [Fintype s] [Fintype d₁] [Fintype d₂] [Fintype k]
  [DecidableEq s] [DecidableEq d₁] [DecidableEq d₂] [DecidableEq k]

/-- The empirical covariance `Σ̂ = XᵀX / n`. -/
noncomputable def empCov (X : Matrix s d₁ ℝ) : Matrix d₁ d₁ ℝ :=
  ((Fintype.card s : ℝ))⁻¹ • (Xᵀ * X)

/-- `‖XAᵀ‖_F² = n ‖A‖_Σ̂²`. -/
lemma frobSq_mul_transpose (X : Matrix s d₁ ℝ) (A : Matrix d₂ d₁ ℝ)
    (hn : 0 < Fintype.card s) :
    frobSq (X * Aᵀ) = (Fintype.card s : ℝ) * wSq A (empCov X) := by
  have hn' : (Fintype.card s : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [wSq, empCov, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hn', one_mul, frobSq_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- `‖QᵀW‖_F = ‖W‖_F` when `QQᵀW = W`. -/
lemma frobSq_transpose_mul_of_proj {Q : Matrix s k ℝ} {W : Matrix s d₂ ℝ}
    (hW : Q * Qᵀ * W = W) : frobSq (Qᵀ * W) = frobSq W := by
  rw [frobSq_eq_trace_transpose_mul, frobSq_eq_trace_transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hW]

/-- **Oracle core (Steps 1, 3, 4 of Lemma 2 and Lemma B.2).** Write `A = X(Δ̂ − Δ*)ᵀ`,
`B = X(Δ_r − Δ*)ᵀ`. If `Δ̂` has empirical loss at most that of `Δ_r`, the noise term obeys
`⟨E, X(Δ̂ − Δ_r)ᵀ⟩ ≤ l (‖A‖_F + ‖B‖_F)`, and `½Σ ≼ Σ̂ ≼ (3/2)Σ`, then
`‖Δ̂ − Δ*‖_Σ² ≤ 12 ‖Δ_r − Δ*‖_Σ² + 12 l²/n`. -/
theorem oracle_core (X : Matrix s d₁ ℝ) (E : Matrix s d₂ ℝ) (S : Matrix d₁ d₁ ℝ)
    {Δs Δh Δr : Matrix d₂ d₁ ℝ} (hn : 0 < Fintype.card s)
    (hmin : frobSq (X * Δsᵀ + E - X * Δhᵀ) ≤ frobSq (X * Δsᵀ + E - X * Δrᵀ))
    {l : ℝ}
    (hnoise : frobInner E (X * (Δh - Δr)ᵀ) ≤
      l * (frob (X * (Δh - Δs)ᵀ) + frob (X * (Δr - Δs)ᵀ)))
    (hS₁ : (empCov X - (1 / 2 : ℝ) • S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • S - empCov X).PosSemidef) :
    wSq (Δh - Δs) S ≤ 12 * wSq (Δr - Δs) S + 12 * l ^ 2 / Fintype.card s := by
  set n : ℝ := (Fintype.card s : ℝ) with hn_def
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set A := X * (Δh - Δs)ᵀ
  set B := X * (Δr - Δs)ᵀ
  have hW : X * (Δh - Δr)ᵀ = A - B := by
    simp only [A, B, Matrix.transpose_sub, Matrix.mul_sub]; abel
  -- Step 1: basic inequality
  have hres : ∀ Δ : Matrix d₂ d₁ ℝ, X * Δsᵀ + E - X * Δᵀ = E - X * (Δ - Δs)ᵀ := fun Δ => by
    simp only [Matrix.transpose_sub, Matrix.mul_sub]; abel
  rw [hres, hres, frobSq_sub_eq, frobSq_sub_eq] at hmin
  have step1 : frobSq A ≤ frobSq B + 2 * frobInner E (X * (Δh - Δr)ᵀ) := by
    rw [hW, frobInner_sub_right]; linarith
  -- Step 3: solve the quadratic
  have hA2 : frob A ^ 2 = frobSq A := frob_sq A
  have hB2 : frob B ^ 2 = frobSq B := frob_sq B
  have step3 : frob A ^ 2 ≤ 4 * frob B ^ 2 + 6 * l ^ 2 :=
    quadratic_step (by rw [hA2, hB2]; nlinarith)
  -- Step 4: back to the population norm
  have ha : frobSq A = n * wSq (Δh - Δs) (empCov X) := frobSq_mul_transpose X _ hn
  have hb : frobSq B = n * wSq (Δr - Δs) (empCov X) := frobSq_mul_transpose X _ hn
  have hsa := (wSq_sandwich (Δh - Δs) hS₁ hS₂).1
  have hsb := (wSq_sandwich (Δr - Δs) hS₁ hS₂).2
  rw [hA2, hB2, ha, hb] at step3
  have key : wSq (Δh - Δs) (empCov X) ≤
      4 * wSq (Δr - Δs) (empCov X) + 6 * l ^ 2 / n := by
    have : n * wSq (Δh - Δs) (empCov X) ≤
        n * (4 * wSq (Δr - Δs) (empCov X) + 6 * l ^ 2 / n) := by
      rw [mul_add, mul_div_cancel₀ _ hnpos.ne']; linarith
    exact le_of_mul_le_mul_left this hnpos
  have h12 : 12 * l ^ 2 / n = 2 * (6 * l ^ 2 / n) := by ring
  rw [h12]
  linarith

/-- **Lemma 2, Steps 1–4 (deterministic).** -/
theorem lemma2_det (X : Matrix s d₁ ℝ) (E : Matrix s d₂ ℝ) (S : Matrix d₁ d₁ ℝ)
    {Δs Δh Δr : Matrix d₂ d₁ ℝ} {r : ℕ} (hn : 0 < Fintype.card s)
    (hΔh : Δh.rank ≤ r) (hΔr : Δr.rank ≤ r)
    (hmin : frobSq (X * Δsᵀ + E - X * Δhᵀ) ≤ frobSq (X * Δsᵀ + E - X * Δrᵀ))
    (Q : Matrix s k ℝ) (hQX : Q * Qᵀ * X = X) {g : ℝ} (hG : msv (Qᵀ * E) 0 ≤ g)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • S - empCov X).PosSemidef) :
    wSq (Δh - Δs) S ≤ 12 * wSq (Δr - Δs) S + 24 * r * g ^ 2 / Fintype.card s := by
  set A := X * (Δh - Δs)ᵀ
  set B := X * (Δr - Δs)ᵀ
  set W := X * (Δh - Δr)ᵀ
  have hW : W = A - B := by
    simp only [W, A, B, Matrix.transpose_sub, Matrix.mul_sub]; abel
  -- Step 2: noise term
  have hg : 0 ≤ g := (sv_nonneg _ 0).trans hG
  have hQW : Q * Qᵀ * W = W := by simp only [W, ← Matrix.mul_assoc, hQX]
  have hrank : (Qᵀ * W).rank ≤ 2 * r := by
    calc (Qᵀ * W).rank ≤ W.rank := Matrix.rank_mul_le_right _ _
      _ ≤ (Δh - Δr)ᵀ.rank := Matrix.rank_mul_le_right _ _
      _ = (Δh - Δr).rank := Matrix.rank_transpose _
      _ ≤ Δh.rank + Δr.rank := rank_sub_le _ _
      _ ≤ 2 * r := by omega
  have hfW : frob (Qᵀ * W) = frob W := by rw [frob, frob, frobSq_transpose_mul_of_proj hQW]
  have hfW' : frob W ≤ frob A + frob B := by
    have := frob_add_le A (-B)
    have hnB : frob (-B) = frob B := by simp [frob, frobSq]
    rwa [← sub_eq_add_neg, hnB, ← hW] at this
  have step2 : frobInner E W ≤ √(2 * r) * g * (frob A + frob B) := by
    have h1 : frobInner E W = frobInner (Qᵀ * E) (Qᵀ * W) := by
      rw [frobInner_transpose_mul, ← Matrix.mul_assoc, hQW]
    rw [h1]
    calc frobInner (Qᵀ * E) (Qᵀ * W) ≤ √((Qᵀ * W).rank) * msv (Qᵀ * E) 0 * frob (Qᵀ * W) :=
          frobInner_le_sqrt_rank _ _
      _ ≤ √(2 * r) * g * frob (Qᵀ * W) := by
          have h1 : √((Qᵀ * W).rank : ℝ) ≤ √(2 * r) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hrank)
          exact mul_le_mul_of_nonneg_right (mul_le_mul h1 hG (sv_nonneg _ 0)
            (Real.sqrt_nonneg _)) (frob_nonneg _)
      _ ≤ √(2 * r) * g * (frob A + frob B) := by rw [hfW]; gcongr
  have h := oracle_core X E S hn hmin step2 hS₁ hS₂
  have hl2 : (√(2 * r) * g) ^ 2 = 2 * r * g ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hl2] at h
  calc wSq (Δh - Δs) S ≤ 12 * wSq (Δr - Δs) S + 12 * (2 * r * g ^ 2) / Fintype.card s := h
    _ = 12 * wSq (Δr - Δs) S + 24 * r * g ^ 2 / Fintype.card s := by ring

/-- If `XᵀX ≻ 0` there is `Q ∈ ℝ^{n×d₁}` with orthonormal columns spanning `col(X)`:
`QᵀQ = I` and `QQᵀX = X` (take `Q = X (XᵀX)^{-1/2}`). -/
theorem exists_orthonormal_colspace (X : Matrix s d₁ ℝ) (hX : (Xᵀ * X).PosDef) :
    ∃ Q : Matrix s d₁ ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ * X = X := by
  set R := CFC.sqrt (Xᵀ * X)
  have hRt : Rᵀ = R := transpose_sqrt _
  have hRR : R * R = Xᵀ * X := by
    have := sqrt_mul_transpose_sqrt hX.posSemidef
    rwa [hRt] at this
  have hu : IsUnit R.det := isUnit_det_sqrt hX
  have hinvt : (R⁻¹)ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hRt]
  refine ⟨X * R⁻¹, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hinvt, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← hRR,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hu]
  · have h1 : X * R⁻¹ * (X * R⁻¹)ᵀ * X = X * (R⁻¹ * (R⁻¹ * (Xᵀ * X))) := by
      rw [Matrix.transpose_mul, hinvt]; simp only [Matrix.mul_assoc]
    rw [h1, ← hRR, ← Matrix.mul_assoc R⁻¹ R R, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

end LoraRank
