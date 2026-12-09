import LoraRank.LinAlg.HilbertSchmidt

/-!
# Weighted norms `‖A‖_S² = tr(A S Aᵀ)`

* `wSq_eq_frobSq` : `‖A‖_S² = ‖A R‖_F²` for any `R` with `R Rᵀ = S` (e.g. `R = S^{1/2}`);
* `wSq_mono`      : PSD order comparison, `S ≼ S' ⇒ ‖A‖_S² ≤ ‖A‖_{S'}²`;
* `wSq_sandwich`  : `c₁ S ≼ Ŝ ≼ c₂ S ⇒ c₁ ‖A‖_S² ≤ ‖A‖_Ŝ² ≤ c₂ ‖A‖_S²` (Lemma 0's consequence).
-/

open scoped Matrix

namespace LoraRank

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Weighted squared norm `‖A‖_S² = tr(A S Aᵀ)`. -/
def wSq (A : Matrix m n ℝ) (S : Matrix n n ℝ) : ℝ := (A * S * Aᵀ).trace

/-- `‖A‖_S² = ‖A R‖_F²` whenever `R Rᵀ = S`. -/
theorem wSq_eq_frobSq (A : Matrix m n ℝ) {S R : Matrix n n ℝ} (hR : R * Rᵀ = S) :
    wSq A S = frobSq (A * R) := by
  rw [frobSq_eq_trace_mul_transpose, Matrix.transpose_mul, wSq, ← hR]
  simp only [Matrix.mul_assoc]

lemma wSq_sub_right (A : Matrix m n ℝ) (S S' : Matrix n n ℝ) :
    wSq A S' - wSq A S = wSq A (S' - S) := by
  simp only [wSq, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]

lemma wSq_smul (A : Matrix m n ℝ) (c : ℝ) (S : Matrix n n ℝ) : wSq A (c • S) = c * wSq A S := by
  simp [wSq, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]

lemma wSq_nonneg (A : Matrix m n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) : 0 ≤ wSq A S := by
  have h := hS.mul_mul_conjTranspose_same A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.trace_nonneg

/-- **PSD-order comparison**: if `S' − S ⪰ 0` then `‖A‖_S² ≤ ‖A‖_{S'}²`. -/
theorem wSq_mono (A : Matrix m n ℝ) {S S' : Matrix n n ℝ} (h : (S' - S).PosSemidef) :
    wSq A S ≤ wSq A S' := by
  have := wSq_nonneg A h
  rw [← wSq_sub_right] at this
  linarith

/-- **Sandwich** (consequence of Lemma 0): `c₁ S ≼ Ŝ ≼ c₂ S ⇒ c₁‖A‖_S² ≤ ‖A‖_Ŝ² ≤ c₂‖A‖_S²`. -/
theorem wSq_sandwich (A : Matrix m n ℝ) {S Ŝ : Matrix n n ℝ} {c₁ c₂ : ℝ}
    (h₁ : (Ŝ - c₁ • S).PosSemidef) (h₂ : (c₂ • S - Ŝ).PosSemidef) :
    c₁ * wSq A S ≤ wSq A Ŝ ∧ wSq A Ŝ ≤ c₂ * wSq A S := by
  rw [← wSq_smul, ← wSq_smul]
  exact ⟨wSq_mono A h₁, wSq_mono A h₂⟩

end LoraRank
