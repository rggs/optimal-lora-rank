import LoraRank.PartA.Lemma1
import LoraRank.PartA.RankChoice

/-!
# Theorem A(i): the upper bound, from Lemma 2's bound

Let `ν = σ² D_δ / n` (the noise floor), `ρ = (C² n/(σ² D_δ))^{1/(2α)} = (C²/ν)^{1/(2α)}` and
`r̄ = ⌈ρ⌉`. If `ρ ≥ 1`, `M* = Δ* Σ^{1/2}` satisfies (A3), and Lemma 2's bound holds at `r̄`,

  `R(Δ̂_{r̄}) ≤ 12 T(r̄) + 72 σ² r̄ D_δ / n`,

then `R(Δ̂_{r̄}) ≤ (12/(2α − 1) + 144) C^{1/α} (σ² D_δ / n)^{1 − 1/(2α)}`.

Lemma 2 is a hypothesis here (it is proved from `Hypotheses.lean` in Phase 3). Its
precondition `1 ≤ r̄ ≤ min(d₁, d₂)`, which the paper gets from `ρ ≤ min(d₁, d₂) − 1`, is part of
what that hypothesis provides, so it is not repeated.
-/

namespace LoraRank

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

open RankChoice

/-- **Theorem A(i), any estimation constant** (deterministic part). If
`R(Δ̂_{r̄}) ≤ 12 T(r̄) + c σ² r̄ D_δ / n` at `r̄ = ⌈ρ⌉` with `c ≥ 0`, then
`R(Δ̂_{r̄}) ≤ (12/(2α − 1) + 2c) C^{1/α} ν^{1 − 1/(2α)}`, `ν = σ² D_δ / n`. -/
theorem theoremA_i_gen (M : Matrix m n ℝ) {α C σ Dδ nS Rhat c : ℝ} (hα : 1 / 2 < α) (hC : 0 < C)
    (hσ : 0 < σ) (hD : 0 < Dδ) (hn : 0 < nS) (hc : 0 ≤ c)
    (hA3 : ∀ i : ℕ, msv M i ≤ C * ((i : ℝ) + 1) ^ (-α))
    (hρ : 1 ≤ (C ^ 2 * nS / (σ ^ 2 * Dδ)) ^ (1 / (2 * α)))
    (hL2 : Rhat ≤ 12 * mtailSq M ⌈(C ^ 2 * nS / (σ ^ 2 * Dδ)) ^ (1 / (2 * α))⌉₊ +
      c * σ ^ 2 * ⌈(C ^ 2 * nS / (σ ^ 2 * Dδ)) ^ (1 / (2 * α))⌉₊ * Dδ / nS) :
    Rhat ≤ (12 / (2 * α - 1) + 2 * c) * C ^ (1 / α) * (σ ^ 2 * Dδ / nS) ^ (1 - 1 / (2 * α)) := by
  set ν := σ ^ 2 * Dδ / nS with hνdef
  have hν : 0 < ν := by positivity
  have hρeq : (C ^ 2 * nS / (σ ^ 2 * Dδ)) ^ (1 / (2 * α)) = rho α C ν := by
    rw [rho, hνdef]; congr 1; field_simp
  rw [hρeq] at hρ hL2
  set ρ := rho α C ν
  have h2α : 0 < 2 * α - 1 := by linarith
  have hr1 : 1 ≤ ⌈ρ⌉₊ := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [Nat.ceil_eq_zero] at h; linarith
  -- approximation: `T(r̄) ≤ νρ/(2α − 1)`
  have hT : mtailSq M ⌈ρ⌉₊ ≤ ν * ρ / (2 * α - 1) :=
    (lemma1_tail M hα hA3 hr1).trans (tail_at_ceil_le hα hC hν)
  -- estimation: `c ν r̄ ≤ 2c νρ`
  have hE : c * σ ^ 2 * (⌈ρ⌉₊ : ℝ) * Dδ / nS ≤ 2 * c * (ν * ρ) := by
    have h2 := ceil_le_two_mul hρ
    have : c * σ ^ 2 * (⌈ρ⌉₊ : ℝ) * Dδ / nS = c * ν * ⌈ρ⌉₊ := by rw [hνdef]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc hν.le)
    linarith
  rw [mul_assoc, ← floor_mul_rho hα hC hν]
  have : 12 * (ν * ρ / (2 * α - 1)) = 12 / (2 * α - 1) * (ν * ρ) := by ring
  nlinarith

/-- **Theorem A(i)** (deterministic part). From Lemma 2's bound at `r̄ = ⌈ρ⌉` and (A3), with
`ν = σ² D_δ / n`: `R(Δ̂_{r̄}) ≤ (12/(2α − 1) + 144) C^{1/α} ν^{1 − 1/(2α)}`. -/
theorem theoremA_i (M : Matrix m n ℝ) {α C σ Dδ nS Rhat : ℝ} (hα : 1 / 2 < α) (hC : 0 < C)
    (hσ : 0 < σ) (hD : 0 < Dδ) (hn : 0 < nS)
    (hA3 : ∀ i : ℕ, msv M i ≤ C * ((i : ℝ) + 1) ^ (-α))
    (hρ : 1 ≤ (C ^ 2 * nS / (σ ^ 2 * Dδ)) ^ (1 / (2 * α)))
    (hL2 : Rhat ≤ 12 * mtailSq M ⌈(C ^ 2 * nS / (σ ^ 2 * Dδ)) ^ (1 / (2 * α))⌉₊ +
      72 * σ ^ 2 * ⌈(C ^ 2 * nS / (σ ^ 2 * Dδ)) ^ (1 / (2 * α))⌉₊ * Dδ / nS) :
    Rhat ≤ (12 / (2 * α - 1) + 144) * C ^ (1 / α) * (σ ^ 2 * Dδ / nS) ^ (1 - 1 / (2 * α)) := by
  have := theoremA_i_gen M hα hC hσ hD hn (by norm_num : (0 : ℝ) ≤ 72) hA3 hρ hL2
  norm_num at this ⊢
  exact this

end LoraRank
