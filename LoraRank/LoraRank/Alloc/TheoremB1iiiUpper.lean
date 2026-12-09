import LoraRank.Alloc.TheoremB1ii
import LoraRank.PartA.PowerTail
import LoraRank.PartA.RankChoice

/-!
# Theorem B1(iii): the upper-bound combination (deterministic part)

The paper's proof of the upper bound shows `min_{ℛ_P} F̄ ≤ A_P + K_α U₀` and combines it with
Theorem B1(i) on the envelope, `F̄(r^E) ≤ min_{ℛ_P} F̄ + v̄_rej`.

1. *Unconstrained per-layer choice* (`Envelope.F_r0_le`). With `ρ_ℓ = (C_ℓ²/(βw_ℓ))^{γ_ℓ} ≥ 1`
   and `r⁰_ℓ = ⌈ρ_ℓ⌉`: `T̄_ℓ(r⁰_ℓ) + βw_ℓ r⁰_ℓ ≤ (2 + 1/(2α_ℓ − 1)) βw_ℓρ_ℓ`
   (`Envelope.layer_r0_le`), and `βw_ℓρ_ℓ ≤ 256 C_ℓ^{1/α_ℓ} (σ²w_ℓ/n)^{1−γ_ℓ}` with
   `σ²/n = β/256`. Summing, `F̄(r⁰) ≤ K_α U₀`.
2. *Combine with the budget* (`AllocProblem.F_min_le`): for any `r^P`,
   `F̄(min(r^P, r⁰)) ≤ ∑_ℓ T̄_ℓ(r^P_ℓ) + F̄(r⁰)`, and `min(r^P, r⁰)` costs at most `r^P`.

Result (`Envelope.B1iii_upper`): for every budget-feasible `r^P`,
`F̄(r^E) ≤ ∑_ℓ T̄_ℓ(r^P_ℓ) + K_α U₀ + v̄_rej`; taking `r^P` attaining `A_P` gives the paper's
`F̄(r^E) ≤ A_P + K_α U₀ + v̄_rej`. `K_α = 256 (2 + κ)` for any `κ ≥ max_ℓ 1/(2α_ℓ − 1)`;
`B1iii_upper_max` takes `κ` to be the maximum, the paper's constant.

The noise level enters only through `β = 256 σ²/n`, so `U₀ = ∑_ℓ C_ℓ^{1/α_ℓ} (βw_ℓ/256)^{1−γ_ℓ}`.
The paper's interior condition `ρ_ℓ ≤ m_ℓ − 1` is not needed for this part.
-/

open Finset

namespace LoraRank

namespace AllocProblem

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A : AllocProblem ι)

lemma tail_nonneg (he : ∀ ℓ i, 0 ≤ A.e ℓ i) (ℓ : ι) (r : ℕ) : 0 ≤ A.tail ℓ r :=
  sum_nonneg fun i _ => he ℓ i

/-- With nonnegative energies, `T_ℓ` is non-increasing. -/
lemma tail_anti (he : ∀ ℓ i, 0 ≤ A.e ℓ i) (ℓ : ι) {r r' : ℕ} (h : r ≤ r') :
    A.tail ℓ r' ≤ A.tail ℓ r :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h) fun i _ _ => he ℓ i

lemma cost_mono {r r' : ι → ℕ} (h : ∀ ℓ, r ℓ ≤ r' ℓ) : A.cost r ≤ A.cost r' :=
  sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (by exact_mod_cast h ℓ) (A.w_pos ℓ).le

/-- **Theorem B1(iii), Step 2 (the min trick).**
`F(min(r¹, r²)) ≤ ∑_ℓ T_ℓ(r¹_ℓ) + F(r²)`, using `T_ℓ(min(a, b)) = max(T_ℓ(a), T_ℓ(b))`. -/
theorem F_min_le (he : ∀ ℓ i, 0 ≤ A.e ℓ i) (r₁ r₂ : ι → ℕ) :
    A.F (fun ℓ => min (r₁ ℓ) (r₂ ℓ)) ≤ ∑ ℓ, A.tail ℓ (r₁ ℓ) + A.F r₂ := by
  have ht : ∀ ℓ, A.tail ℓ (min (r₁ ℓ) (r₂ ℓ)) ≤ A.tail ℓ (r₁ ℓ) + A.tail ℓ (r₂ ℓ) := fun ℓ => by
    rcases le_total (r₁ ℓ) (r₂ ℓ) with h | h
    · rw [min_eq_left h]; linarith [A.tail_nonneg he ℓ (r₂ ℓ)]
    · rw [min_eq_right h]; linarith [A.tail_nonneg he ℓ (r₁ ℓ)]
  have hs := sum_le_sum fun ℓ (_ : ℓ ∈ univ) => ht ℓ
  rw [sum_add_distrib] at hs
  have hc := mul_le_mul_of_nonneg_left (A.cost_mono fun ℓ => min_le_right (r₁ ℓ) (r₂ ℓ))
    A.β_nonneg
  unfold F
  linarith

end AllocProblem

namespace Envelope

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (E : Envelope ι)

open RankChoice

/-- `ρ_ℓ = (C_ℓ²/(β w_ℓ))^{γ_ℓ}`, where layer `ℓ`'s envelope crosses its noise floor `βw_ℓ`. -/
noncomputable def rhoL (ℓ : ι) : ℝ := RankChoice.rho (E.α ℓ) (E.C ℓ) (E.β * E.w ℓ)

/-- `r⁰_ℓ = ⌈ρ_ℓ⌉`, the unconstrained per-layer rank. -/
noncomputable def r0 (ℓ : ι) : ℕ := ⌈E.rhoL ℓ⌉₊

/-- `U₀ = ∑_ℓ C_ℓ^{1/α_ℓ} (σ²w_ℓ/n)^{1−γ_ℓ}`, with `σ²/n = β/256`. -/
noncomputable def U0 : ℝ := ∑ ℓ, E.C ℓ ^ (1 / E.α ℓ) * (E.β / 256 * E.w ℓ) ^ (1 - E.γ ℓ)

lemma floor_pos (ℓ : ι) : 0 < E.β * E.w ℓ := mul_pos E.β_pos (E.w_pos ℓ)

/-- The envelope tail: `T̄_ℓ(r) ≤ C_ℓ² r^{1−2α_ℓ}/(2α_ℓ − 1)` for `r ≥ 1`. -/
lemma tail_le (ℓ : ι) {r : ℕ} (hr : 1 ≤ r) :
    E.toProblem.tail ℓ r ≤ E.C ℓ ^ 2 / (2 * E.α ℓ - 1) * (r : ℝ) ^ (1 - 2 * E.α ℓ) := by
  change ∑ i ∈ Ico r (E.m ℓ), E.energy ℓ i ≤ _
  simp only [energy, ← mul_sum]
  calc _ ≤ E.C ℓ ^ 2 * ((r : ℝ) ^ (1 - 2 * E.α ℓ) / (2 * E.α ℓ - 1)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_tail_le (E.α_gt ℓ) hr _) (sq_nonneg _)
    _ = _ := by ring

/-- **Step 1, per layer.** `T̄_ℓ(r⁰_ℓ) + βw_ℓ r⁰_ℓ ≤ (2 + 1/(2α_ℓ − 1)) βw_ℓρ_ℓ` when `ρ_ℓ ≥ 1`. -/
theorem layer_r0_le (ℓ : ι) (h1 : 1 ≤ E.rhoL ℓ) :
    E.toProblem.tail ℓ (E.r0 ℓ) + E.β * (E.w ℓ * E.r0 ℓ) ≤
      (2 + 1 / (2 * E.α ℓ - 1)) * (E.β * E.w ℓ * E.rhoL ℓ) := by
  have hα := E.α_gt ℓ
  have hφ := E.floor_pos ℓ
  have hr1 : 1 ≤ E.r0 ℓ := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [r0, Nat.ceil_eq_zero] at h; linarith
  have hT := (E.tail_le ℓ hr1).trans (tail_at_ceil_le hα (E.C_pos ℓ) hφ)
  have h2 : (E.r0 ℓ : ℝ) ≤ 2 * E.rhoL ℓ := ceil_le_two_mul h1
  have hc : E.β * (E.w ℓ * E.r0 ℓ) ≤ E.β * E.w ℓ * (2 * E.rhoL ℓ) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hφ.le
  change _ ≤ E.β * E.w ℓ * E.rhoL ℓ / (2 * E.α ℓ - 1) at hT
  have : E.β * E.w ℓ * E.rhoL ℓ / (2 * E.α ℓ - 1) =
      1 / (2 * E.α ℓ - 1) * (E.β * E.w ℓ * E.rhoL ℓ) := by ring
  linarith

/-- `βw_ℓρ_ℓ ≤ 256 C_ℓ^{1/α_ℓ} (σ²w_ℓ/n)^{1−γ_ℓ}` with `σ²/n = β/256`. -/
lemma floor_mul_rhoL_le (ℓ : ι) :
    E.β * E.w ℓ * E.rhoL ℓ ≤ 256 * (E.C ℓ ^ (1 / E.α ℓ) * (E.β / 256 * E.w ℓ) ^ (1 - E.γ ℓ)) := by
  have hα := E.α_gt ℓ
  have hφ := E.floor_pos ℓ
  rw [rhoL, floor_mul_rho hα (E.C_pos ℓ) hφ]
  have hsplit : E.β * E.w ℓ = 256 * (E.β / 256 * E.w ℓ) := by ring
  have hpos : 0 ≤ E.β / 256 * E.w ℓ := by have := E.w_pos ℓ; have := E.β_pos; positivity
  have h256 : (256 : ℝ) ^ (1 - 1 / (2 * E.α ℓ)) ≤ 256 := by
    calc (256 : ℝ) ^ (1 - 1 / (2 * E.α ℓ)) ≤ 256 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by have := E.γ_pos ℓ; rw [γ] at this; linarith)
      _ = 256 := Real.rpow_one _
  rw [hsplit, Real.mul_rpow (by norm_num) hpos, γ]
  have : 0 ≤ E.C ℓ ^ (1 / E.α ℓ) * (E.β / 256 * E.w ℓ) ^ (1 - 1 / (2 * E.α ℓ)) := by
    have := E.C_pos ℓ; positivity
  nlinarith

/-- **Theorem B1(iii), Step 1.** If every `ρ_ℓ ≥ 1` and `κ ≥ 1/(2α_ℓ − 1)` for all `ℓ`, then
`F̄(r⁰) ≤ 256 (2 + κ) U₀`. -/
theorem F_r0_le {κ : ℝ} (hκ : ∀ ℓ, 1 / (2 * E.α ℓ - 1) ≤ κ) (h1 : ∀ ℓ, 1 ≤ E.rhoL ℓ) :
    E.toProblem.F E.r0 ≤ 256 * (2 + κ) * E.U0 := by
  have hsplit : E.toProblem.F E.r0 =
      ∑ ℓ, (E.toProblem.tail ℓ (E.r0 ℓ) + E.β * (E.w ℓ * E.r0 ℓ)) := by
    rw [AllocProblem.F, AllocProblem.cost, mul_sum, ← sum_add_distrib]; rfl
  rw [hsplit, U0, mul_sum]
  refine sum_le_sum fun ℓ _ => ?_
  have hφρ : 0 ≤ E.β * E.w ℓ * E.rhoL ℓ := by
    have := E.floor_pos ℓ; have := RankChoice.rho_pos (α := E.α ℓ) (E.C_pos ℓ) this
    unfold rhoL; positivity
  have hα2 : 0 ≤ 1 / (2 * E.α ℓ - 1) := by have := E.α_gt ℓ; rw [one_div]; apply inv_nonneg.2; linarith
  calc _ ≤ (2 + 1 / (2 * E.α ℓ - 1)) * (E.β * E.w ℓ * E.rhoL ℓ) := E.layer_r0_le ℓ (h1 ℓ)
    _ ≤ (2 + κ) * (E.β * E.w ℓ * E.rhoL ℓ) :=
        mul_le_mul_of_nonneg_right (by linarith [hκ ℓ]) hφρ
    _ ≤ (2 + κ) * (256 * (E.C ℓ ^ (1 / E.α ℓ) * (E.β / 256 * E.w ℓ) ^ (1 - E.γ ℓ))) :=
        mul_le_mul_of_nonneg_left (E.floor_mul_rhoL_le ℓ) (by linarith [hκ ℓ])
    _ = _ := by ring

/-- **Theorem B1(iii), upper bound (deterministic part).** For every budget-feasible `r^P`
(`r^P_ℓ ≤ m_ℓ`, `|r^P|_w ≤ P`), if every `ρ_ℓ ≥ 1` and `κ ≥ max_ℓ 1/(2α_ℓ − 1)`:
`F̄(r^E) ≤ ∑_ℓ T̄_ℓ(r^P_ℓ) + 256 (2 + κ) U₀ + v̄_rej`. -/
theorem B1iii_upper {P κ : ℝ} (hP : 0 ≤ P) (hκ : ∀ ℓ, 1 / (2 * E.α ℓ - 1) ≤ κ)
    (h1 : ∀ ℓ, 1 ≤ E.rhoL ℓ) (rP : ι → ℕ) (hrP : E.toProblem.Feasible rP)
    (hcP : E.toProblem.cost rP ≤ P) :
    E.toProblem.F (E.rE P) ≤
      ∑ ℓ, E.toProblem.tail ℓ (rP ℓ) + 256 * (2 + κ) * E.U0 + E.toProblem.vRej P := by
  set A := E.toProblem
  have he : ∀ ℓ i, 0 ≤ A.e ℓ i := fun ℓ i => by
    change 0 ≤ E.energy ℓ i
    have := E.C_pos ℓ; unfold energy; positivity
  set r := fun ℓ => min (rP ℓ) (E.r0 ℓ)
  have hr : A.Feasible r := fun ℓ => (min_le_left _ _).trans (hrP ℓ)
  have hcr : A.cost r ≤ P := (A.cost_mono fun ℓ => min_le_left _ _).trans hcP
  have h1' := (A.B1i_near P hP).2 r hr hcr
  have h2 := A.F_min_le he rP E.r0
  have h3 := E.F_r0_le hκ h1
  change A.F (A.rG P) ≤ _
  linarith

/-- **Theorem B1(iii), upper bound, with the paper's constant**
`K_α = 256 (2 + max_ℓ 1/(2α_ℓ − 1))`. -/
theorem B1iii_upper_max [Nonempty ι] {P : ℝ} (hP : 0 ≤ P) (h1 : ∀ ℓ, 1 ≤ E.rhoL ℓ)
    (rP : ι → ℕ) (hrP : E.toProblem.Feasible rP) (hcP : E.toProblem.cost rP ≤ P) :
    E.toProblem.F (E.rE P) ≤ ∑ ℓ, E.toProblem.tail ℓ (rP ℓ) +
      256 * (2 + univ.sup' univ_nonempty (fun ℓ => 1 / (2 * E.α ℓ - 1))) * E.U0 +
        E.toProblem.vRej P :=
  E.B1iii_upper hP (fun ℓ => le_sup' (fun ℓ => 1 / (2 * E.α ℓ - 1)) (mem_univ ℓ)) h1 rP hrP hcP

end Envelope

end LoraRank
