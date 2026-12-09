import LoraRank.Alloc.Greedy

/-!
# The power-law envelope (Theorem B1(ii)–(iii) setup)

Under (S3), layer `ℓ` has envelope singular values `C_ℓ i^{−α_ℓ}` (`1 ≤ i ≤ m_ℓ`). In 0-based
indexing the envelope energies are `e ℓ i = C_ℓ² (i+1)^{−2α_ℓ}`. Write `γ_ℓ = 1/(2α_ℓ)` and,
for a threshold `τ > 0`,

* `x ℓ τ = (C_ℓ²/(τ w_ℓ))^{γ_ℓ}`,
* `rho ℓ τ = min(m_ℓ, ⌊x⌋)`, the paper's `ρ_ℓ(τ)`, which counts directions with
  `C_ℓ² i^{−2α_ℓ} ≥ τ w_ℓ`;
* `rhoPlus ℓ τ = min(m_ℓ, ⌈x⌉ − 1)`, the strict count `ρ⁺_ℓ(τ)` of directions with
  `C_ℓ² i^{−2α_ℓ} > τ w_ℓ`;
* `g τ = ∑_ℓ w_ℓ min(m_ℓ, x ℓ τ)`, the capped continuous budget function.

The counting identities `card_le_energy` and `card_lt_energy` are exact (D1, ii-a).
-/

open Finset

namespace LoraRank

/-- Envelope data for Theorem B1(ii)–(iii): per-layer `m_ℓ`, `w_ℓ > 0`, `C_ℓ > 0`,
`α_ℓ > 1/2`, and the noise floor `β > 0`. -/
structure Envelope (ι : Type*) where
  m : ι → ℕ
  w : ι → ℝ
  C : ι → ℝ
  α : ι → ℝ
  β : ℝ
  w_pos : ∀ ℓ, 0 < w ℓ
  C_pos : ∀ ℓ, 0 < C ℓ
  α_gt : ∀ ℓ, 1 / 2 < α ℓ
  β_pos : 0 < β

namespace Envelope

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (E : Envelope ι)

/-- Envelope energy `C_ℓ² (i+1)^{−2α_ℓ}` (the paper's `C_ℓ² i^{−2α_ℓ}`, 1-based). -/
noncomputable def energy (ℓ : ι) (i : ℕ) : ℝ := E.C ℓ ^ 2 * ((i : ℝ) + 1) ^ (-(2 * E.α ℓ))

lemma two_α_pos (ℓ : ι) : 0 < 2 * E.α ℓ := by linarith [E.α_gt ℓ]

lemma energy_anti (ℓ : ι) : Antitone (E.energy ℓ) := fun i j hij => by
  simp only [energy]
  gcongr ?_ * ?_
  · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      (by linarith [E.two_α_pos ℓ])

/-- The envelope allocation problem: Theorem B1(i)'s problem with envelope energies. -/
noncomputable def toProblem : AllocProblem ι where
  m := E.m
  w := E.w
  e := E.energy
  β := E.β
  w_pos := E.w_pos
  β_nonneg := E.β_pos.le
  e_anti := E.energy_anti

/-- `γ_ℓ = 1/(2α_ℓ)`. -/
noncomputable def γ (ℓ : ι) : ℝ := 1 / (2 * E.α ℓ)

lemma γ_pos (ℓ : ι) : 0 < E.γ ℓ := by
  have := E.two_α_pos ℓ; simp only [γ]; positivity

/-- `x_ℓ(τ) = (C_ℓ²/(τ w_ℓ))^{γ_ℓ}`. -/
noncomputable def x (ℓ : ι) (τ : ℝ) : ℝ := (E.C ℓ ^ 2 / (τ * E.w ℓ)) ^ E.γ ℓ

lemma x_nonneg (ℓ : ι) {τ : ℝ} (hτ : 0 < τ) : 0 ≤ E.x ℓ τ := by
  have := E.w_pos ℓ; simp only [x]; positivity

/-- `ρ_ℓ(τ) = min(m_ℓ, ⌊x_ℓ(τ)⌋)`. -/
noncomputable def rho (ℓ : ι) (τ : ℝ) : ℕ := min (E.m ℓ) ⌊E.x ℓ τ⌋₊

/-- `ρ⁺_ℓ(τ) = min(m_ℓ, ⌈x_ℓ(τ)⌉ − 1)`, the strict count. -/
noncomputable def rhoPlus (ℓ : ι) (τ : ℝ) : ℕ := min (E.m ℓ) (⌈E.x ℓ τ⌉₊ - 1)

/-- The capped continuous budget function `g(τ) = ∑_ℓ w_ℓ min(m_ℓ, x_ℓ(τ))`. -/
noncomputable def g (τ : ℝ) : ℝ := ∑ ℓ, E.w ℓ * min (E.m ℓ : ℝ) (E.x ℓ τ)

/-- `τ_P = inf {τ > 0 : g(τ) ≤ P}` (which is `0` when `P` is at least the full capacity). -/
noncomputable def τP (P : ℝ) : ℝ := sInf {τ | 0 < τ ∧ E.g τ ≤ P}

/-- `τ̄ = max(β, τ_P)`. -/
noncomputable def τbar (P : ℝ) : ℝ := max E.β (E.τP P)

/-- The envelope greedy allocation `r^E` (Theorem B1(i)'s greedy on the envelope). -/
noncomputable abbrev rE (P : ℝ) : ι → ℕ := E.toProblem.rG P

/-- The envelope greedy's threshold `τ* = β + μ`. -/
noncomputable def τstar (P : ℝ) : ℝ := E.β + E.toProblem.μ P

/-! ### Exact counting (D1, ii-a) -/

/-- `τ w_ℓ ≤ C_ℓ² (i+1)^{−2α_ℓ} ⟺ i + 1 ≤ x_ℓ(τ)`. -/
lemma le_energy_iff (ℓ : ι) (i : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    τ * E.w ℓ ≤ E.energy ℓ i ↔ (i : ℝ) + 1 ≤ E.x ℓ τ := by
  have hw := E.w_pos ℓ
  have ht : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h2α := E.two_α_pos ℓ
  have htp : 0 < ((i : ℝ) + 1) ^ (2 * E.α ℓ) := Real.rpow_pos_of_pos ht _
  rw [x, γ, one_div, Real.le_rpow_inv_iff_of_pos ht.le (by positivity) h2α, energy,
    Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ htp, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- `τ w_ℓ < C_ℓ² (i+1)^{−2α_ℓ} ⟺ i + 1 < x_ℓ(τ)`. -/
lemma lt_energy_iff (ℓ : ι) (i : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    τ * E.w ℓ < E.energy ℓ i ↔ (i : ℝ) + 1 < E.x ℓ τ := by
  have hw := E.w_pos ℓ
  have ht : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h2α := E.two_α_pos ℓ
  have htp : 0 < ((i : ℝ) + 1) ^ (2 * E.α ℓ) := Real.rpow_pos_of_pos ht _
  rw [x, γ, one_div, Real.lt_rpow_inv_iff_of_pos ht.le (by positivity) h2α, energy,
    Real.rpow_neg ht.le, ← div_eq_mul_inv, lt_div_iff₀ htp, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **Counting identity.** `#{i : C_ℓ² i^{−2α_ℓ} ≥ τ w_ℓ} = min(m_ℓ, ⌊x_ℓ(τ)⌋) = ρ_ℓ(τ)`. -/
theorem card_le_energy (ℓ : ι) {τ : ℝ} (hτ : 0 < τ) :
    ((range (E.m ℓ)).filter fun i => τ * E.w ℓ ≤ E.energy ℓ i).card = E.rho ℓ τ := by
  rw [rho, ← card_range (min _ _)]
  congr 1
  ext i
  simp only [mem_filter, mem_range, E.le_energy_iff ℓ i hτ, lt_min_iff]
  rw [Nat.lt_iff_add_one_le (m := i) (n := ⌊_⌋₊), Nat.le_floor_iff (E.x_nonneg ℓ hτ)]
  push_cast
  rfl

/-- **Strict counting identity.** `#{i : C_ℓ² i^{−2α_ℓ} > τ w_ℓ} = min(m_ℓ, ⌈x_ℓ(τ)⌉ − 1)`. -/
theorem card_lt_energy (ℓ : ι) {τ : ℝ} (hτ : 0 < τ) :
    ((range (E.m ℓ)).filter fun i => τ * E.w ℓ < E.energy ℓ i).card = E.rhoPlus ℓ τ := by
  rw [rhoPlus, ← card_range (min _ _)]
  congr 1
  ext i
  simp only [mem_filter, mem_range, E.lt_energy_iff ℓ i hτ, lt_min_iff]
  have : i < ⌈E.x ℓ τ⌉₊ - 1 ↔ i + 1 < ⌈E.x ℓ τ⌉₊ := by omega
  rw [this, Nat.lt_ceil]
  push_cast
  rfl

/-- `ρ_ℓ(τ) ≤ min(m_ℓ, x_ℓ(τ))`, using `⌊x⌋ ≤ x`. -/
lemma rho_le (ℓ : ι) {τ : ℝ} (hτ : 0 < τ) : (E.rho ℓ τ : ℝ) ≤ min (E.m ℓ : ℝ) (E.x ℓ τ) := by
  rw [rho, Nat.cast_min]
  exact min_le_min le_rfl (Nat.floor_le (E.x_nonneg ℓ hτ))

/-- `min(m_ℓ, x_ℓ(τ)) − 1 < ρ_ℓ(τ)`, using `⌊x⌋ > x − 1`. -/
lemma lt_rho (ℓ : ι) (τ : ℝ) : min (E.m ℓ : ℝ) (E.x ℓ τ) - 1 < E.rho ℓ τ := by
  rw [rho, Nat.cast_min]
  refine lt_min ?_ ?_
  · linarith [min_le_left (E.m ℓ : ℝ) (E.x ℓ τ)]
  · linarith [min_le_right (E.m ℓ : ℝ) (E.x ℓ τ), Nat.sub_one_lt_floor (E.x ℓ τ)]

/-- `min(m_ℓ, x_ℓ(τ)) − 1 ≤ ρ⁺_ℓ(τ)`, using `⌈x⌉ − 1 ≥ x − 1`. -/
lemma le_rhoPlus (ℓ : ι) (τ : ℝ) : min (E.m ℓ : ℝ) (E.x ℓ τ) - 1 ≤ E.rhoPlus ℓ τ := by
  have hc : E.x ℓ τ - 1 ≤ ((⌈E.x ℓ τ⌉₊ - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos ⌈E.x ℓ τ⌉₊ with h | h
    · have hx := Nat.ceil_eq_zero.1 h
      rw [h]; simp; linarith
    · rw [Nat.cast_sub h, Nat.cast_one]
      linarith [Nat.le_ceil (E.x ℓ τ)]
  rw [rhoPlus, Nat.cast_min]
  refine le_min ?_ ?_
  · linarith [min_le_left (E.m ℓ : ℝ) (E.x ℓ τ)]
  · linarith [min_le_right (E.m ℓ : ℝ) (E.x ℓ τ)]

end Envelope

end LoraRank
