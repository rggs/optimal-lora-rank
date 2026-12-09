import LoraRank.Alloc.BudgetRoot
import LoraRank.Alloc.TheoremB1i

/-!
# Theorem B1(ii): closed form of the envelope allocation

`r^E` is Theorem B1(i)'s greedy on the envelope energies `C_ℓ² i^{−2α_ℓ}`, with threshold
`τ* = β + μ`. With `τ_P = inf{τ > 0 : g(τ) ≤ P}` and `τ̄ = max(β, τ_P)`, assuming `P > 0`:

1. *Exact form*: `ρ⁺_ℓ(τ*) ≤ r^E_ℓ ≤ ρ_ℓ(τ*)` (`B1ii_item1`), with equality when no envelope
   direction sits at `τ*` (`B1ii_item1_eq`). If no *taken* item sits exactly at `τ*`, then
   `r^E_ℓ = ρ⁺_ℓ(τ*)` (`B1ii_item1_noTies`).
2. *Where the threshold sits*: `β ≤ τ* ≤ τ̄` (`B1ii_item2`).
3. *The formula is a lower bound*: `r^E_ℓ ≥ ρ̃_ℓ` (`B1ii_item3`), where
   `ρ̃_ℓ = min(m_ℓ, #{i : C_ℓ² i^{−2α_ℓ} ≥ τ_P w_ℓ ∧ C_ℓ² i^{−2α_ℓ} > β w_ℓ})` (`rhoTilde`);
   `ρ̃ = ρ(τ_P)` when `τ_P > β` and `ρ̃ = ρ⁺(β)` when `τ_P ≤ β`.
4. *Rounding gap*: with at least one layer, `∑_ℓ w_ℓ (r^E_ℓ − ρ̃_ℓ) < ∑_ℓ w_ℓ`, and `r^E = ρ̃`
   exactly when `τ_P ≤ β` (`B1ii_item4`).

Helpers: the `ρ⁺(τ̄)` forms (`B1ii_item3_rhoPlus`, `B1ii_item4_rhoPlus`, non-strict, D7) and
the floor forms for `τ_P > β` (`B1ii_item3_floor`, `B1ii_item4_floor`).

Plus the common-α closed form of the continuous solution (`B1ii_commonAlpha`).
-/

open Finset

namespace LoraRank

namespace Envelope

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (E : Envelope ι)

lemma τstar_pos (P : ℝ) : 0 < E.τstar P :=
  add_pos_of_pos_of_nonneg E.β_pos E.toProblem.μ_nonneg

/-- `∑_{a ∈ items, p a} w_a = ∑_ℓ w_ℓ · #{i < m_ℓ : p (ℓ, i)}`. -/
lemma sum_w_filter (p : Item ι → Prop) [DecidablePred p] :
    ∑ c ∈ E.toProblem.items.filter p, E.w c.1 =
      ∑ ℓ, E.w ℓ * ((range (E.m ℓ)).filter fun i => p ⟨ℓ, i⟩).card := by
  rw [sum_filter, AllocProblem.items, sum_sigma]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  rw [mul_comm]
  rfl

/-- **Key step.** Every positive envelope item with energy at least `τ w` for some `τ ≥ τ̄` is
taken by greedy. The items with density at least `τ̄` come first in greedy order, and their
total weight is at most `∑_ℓ w_ℓ ρ_ℓ(τ̄) ≤ g(τ̄) ≤ P`. -/
theorem mem_greedy_of_ge {P τ : ℝ} (hP : 0 < P) (hτ : E.τbar P ≤ τ) {b : Item ι}
    (hb : b ∈ E.toProblem.pos) (hbτ : τ * E.w b.1 ≤ E.energy b.1 b.2) :
    b ∈ E.toProblem.greedy P := by
  classical
  set A := E.toProblem
  set t := E.τbar P
  have ht : 0 < t := E.τbar_pos P
  have hwb := E.w_pos b.1
  refine AllocProblem.mem_greedy.2 ⟨hb, ?_⟩
  -- every positive item preceding `b` has energy at least `t w`
  have hsub : A.pos.filter (A.key · ≤ A.key b) ⊆
      A.items.filter fun c => t * E.w c.1 ≤ E.energy c.1 c.2 := by
    intro c hc
    rw [mem_filter] at hc
    have hwc := E.w_pos c.1
    have hd := A.dens_le_of_key_le hc.2
    simp only [AllocProblem.dens] at hd
    change E.energy b.1 b.2 / E.w b.1 - E.β ≤ E.energy c.1 c.2 / E.w c.1 - E.β at hd
    have h1 : τ ≤ E.energy b.1 b.2 / E.w b.1 := (le_div_iff₀ hwb).2 hbτ
    refine mem_filter.2 ⟨(mem_filter.1 hc.1).1, ?_⟩
    exact (le_div_iff₀ hwc).1 (by linarith)
  calc A.cumW b
      ≤ ∑ c ∈ A.items.filter (fun c => t * E.w c.1 ≤ E.energy c.1 c.2), E.w c.1 :=
        sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => (E.w_pos c.1).le
    _ = ∑ ℓ, E.w ℓ * (E.rho ℓ t : ℝ) := by
        rw [E.sum_w_filter]
        exact sum_congr rfl fun ℓ _ => by rw [E.card_le_energy ℓ ht]
    _ ≤ E.g t := sum_le_sum fun ℓ _ =>
        mul_le_mul_of_nonneg_left (E.rho_le ℓ ht) (E.w_pos ℓ).le
    _ ≤ P := E.g_le_of_τP_le hP ht (le_max_right _ _)

/-- **Theorem B1(ii), item 1.** `ρ⁺_ℓ(τ*) ≤ r^E_ℓ ≤ ρ_ℓ(τ*)`: `r^E_ℓ = ρ_ℓ(τ*)` up to ties
at `τ*`. -/
theorem B1ii_item1 (P : ℝ) (ℓ : ι) :
    E.rhoPlus ℓ (E.τstar P) ≤ E.rE P ℓ ∧ E.rE P ℓ ≤ E.rho ℓ (E.τstar P) := by
  obtain ⟨h1, h2⟩ := E.toProblem.B1i_threshold P ℓ
  have hlt : ∀ i, E.toProblem.μ P < E.toProblem.dens ⟨ℓ, i⟩ ↔
      E.τstar P * E.w ℓ < E.energy ℓ i := fun i => E.toProblem.dens_lt_iff ⟨ℓ, i⟩ _
  have hle : ∀ i, E.toProblem.μ P ≤ E.toProblem.dens ⟨ℓ, i⟩ ↔
      E.τstar P * E.w ℓ ≤ E.energy ℓ i := fun i => E.toProblem.le_dens_iff ⟨ℓ, i⟩ _
  simp only [hlt, hle] at h1 h2
  rw [← E.card_lt_energy ℓ (E.τstar_pos P), ← E.card_le_energy ℓ (E.τstar_pos P)]
  exact ⟨h1, h2⟩

/-- **Theorem B1(ii), item 1, equality case (paper form, D8).** If no envelope direction of layer
`ℓ` sits exactly at `τ*` (`C_ℓ² i^{−2α_ℓ} ≠ τ* w_ℓ` for `i ≤ m_ℓ`), then
`ρ⁺_ℓ(τ*) = r^E_ℓ = ρ_ℓ(τ*)`. (When greedy rejects an item, that item sits at `τ*`, so in the
rejected layer this hypothesis fails; `B1ii_item1_noTies` is the sharper exact form.) -/
theorem B1ii_item1_eq (P : ℝ) (ℓ : ι)
    (hnt : ∀ i < E.m ℓ, E.energy ℓ i ≠ E.τstar P * E.w ℓ) :
    E.rhoPlus ℓ (E.τstar P) = E.rE P ℓ ∧ E.rE P ℓ = E.rho ℓ (E.τstar P) := by
  classical
  obtain ⟨h1, h2⟩ := E.B1ii_item1 P ℓ
  have heq : E.rho ℓ (E.τstar P) = E.rhoPlus ℓ (E.τstar P) := by
    rw [← E.card_lt_energy ℓ (E.τstar_pos P), ← E.card_le_energy ℓ (E.τstar_pos P)]
    congr 1
    refine Finset.filter_congr fun i hi => ⟨fun h => lt_of_le_of_ne h fun h' => ?_, le_of_lt⟩
    exact hnt i (Finset.mem_range.1 hi) h'.symm
  omega

/-- **Theorem B1(ii), item 1, without ties.** If no taken envelope item has density exactly
`μ`, then `r^E_ℓ = ρ⁺_ℓ(τ*)`. -/
theorem B1ii_item1_noTies (P : ℝ)
    (hnt : ∀ a ∈ E.toProblem.greedy P, E.toProblem.dens a ≠ E.toProblem.μ P) (ℓ : ι) :
    E.rE P ℓ = E.rhoPlus ℓ (E.τstar P) := by
  rw [← E.card_lt_energy ℓ (E.τstar_pos P)]
  exact E.toProblem.B1i_threshold_noTies P hnt ℓ

/-- **Theorem B1(ii), item 2.** `β ≤ τ* ≤ τ̄`. -/
theorem B1ii_item2 {P : ℝ} (hP : 0 < P) : E.β ≤ E.τstar P ∧ E.τstar P ≤ E.τbar P := by
  refine ⟨le_add_of_nonneg_right E.toProblem.μ_nonneg, ?_⟩
  by_cases h : E.toProblem.Rejects P
  · -- the rejected item is not taken, so its energy is below `τ̄ w`
    have hrej := AllocProblem.rej_mem_pos h
    rw [τstar, AllocProblem.μ_of_rejects h]
    by_contra hc
    set a := E.toProblem.rej P h
    have hwa := E.w_pos a.1
    have : E.τbar P * E.w a.1 ≤ E.energy a.1 a.2 := by
      have : E.τbar P < E.energy a.1 a.2 / E.w a.1 := by
        have hc' := not_le.1 hc
        simp only [AllocProblem.dens] at hc'
        change E.τbar P < E.β + (E.energy a.1 a.2 / E.w a.1 - E.β) at hc'
        linarith
      exact ((lt_div_iff₀ hwa).1 this).le
    exact AllocProblem.rej_not_mem_greedy h (E.mem_greedy_of_ge hP le_rfl hrej this)
  · rw [τstar, AllocProblem.μ_of_not_rejects h, add_zero]
    exact le_max_left _ _

/-- Items strictly above `τ̄` (or at `τ ≥ τ̄` with `τ > β`) are positive. -/
lemma mem_pos_of_lt {τ : ℝ} (hβ : E.β < τ) {ℓ : ι} {i : ℕ} (hi : i < E.m ℓ)
    (h : τ * E.w ℓ ≤ E.energy ℓ i) : (⟨ℓ, i⟩ : Item ι) ∈ E.toProblem.pos := by
  refine AllocProblem.mem_pos.2 ⟨hi, ?_⟩
  rw [AllocProblem.dens_pos_iff]
  change E.β * E.w ℓ < E.energy ℓ i
  nlinarith [E.w_pos ℓ]

/-- `r^E_ℓ ≥ ρ⁺_ℓ(τ̄)`: every direction strictly above `τ̄` is taken. (Helper for item 3.) -/
theorem B1ii_item3_rhoPlus {P : ℝ} (hP : 0 < P) (ℓ : ι) : E.rhoPlus ℓ (E.τbar P) ≤ E.rE P ℓ := by
  classical
  rw [← E.card_lt_energy ℓ (E.τbar_pos P), rE, AllocProblem.rG]
  refine card_le_card fun i hi => ?_
  rw [mem_filter, mem_range] at hi ⊢
  refine ⟨hi.1, E.mem_greedy_of_ge hP le_rfl ?_ hi.2.le⟩
  -- `C² i^{−2α} > τ̄ w ≥ β w`: positive density
  have hpos : (⟨ℓ, i⟩ : Item ι) ∈ E.toProblem.pos := by
    refine AllocProblem.mem_pos.2 ⟨hi.1, ?_⟩
    rw [AllocProblem.dens_pos_iff]
    change E.β * E.w ℓ < E.energy ℓ i
    have := mul_le_mul_of_nonneg_right (le_max_left E.β (E.τP P)) (E.w_pos ℓ).le
    exact lt_of_le_of_lt this hi.2
  exact hpos

/-- **Theorem B1(ii), item 3, floor form.** If `τ_P > β`, then `r^E_ℓ ≥ ρ_ℓ(τ̄)`. -/
theorem B1ii_item3_floor {P : ℝ} (hP : 0 < P) (hβ : E.β < E.τP P) (ℓ : ι) :
    E.rho ℓ (E.τbar P) ≤ E.rE P ℓ := by
  classical
  rw [← E.card_le_energy ℓ (E.τbar_pos P), rE, AllocProblem.rG]
  refine card_le_card fun i hi => ?_
  rw [mem_filter, mem_range] at hi ⊢
  have hτ : E.β < E.τbar P := lt_max_of_lt_right hβ
  exact ⟨hi.1, E.mem_greedy_of_ge hP le_rfl (E.mem_pos_of_lt hτ hi.1 hi.2) hi.2⟩

/-- `|r^E|_w ≤ P`. -/
lemma cost_rE_le {P : ℝ} (hP : 0 < P) : ∑ ℓ, E.w ℓ * (E.rE P ℓ : ℝ) ≤ P :=
  E.toProblem.cost_rG_le hP.le

/-- If `τ_P ≤ β`, nothing is rejected. -/
lemma not_rejects {P : ℝ} (hP : 0 < P) (h : E.τP P ≤ E.β) : ¬ E.toProblem.Rejects P := by
  intro hrej
  have h2 := (E.B1ii_item2 hP).2
  rw [τbar, max_eq_left h, τstar, AllocProblem.μ_of_rejects hrej] at h2
  have := (AllocProblem.mem_pos.1 (AllocProblem.rej_mem_pos hrej)).2
  linarith

/-- `∑_ℓ w_ℓ (r^E_ℓ − ρ⁺_ℓ(τ̄)) ≤ ∑_ℓ w_ℓ`; and if `τ_P ≤ β`, greedy takes exactly the
directions strictly above `β`: `r^E_ℓ = ρ⁺_ℓ(β)`. (Helper for item 4; with `ρ⁺` the inequality
cannot be made strict, see D7.) -/
theorem B1ii_item4_rhoPlus {P : ℝ} (hP : 0 < P) :
    ∑ ℓ, E.w ℓ * ((E.rE P ℓ : ℝ) - E.rhoPlus ℓ (E.τbar P)) ≤ ∑ ℓ, E.w ℓ ∧
      (E.τP P ≤ E.β → ∀ ℓ, E.rE P ℓ = E.rhoPlus ℓ E.β) := by
  have hexact : E.τP P ≤ E.β → ∀ ℓ, E.rE P ℓ = E.rhoPlus ℓ E.β := fun h ℓ => by
    rw [← E.card_lt_energy ℓ E.β_pos]
    exact (E.toProblem.B1i_nonbinding P hP.le (E.not_rejects hP h)).2 ℓ
  refine ⟨?_, hexact⟩
  have hW : 0 ≤ ∑ ℓ, E.w ℓ := sum_nonneg fun ℓ _ => (E.w_pos ℓ).le
  rcases le_or_gt (E.τP P) E.β with h | h
  · have hτ : E.τbar P = E.β := max_eq_left h
    rw [hτ]
    simp only [hexact h, sub_self, mul_zero, sum_const_zero]
    exact hW
  · have hτ : E.τbar P = E.τP P := max_eq_right h.le
    rw [hτ]
    have hg := E.g_τP_eq hP (E.β_pos.trans h)
    have hlow : P - ∑ ℓ, E.w ℓ ≤ ∑ ℓ, E.w ℓ * (E.rhoPlus ℓ (E.τP P) : ℝ) := by
      nth_rw 1 [← hg]
      rw [g, ← sum_sub_distrib]
      exact sum_le_sum fun ℓ _ => by
        have := mul_le_mul_of_nonneg_left (E.le_rhoPlus ℓ (E.τP P)) (E.w_pos ℓ).le
        linarith
    have hc := E.cost_rE_le hP
    simp only [mul_sub, sum_sub_distrib]
    linarith

/-- **Theorem B1(ii), item 4, floor form.** If `τ_P > β` (and there is at least one layer),
`∑_ℓ w_ℓ (r^E_ℓ − ρ_ℓ(τ̄)) < ∑_ℓ w_ℓ`. -/
theorem B1ii_item4_floor [Nonempty ι] {P : ℝ} (hP : 0 < P) (hβ : E.β < E.τP P) :
    ∑ ℓ, E.w ℓ * ((E.rE P ℓ : ℝ) - E.rho ℓ (E.τbar P)) < ∑ ℓ, E.w ℓ := by
  have hτ : E.τbar P = E.τP P := max_eq_right hβ.le
  rw [hτ]
  have hg := E.g_τP_eq hP (E.β_pos.trans hβ)
  have hlow : P - ∑ ℓ, E.w ℓ < ∑ ℓ, E.w ℓ * (E.rho ℓ (E.τP P) : ℝ) := by
    nth_rw 1 [← hg]
    rw [g, ← sum_sub_distrib]
    exact sum_lt_sum_of_nonempty univ_nonempty fun ℓ _ => by
      have := mul_lt_mul_of_pos_left (E.lt_rho ℓ (E.τP P)) (E.w_pos ℓ)
      linarith
  have hc := E.cost_rE_le hP
  simp only [mul_sub, sum_sub_distrib]
  linarith

/-! ### Items 3–4 with the paper's count `ρ̃` -/

/-- `ρ̃_ℓ = min(m_ℓ, #{i : C_ℓ² i^{−2α_ℓ} ≥ τ_P w_ℓ and C_ℓ² i^{−2α_ℓ} > β w_ℓ})`: the directions
at or above the budget level and strictly above the noise floor. Counting over `i < m_ℓ` is the
cap at `m_ℓ` (directions are 0-indexed here: direction `i` has energy `C_ℓ² (i+1)^{−2α_ℓ}`). -/
noncomputable def rhoTilde (P : ℝ) (ℓ : ι) : ℕ :=
  ((range (E.m ℓ)).filter fun i =>
    E.τP P * E.w ℓ ≤ E.energy ℓ i ∧ E.β * E.w ℓ < E.energy ℓ i).card

/-- If `τ_P > β`, then `ρ̃_ℓ = ρ_ℓ(τ_P)`. -/
lemma rhoTilde_of_lt {P : ℝ} (hβ : E.β < E.τP P) (ℓ : ι) :
    E.rhoTilde P ℓ = E.rho ℓ (E.τP P) := by
  rw [rhoTilde, ← E.card_le_energy ℓ (E.β_pos.trans hβ)]
  congr 1
  refine filter_congr fun i _ => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have := mul_lt_mul_of_pos_right hβ (E.w_pos ℓ)
  linarith

/-- If `τ_P ≤ β`, then `ρ̃_ℓ = ρ⁺_ℓ(β)`. -/
lemma rhoTilde_of_le {P : ℝ} (h : E.τP P ≤ E.β) (ℓ : ι) :
    E.rhoTilde P ℓ = E.rhoPlus ℓ E.β := by
  rw [rhoTilde, ← E.card_lt_energy ℓ E.β_pos]
  congr 1
  refine filter_congr fun i _ => ⟨fun h => h.2, fun h' => ⟨?_, h'⟩⟩
  have := mul_le_mul_of_nonneg_right h (E.w_pos ℓ).le
  linarith

/-- **Theorem B1(ii), item 3.** `r^E_ℓ ≥ ρ̃_ℓ` for every layer. -/
theorem B1ii_item3 {P : ℝ} (hP : 0 < P) (ℓ : ι) : E.rhoTilde P ℓ ≤ E.rE P ℓ := by
  rcases le_or_gt (E.τP P) E.β with h | h
  · have := E.B1ii_item3_rhoPlus hP ℓ
    rwa [τbar, max_eq_left h, ← E.rhoTilde_of_le h] at this
  · have := E.B1ii_item3_floor hP h ℓ
    rwa [τbar, max_eq_right h.le, ← E.rhoTilde_of_lt h] at this

/-- **Theorem B1(ii), item 4.** With at least one layer,
`∑_ℓ w_ℓ (r^E_ℓ − ρ̃_ℓ) < ∑_ℓ w_ℓ`, and `r^E = ρ̃` exactly when `τ_P ≤ β`. -/
theorem B1ii_item4 [Nonempty ι] {P : ℝ} (hP : 0 < P) :
    ∑ ℓ, E.w ℓ * ((E.rE P ℓ : ℝ) - E.rhoTilde P ℓ) < ∑ ℓ, E.w ℓ ∧
      (E.τP P ≤ E.β → ∀ ℓ, E.rE P ℓ = E.rhoTilde P ℓ) := by
  have hexact : E.τP P ≤ E.β → ∀ ℓ, E.rE P ℓ = E.rhoTilde P ℓ := fun h ℓ => by
    rw [E.rhoTilde_of_le h]
    exact (E.B1ii_item4_rhoPlus hP).2 h ℓ
  refine ⟨?_, hexact⟩
  rcases le_or_gt (E.τP P) E.β with h | h
  · simp only [hexact h, sub_self, mul_zero, sum_const_zero]
    exact sum_pos (fun ℓ _ => E.w_pos ℓ) univ_nonempty
  · have := E.B1ii_item4_floor hP h
    rw [τbar, max_eq_right h.le] at this
    simpa only [E.rhoTilde_of_lt h] using this

/-- **Theorem B1(ii), common-α closed form.** With a common exponent (`γ_ℓ = γ` for all `ℓ`),
a binding budget (`τ_P > 0`) and no layer capped at `τ_P` (`x_ℓ(τ_P) ≤ m_ℓ`),
`(C_ℓ²/(τ_P w_ℓ))^γ = P (C_ℓ²/w_ℓ)^γ / ∑_m w_m^{1−γ} C_m^{2γ}`. -/
theorem B1ii_commonAlpha {P γ : ℝ} (hP : 0 < P) (hγ : ∀ ℓ, E.γ ℓ = γ)
    (hpos : 0 < E.τP P) (hcap : ∀ ℓ, E.x ℓ (E.τP P) ≤ E.m ℓ) (ℓ : ι) :
    E.x ℓ (E.τP P) =
      P * (E.C ℓ ^ 2 / E.w ℓ) ^ γ / ∑ k, E.w k ^ (1 - γ) * E.C k ^ (2 * γ) := by
  set τ := E.τP P
  -- `x_k(τ) = (C_k²/w_k)^γ · (τ⁻¹)^γ`
  have hx : ∀ k, E.x k τ = (E.C k ^ 2 / E.w k) ^ γ * (τ⁻¹) ^ γ := fun k => by
    have := E.w_pos k
    rw [x, hγ, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  -- `w_k (C_k²/w_k)^γ = w_k^{1−γ} C_k^{2γ}`
  have hw : ∀ k, E.w k * (E.C k ^ 2 / E.w k) ^ γ = E.w k ^ (1 - γ) * E.C k ^ (2 * γ) := fun k => by
    have hwk := E.w_pos k
    have hCk := E.C_pos k
    rw [Real.div_rpow (by positivity) hwk.le, Real.rpow_sub hwk, Real.rpow_one,
      Real.rpow_mul hCk.le, Real.rpow_two]
    field_simp
  have hS : 0 < ∑ k, E.w k ^ (1 - γ) * E.C k ^ (2 * γ) := by
    have : Nonempty ι := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have hg := E.g_τP_eq hP hpos
      simp [g] at hg
      linarith
    exact sum_pos (fun k _ => mul_pos (Real.rpow_pos_of_pos (E.w_pos k) _)
      (Real.rpow_pos_of_pos (E.C_pos k) _)) univ_nonempty
  -- the budget equation `g(τ) = P` without caps
  have hgP : (τ⁻¹) ^ γ * ∑ k, E.w k ^ (1 - γ) * E.C k ^ (2 * γ) = P := by
    rw [← E.g_τP_eq hP hpos, g, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [min_eq_right (hcap k), hx, ← hw]
    ring
  rw [hx, eq_div_iff hS.ne', ← hgP]
  ring

end Envelope

end LoraRank
