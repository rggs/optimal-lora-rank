import LoraRank.Alloc.Greedy
import LoraRank.Alloc.Knapsack

/-!
# Theorem B1(i): the threshold allocation

For the allocation objective `F(r) = ∑_ℓ T_ℓ(r_ℓ) + β|r|_w` and the greedy-by-density
allocation `r^G` with budget `P` (see `LoraRank.Alloc.Greedy`):

1. *Threshold form* (`B1i_threshold`, `B1i_threshold_noTies`):
   `#{i : ρ_{ℓ,i} > μ} ≤ r^G_ℓ ≤ #{i : ρ_{ℓ,i} ≥ μ}`, and without ties
   `r^G_ℓ = #{i : s_{ℓ,i}² > (β + μ)w_ℓ}`.
2. *Exact at the budget it uses* (`B1i_exact`): `F(r^G) = min{F(r) : |r|_w ≤ |r^G|_w}`.
3. *Near-exact at the budget `P`* (`B1i_near`, `vRej_le`): `F(r^G) ≤ min_{ℛ_P} F + v_rej`, with
   `v_rej ≤ s²` of the next direction `r^G_ℓ + 1` of one layer.
4. *Non-binding budget* (`B1i_nonbinding`): if nothing is rejected, `r^G` minimizes `F` over
   `ℛ_P` and `r^G_ℓ = #{i : s_{ℓ,i}² > βw_ℓ}`.

The proof follows the paper. Step 1 (`F_eq`) rewrites `F` as a constant minus the total value
of a prefix selection. Step 2 is not needed separately: every rank vector is a 0/1 selection
already, so bounding all fractional selections bounds it too. Step 3 is the fractional knapsack
bound `fractional_knapsack_le` with the price `θ = μ`, the rejected item's density.
-/

open Finset

namespace LoraRank

namespace AllocProblem

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A : AllocProblem ι) (P : ℝ)

/-- **LP bound for prefix selections.** For every admissible `r`,
`∑_ℓ ∑_{i≤r_ℓ} v_{ℓ,i} ≤ val(greedy) + μ (|r|_w − |r^G|_w)`. -/
lemma selVal_le (r : ι → ℕ) (hr : A.Feasible r) :
    A.selVal r ≤ A.selVal (A.rG P) + A.μ P * (A.cost r - A.cost (A.rG P)) := by
  classical
  have key := fractional_knapsack_le (s := A.items) (S := A.greedy P) greedy_subset_items
    A.val (fun a => A.w a.1) (fun a => if a.2 < r a.1 then 1 else 0) (A.μ P)
    (fun a ha => by
      rw [val_eq_mul_dens, mul_comm]
      exact mul_le_mul_of_nonneg_left (μ_le_dens_of_mem_greedy ha) (A.w_pos _).le)
    (fun a ha hg => by
      rw [val_eq_mul_dens, mul_comm (A.μ P)]
      exact mul_le_mul_of_nonneg_left (dens_le_μ_of_not_mem_greedy ha hg) (A.w_pos _).le)
    (fun a _ => by split_ifs <;> norm_num)
    (fun a _ => by split_ifs <;> norm_num)
  have hv : ∑ a ∈ A.items, A.val a * (if a.2 < r a.1 then 1 else 0) = A.selVal r := by
    rw [selVal]; exact sum_congr rfl fun a _ => by split_ifs <;> simp
  have hw : ∑ a ∈ A.items, A.w a.1 * (if a.2 < r a.1 then 1 else 0) = A.cost r := by
    rw [A.cost_eq r hr]; exact sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [hv, hw, ← selVal_rG, ← cost_rG] at key
  exact key

/-- **Theorem B1(i), item 1 (threshold form).** For every layer `ℓ`,
`#{i : ρ_{ℓ,i} > μ} ≤ r^G_ℓ ≤ #{i : ρ_{ℓ,i} ≥ μ}`. -/
theorem B1i_threshold (ℓ : ι) :
    ((range (A.m ℓ)).filter fun i => A.μ P < A.dens ⟨ℓ, i⟩).card ≤ A.rG P ℓ ∧
      A.rG P ℓ ≤ ((range (A.m ℓ)).filter fun i => A.μ P ≤ A.dens ⟨ℓ, i⟩).card := by
  classical
  constructor
  · rw [rG]
    refine card_le_card fun i hi => ?_
    rw [mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_contra hg
    exact absurd (dens_le_μ_of_not_mem_greedy (by simpa using hi.1) hg) (not_le.2 hi.2)
  · rw [rG]
    refine card_le_card fun i hi => ?_
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, μ_le_dens_of_mem_greedy hi.2⟩

/-- **Theorem B1(i), item 1, without ties.** If no taken item has density exactly `μ`, then
`r^G_ℓ = #{i : s_{ℓ,i}² > (β + μ) w_ℓ}`. -/
theorem B1i_threshold_noTies (hnt : ∀ a ∈ A.greedy P, A.dens a ≠ A.μ P) (ℓ : ι) :
    A.rG P ℓ =
      ((range (A.m ℓ)).filter fun i => (A.β + A.μ P) * A.w ℓ < A.e ℓ i).card := by
  classical
  rw [rG]
  congr 1
  ext i
  simp only [mem_filter, and_congr_right_iff]
  intro hi
  rw [← A.dens_lt_iff ⟨ℓ, i⟩]
  constructor
  · intro hg
    exact lt_of_le_of_ne (μ_le_dens_of_mem_greedy hg) (hnt _ hg).symm
  · intro hlt
    by_contra hg
    exact absurd (dens_le_μ_of_not_mem_greedy (by simpa using hi) hg) (not_le.2 hlt)

/-- **Theorem B1(i), item 2 (exact at the budget it uses).**
`F(r^G) = min {F(r) : r admissible, |r|_w ≤ |r^G|_w}`. -/
theorem B1i_exact :
    IsLeast {x | ∃ r, A.Feasible r ∧ A.cost r ≤ A.cost (A.rG P) ∧ x = A.F r} (A.F (A.rG P)) := by
  refine ⟨⟨A.rG P, rG_feasible, le_rfl, rfl⟩, ?_⟩
  rintro x ⟨r, hr, hc, rfl⟩
  have h := A.selVal_le P r hr
  have : A.μ P * (A.cost r - A.cost (A.rG P)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos μ_nonneg (by linarith)
  rw [A.F_eq _ rG_feasible, A.F_eq r hr]
  linarith

/-- **Theorem B1(i), item 3 (near-exact at the budget `P`).** For `P ≥ 0`, `r^G` is feasible
for the budget and `F(r^G) ≤ F(r) + v_rej` for every admissible `r` with `|r|_w ≤ P`. -/
theorem B1i_near (hP : 0 ≤ P) :
    A.cost (A.rG P) ≤ P ∧
      ∀ r, A.Feasible r → A.cost r ≤ P → A.F (A.rG P) ≤ A.F r + A.vRej P := by
  refine ⟨cost_rG_le hP, fun r hr hc => ?_⟩
  have h := A.selVal_le P r hr
  -- the price times the spare capacity is at most the rejected item's value
  have hspare : A.μ P * (A.cost r - A.cost (A.rG P)) ≤ A.vRej P := by
    by_cases hrej : A.Rejects P
    · rw [μ_of_rejects hrej, vRej_of_rejects hrej, val_eq_mul_dens, mul_comm (A.w _)]
      have h1 := lt_cost_rG_add_w_rej hrej
      have h0 := (mem_pos.1 (rej_mem_pos hrej)).2.le
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    · rw [μ_of_not_rejects hrej, vRej_of_not_rejects hrej]; simp
  rw [A.F_eq _ rG_feasible, A.F_eq r hr]
  linarith

/-- **Theorem B1(i), item 3, the size of `v_rej`.** If an item is rejected, it is the next
direction `r^G_ℓ` (0-based; the paper's `r^G_ℓ + 1`) of some layer `ℓ`, and
`0 ≤ v_rej ≤ s²` of that direction. -/
theorem vRej_le (h : A.Rejects P) :
    ∃ ℓ, A.rG P ℓ < A.m ℓ ∧ 0 ≤ A.vRej P ∧ A.vRej P ≤ A.e ℓ (A.rG P ℓ) := by
  refine ⟨(A.rej P h).1, ?_, vRej_nonneg, ?_⟩
  · rw [← rej_eq h]; exact (mem_pos.1 (rej_mem_pos h)).1
  · rw [vRej_of_rejects h, val, ← rej_eq h]
    have := mul_nonneg A.β_nonneg (A.w_pos (A.rej P h).1).le
    linarith

/-- **Theorem B1(i), item 4 (non-binding budget).** If nothing is rejected (and `P ≥ 0`), `r^G`
minimizes `F` over `ℛ_P`, and `r^G_ℓ = #{i : s_{ℓ,i}² > β w_ℓ}`, Part A's rule layer by layer. -/
theorem B1i_nonbinding (hP : 0 ≤ P) (h : ¬ A.Rejects P) :
    IsLeast {x | ∃ r, A.Feasible r ∧ A.cost r ≤ P ∧ x = A.F r} (A.F (A.rG P)) ∧
      ∀ ℓ, A.rG P ℓ = ((range (A.m ℓ)).filter fun i => A.β * A.w ℓ < A.e ℓ i).card := by
  obtain ⟨hcost, hle⟩ := A.B1i_near P hP
  refine ⟨⟨⟨A.rG P, rG_feasible, hcost, rfl⟩, ?_⟩, fun ℓ => ?_⟩
  · rintro x ⟨r, hr, hc, rfl⟩
    simpa [vRej_of_not_rejects h] using hle r hr hc
  · have hnt : ∀ a ∈ A.greedy P, A.dens a ≠ A.μ P := fun a ha => by
      rw [μ_of_not_rejects h]
      exact (mem_pos.1 (greedy_subset_pos ha)).2.ne'
    simpa [μ_of_not_rejects h] using A.B1i_threshold_noTies P hnt ℓ

end AllocProblem

end LoraRank
