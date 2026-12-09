import Mathlib

/-!
# Fractional knapsack: the LP bound behind Theorem B1(i), Step 3

Let `S ⊆ s` be a selection of items and `θ ≥ 0` a *price* such that every selected item has
density at least `θ` (`θ·w ≤ v`) and every unselected item has density at most `θ`
(`v ≤ θ·w`). Then every fractional selection `x ∈ [0,1]^s` satisfies

  `∑ v x ≤ ∑_S v + θ · (∑ w x − ∑_S w)`.

This is LP weak duality for the fractional knapsack, with dual price `θ`. Dantzig's (1957)
statement — that the density-ordered greedy, completed by a fraction of the first item that
does not fit, solves the LP — is the special case where `S` is the greedy prefix and `θ` is the
density of the first rejected item. The paper's two consequences are:

* capacity `Q = ∑_S w` (the capacity greedy uses): `LP(Q) ≤ val(S)`, so greedy is optimal;
* capacity `Q = P`: `LP(P) ≤ val(S) + θ·(P − ∑_S w) ≤ val(S) + v_rej`.
-/

open Finset

namespace LoraRank

/-- **Fractional knapsack bound (LP weak duality).** If `S ⊆ s`, every item of `S` has value at
least `θ` times its weight and every item of `s \ S` at most `θ` times its weight, then for every
`x ∈ [0,1]^s`: `∑_s v x ≤ ∑_S v + θ (∑_s w x − ∑_S w)`. -/
theorem fractional_knapsack_le {α : Type*} [DecidableEq α] {s S : Finset α} (hS : S ⊆ s)
    (v w x : α → ℝ) (θ : ℝ)
    (hin : ∀ a ∈ S, θ * w a ≤ v a) (hout : ∀ a ∈ s, a ∉ S → v a ≤ θ * w a)
    (hx0 : ∀ a ∈ s, 0 ≤ x a) (hx1 : ∀ a ∈ s, x a ≤ 1) :
    ∑ a ∈ s, v a * x a ≤ ∑ a ∈ S, v a + θ * (∑ a ∈ s, w a * x a - ∑ a ∈ S, w a) := by
  -- reduced values `v − θ w` are ≥ 0 on `S` and ≤ 0 off `S`
  have hS' : ∑ a ∈ S, (v a - θ * w a) * x a ≤ ∑ a ∈ S, (v a - θ * w a) :=
    sum_le_sum fun a ha => by
      have h0 : 0 ≤ v a - θ * w a := sub_nonneg.2 (hin a ha)
      simpa using mul_le_mul_of_nonneg_left (hx1 a (hS ha)) h0
  have hO : ∑ a ∈ s \ S, (v a - θ * w a) * x a ≤ 0 :=
    sum_nonpos fun a ha => by
      rw [mem_sdiff] at ha
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hout a ha.1 ha.2)) (hx0 a ha.1)
  have hsplit := sum_sdiff hS (f := fun a => (v a - θ * w a) * x a)
  have hexp : ∑ a ∈ s, (v a - θ * w a) * x a = ∑ a ∈ s, v a * x a - θ * ∑ a ∈ s, w a * x a := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  have hS2 : ∑ a ∈ S, (v a - θ * w a) = ∑ a ∈ S, v a - θ * ∑ a ∈ S, w a := by
    rw [sum_sub_distrib, mul_sum]
  linarith

/-- **LP bound at capacity `Q`.** Under the hypotheses of `fractional_knapsack_le`, with `θ ≥ 0`,
every fractional selection of total weight at most `Q` has value at most
`∑_S v + θ (Q − ∑_S w)`. -/
theorem fractional_knapsack_le_capacity {α : Type*} [DecidableEq α] {s S : Finset α}
    (hS : S ⊆ s) (v w x : α → ℝ) {θ Q : ℝ} (hθ : 0 ≤ θ)
    (hin : ∀ a ∈ S, θ * w a ≤ v a) (hout : ∀ a ∈ s, a ∉ S → v a ≤ θ * w a)
    (hx0 : ∀ a ∈ s, 0 ≤ x a) (hx1 : ∀ a ∈ s, x a ≤ 1) (hQ : ∑ a ∈ s, w a * x a ≤ Q) :
    ∑ a ∈ s, v a * x a ≤ ∑ a ∈ S, v a + θ * (Q - ∑ a ∈ S, w a) := by
  have := fractional_knapsack_le hS v w x θ hin hout hx0 hx1
  have : θ * (∑ a ∈ s, w a * x a - ∑ a ∈ S, w a) ≤ θ * (Q - ∑ a ∈ S, w a) :=
    mul_le_mul_of_nonneg_left (by linarith) hθ
  linarith

end LoraRank
