import Mathlib

/-!
# Rank allocation across layers: the knapsack setup (Part B, §B1)

An *allocation problem* records, for each layer `ℓ`, the number of directions `m ℓ`, the
parameter cost per unit of rank `w ℓ`, and the energies `e ℓ i` of the weighted singular
directions, together with the per-parameter noise floor `β`.

Indexing is 0-based (see `notes/discrepancies.md`, C3): `e ℓ i` is the paper's `s_{ℓ,i+1}²`,
and the paper's item `(ℓ, i)` (1-based) is the Lean item `⟨ℓ, i - 1⟩`.

Main definitions (paper notation in brackets):
* `tail ℓ r`  — `T_ℓ(r) = ∑_{i>r} s_{ℓ,i}²`;
* `cost r`    — `|r|_w = ∑_ℓ w_ℓ r_ℓ`;
* `F r`       — `F(r) = ∑_ℓ T_ℓ(r_ℓ) + β |r|_w`;
* `val a`, `dens a` — item value `v = s² − βw` and density `ρ = s²/w − β`;
* `key a`     — the greedy order: decreasing density, ties broken by `(ℓ, i)` lexicographically.
-/

open Finset

namespace LoraRank

/-- Data of the rank-allocation problem of Theorem B1. Layers are indexed by a finite linearly
ordered type `ι`; `e ℓ i` is the energy `s_{ℓ,i+1}²` of the `(i+1)`-th weighted direction of
layer `ℓ` (non-increasing in `i`), `m ℓ = min(d_ℓ, k)`, `w ℓ = d_ℓ + k > 0`, `β ≥ 0`. -/
structure AllocProblem (ι : Type*) where
  /-- Number of directions of layer `ℓ` (`m_ℓ = min(d_ℓ, k)`). -/
  m : ι → ℕ
  /-- Parameters per unit of rank of layer `ℓ` (`w_ℓ = d_ℓ + k`). -/
  w : ι → ℝ
  /-- Energies: `e ℓ i = s_{ℓ,i+1}²`. -/
  e : ι → ℕ → ℝ
  /-- Noise floor per parameter (`β = 256σ²/n`). -/
  β : ℝ
  w_pos : ∀ ℓ, 0 < w ℓ
  β_nonneg : 0 ≤ β
  e_anti : ∀ ℓ, Antitone (e ℓ)

/-- Items `(ℓ, i)`: direction `i` (0-based) of layer `ℓ`. -/
abbrev Item (ι : Type*) := Σ _ : ι, ℕ

namespace AllocProblem

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A : AllocProblem ι)

/-- `T_ℓ(r) = ∑_{r ≤ i < m_ℓ} e ℓ i`, the tail of layer `ℓ` (paper: `∑_{i>r} s_{ℓ,i}²`). -/
def tail (ℓ : ι) (r : ℕ) : ℝ := ∑ i ∈ Ico r (A.m ℓ), A.e ℓ i

/-- Parameter count `|r|_w = ∑_ℓ w_ℓ r_ℓ`. -/
def cost (r : ι → ℕ) : ℝ := ∑ ℓ, A.w ℓ * r ℓ

/-- Allocation objective `F(r) = ∑_ℓ T_ℓ(r_ℓ) + β |r|_w`. -/
def F (r : ι → ℕ) : ℝ := ∑ ℓ, A.tail ℓ (r ℓ) + A.β * A.cost r

/-- Admissible ranks: `0 ≤ r_ℓ ≤ m_ℓ`. -/
def Feasible (r : ι → ℕ) : Prop := ∀ ℓ, r ℓ ≤ A.m ℓ

/-- All items `(ℓ, i)` with `i < m_ℓ`. -/
def items : Finset (Item ι) := univ.sigma fun ℓ => range (A.m ℓ)

/-- Item value `v_{ℓ,i} = s_{ℓ,i}² − β w_ℓ`. -/
def val (a : Item ι) : ℝ := A.e a.1 a.2 - A.β * A.w a.1

/-- Item density `ρ_{ℓ,i} = s_{ℓ,i}²/w_ℓ − β`. -/
noncomputable def dens (a : Item ι) : ℝ := A.e a.1 a.2 / A.w a.1 - A.β

/-- Greedy order key: an item comes earlier when its density is larger, and among equal
densities when `(ℓ, i)` is lexicographically smaller. Smaller key = earlier. -/
noncomputable def key (a : Item ι) : ℝᵒᵈ ×ₗ (ι ×ₗ ℕ) :=
  toLex (OrderDual.toDual (A.dens a), toLex (a.1, a.2))

/-- The value of selecting the first `r_ℓ` directions of each layer:
`∑_ℓ ∑_{i<r_ℓ} v_{ℓ,i}`, written as a sum over all items. -/
def selVal (r : ι → ℕ) : ℝ := ∑ a ∈ A.items, if a.2 < r a.1 then A.val a else 0

/-! ### Basic lemmas -/

@[simp] lemma mem_items {a : Item ι} : a ∈ A.items ↔ a.2 < A.m a.1 := by
  simp [items]

lemma val_eq_mul_dens (a : Item ι) : A.val a = A.w a.1 * A.dens a := by
  have := (A.w_pos a.1).ne'
  simp only [val, dens]
  field_simp

lemma dens_pos_iff (a : Item ι) : 0 < A.dens a ↔ A.β * A.w a.1 < A.e a.1 a.2 := by
  have := A.w_pos a.1
  simp only [dens, sub_pos, lt_div_iff₀ this]

lemma dens_lt_iff (a : Item ι) (μ : ℝ) :
    μ < A.dens a ↔ (A.β + μ) * A.w a.1 < A.e a.1 a.2 := by
  have := A.w_pos a.1
  simp only [dens, lt_sub_iff_add_lt', lt_div_iff₀ this]

lemma le_dens_iff (a : Item ι) (μ : ℝ) :
    μ ≤ A.dens a ↔ (A.β + μ) * A.w a.1 ≤ A.e a.1 a.2 := by
  have := A.w_pos a.1
  simp only [dens, le_sub_iff_add_le', le_div_iff₀ this]

/-- Within a layer, density is non-increasing in the index. -/
lemma dens_anti {ℓ : ι} {i j : ℕ} (h : i ≤ j) : A.dens ⟨ℓ, j⟩ ≤ A.dens ⟨ℓ, i⟩ := by
  simp only [dens]
  gcongr
  · exact (A.w_pos ℓ).le
  · exact A.e_anti ℓ h

lemma key_injective : Function.Injective A.key := by
  intro a b h
  have h2 := congrArg (fun x => ofLex (ofLex x).2) h
  simp only [key, ofLex_toLex] at h2
  rcases a with ⟨ℓ, i⟩; rcases b with ⟨ℓ', i'⟩
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  rfl

/-- Later in the greedy order means no larger density. -/
lemma dens_le_of_key_le {a b : Item ι} (h : A.key a ≤ A.key b) : A.dens b ≤ A.dens a := by
  have := Prod.Lex.monotone_fst _ _ h
  simpa [key] using this

/-- Larger density means earlier in the greedy order. -/
lemma key_lt_of_dens_lt {a b : Item ι} (h : A.dens b < A.dens a) : A.key a < A.key b := by
  simp only [key, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

/-- Within a layer, the greedy order agrees with the index order. -/
lemma key_le_of_le {ℓ : ι} {i j : ℕ} (h : i ≤ j) : A.key ⟨ℓ, i⟩ ≤ A.key ⟨ℓ, j⟩ := by
  rcases (A.dens_anti (ℓ := ℓ) h).lt_or_eq with hlt | heq
  · exact (A.key_lt_of_dens_lt hlt).le
  · simp only [key, Prod.Lex.toLex_le_toLex]
    exact Or.inr ⟨by rw [heq], Or.inr ⟨trivial, h⟩⟩

/-- `T_ℓ(0) − T_ℓ(r) = ∑_{i<r} e ℓ i` for `r ≤ m_ℓ`. -/
lemma tail_zero_sub {ℓ : ι} {r : ℕ} (hr : r ≤ A.m ℓ) :
    A.tail ℓ 0 - A.tail ℓ r = ∑ i ∈ range r, A.e ℓ i := by
  simp only [tail, ← range_eq_Ico]
  rw [← sum_range_add_sum_Ico _ hr]
  ring

/-- A sum over the first `r_ℓ` items of each layer, written over all items. -/
lemma sum_items_ite (r : ι → ℕ) (hr : A.Feasible r) (f : Item ι → ℝ) :
    (∑ a ∈ A.items, if a.2 < r a.1 then f a else 0) = ∑ ℓ, ∑ i ∈ range (r ℓ), f ⟨ℓ, i⟩ := by
  rw [items, sum_sigma]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (hr ℓ), h⟩⟩

/-- **Step 1 of Theorem B1(i).** `F(r) = ∑_ℓ T_ℓ(0) − ∑_ℓ ∑_{i ≤ r_ℓ} v_{ℓ,i}`. -/
lemma F_eq (r : ι → ℕ) (hr : A.Feasible r) : A.F r = ∑ ℓ, A.tail ℓ 0 - A.selVal r := by
  rw [selVal, A.sum_items_ite r hr]
  have h1 : ∑ ℓ, A.tail ℓ (r ℓ) = ∑ ℓ, A.tail ℓ 0 - ∑ ℓ, ∑ i ∈ range (r ℓ), A.e ℓ i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by rw [← A.tail_zero_sub (hr ℓ)]; ring
  have h2 : ∑ ℓ, ∑ i ∈ range (r ℓ), A.val ⟨ℓ, i⟩ =
      ∑ ℓ, ∑ i ∈ range (r ℓ), A.e ℓ i - A.β * A.cost r := by
    simp only [val, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, cost, mul_sum]
    congr 1
    exact sum_congr rfl fun ℓ _ => by ring
  rw [F, h1, h2]
  ring

/-- The cost of the first-`r_ℓ` selection, written over all items. -/
lemma cost_eq (r : ι → ℕ) (hr : A.Feasible r) :
    A.cost r = ∑ a ∈ A.items, if a.2 < r a.1 then A.w a.1 else 0 := by
  rw [A.sum_items_ite r hr]
  simp [cost, mul_comm]

end AllocProblem

end LoraRank
