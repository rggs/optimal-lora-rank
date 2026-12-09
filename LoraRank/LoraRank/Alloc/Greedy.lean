import LoraRank.Alloc.Defs

/-!
# The greedy allocation of Theorem B1(i)

Paper: "List the items with ρ > 0 by decreasing density, breaking ties by (ℓ, i)
lexicographically. Take them in that order while the total weight stays at most P, and stop at
the first item that does not fit (the *rejected* item, if any)."

Formalization. Let `pos` be the items of positive density, ordered by `key`. For `a ∈ pos`,
`cumW a` is the total weight of the positive items up to and including `a` in that order: the
weight greedy has spent after taking `a`, *provided* it took everything before `a`. Since `cumW`
is monotone along the order, "take while the total stays ≤ P, stop at the first that does not
fit" selects exactly

  `greedy P = {a ∈ pos : cumW a ≤ P}`,

and the rejected item is the first (smallest-key) `a ∈ pos` with `cumW a > P`. `rG P ℓ` counts
the items taken from layer `ℓ`; `greedy_mem_iff` shows the selection in each layer is the
prefix `{0, …, rG P ℓ − 1}`. `μ P` is the rejected item's density and `vRej P` its value (both
`0` if nothing is rejected).
-/

open Finset

namespace LoraRank

namespace AllocProblem

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A : AllocProblem ι)

/-- Items of positive density (`ρ > 0`); only these are listed by the greedy rule. -/
noncomputable def pos : Finset (Item ι) := A.items.filter (0 < A.dens ·)

/-- Cumulative weight of the positive items up to and including `a` in greedy order. -/
noncomputable def cumW (a : Item ι) : ℝ := ∑ c ∈ A.pos.filter (A.key · ≤ A.key a), A.w c.1

variable (P : ℝ)

/-- The greedy selection: positive items whose cumulative weight fits in the budget `P`. -/
noncomputable def greedy : Finset (Item ι) := A.pos.filter (A.cumW · ≤ P)

/-- Positive items that do not fit; the first of them (in greedy order) is the rejected item. -/
noncomputable def overSet : Finset (Item ι) := A.pos.filter (P < A.cumW ·)

/-- Greedy rejects an item, i.e. some positive item does not fit. -/
def Rejects : Prop := (A.overSet P).Nonempty

/-- The rejected item: the first positive item, in greedy order, that does not fit. -/
noncomputable def rej (h : A.Rejects P) : Item ι :=
  (exists_min_image (A.overSet P) A.key h).choose

/-- The rejected item's density `μ` (`0` if nothing is rejected). -/
noncomputable def μ : ℝ := by
  classical exact if h : A.Rejects P then A.dens (A.rej P h) else 0

/-- The rejected item's value `v_rej` (`0` if nothing is rejected). -/
noncomputable def vRej : ℝ := by
  classical exact if h : A.Rejects P then A.val (A.rej P h) else 0

/-- `r^G_ℓ`: the number of items greedy takes from layer `ℓ`. -/
noncomputable def rG (ℓ : ι) : ℕ := by
  classical exact ((range (A.m ℓ)).filter fun i => (⟨ℓ, i⟩ : Item ι) ∈ A.greedy P).card

/-! ### Structure of the greedy selection -/

variable {A P}

lemma mem_pos {a : Item ι} : a ∈ A.pos ↔ a.2 < A.m a.1 ∧ 0 < A.dens a := by
  simp [pos]

lemma greedy_subset_pos : A.greedy P ⊆ A.pos := filter_subset _ _

lemma greedy_subset_items : A.greedy P ⊆ A.items :=
  (greedy_subset_pos).trans (filter_subset _ _)

lemma mem_greedy {a : Item ι} : a ∈ A.greedy P ↔ a ∈ A.pos ∧ A.cumW a ≤ P := mem_filter

lemma mem_overSet {a : Item ι} : a ∈ A.overSet P ↔ a ∈ A.pos ∧ P < A.cumW a := mem_filter

/-- `cumW` is monotone along the greedy order. -/
lemma cumW_mono {a b : Item ι} (h : A.key a ≤ A.key b) : A.cumW a ≤ A.cumW b :=
  sum_le_sum_of_subset_of_nonneg
    (fun c hc => by
      rw [mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.trans h⟩)
    (fun c _ _ => (A.w_pos c.1).le)

/-- The greedy selection is an initial segment of the positive items. -/
lemma mem_greedy_of_key_le {a b : Item ι} (hb : b ∈ A.greedy P) (ha : a ∈ A.pos)
    (h : A.key a ≤ A.key b) : a ∈ A.greedy P :=
  mem_greedy.2 ⟨ha, (cumW_mono h).trans (mem_greedy.1 hb).2⟩

lemma rej_spec (h : A.Rejects P) :
    A.rej P h ∈ A.overSet P ∧ ∀ b ∈ A.overSet P, A.key (A.rej P h) ≤ A.key b :=
  (exists_min_image (A.overSet P) A.key h).choose_spec

lemma rej_mem_pos (h : A.Rejects P) : A.rej P h ∈ A.pos :=
  (mem_overSet.1 (rej_spec h).1).1

lemma rej_not_mem_greedy (h : A.Rejects P) : A.rej P h ∉ A.greedy P := fun hg =>
  absurd (mem_greedy.1 hg).2 (not_le.2 (mem_overSet.1 (rej_spec h).1).2)

/-- Every taken item precedes the rejected item. -/
lemma key_lt_rej (h : A.Rejects P) {a : Item ι} (ha : a ∈ A.greedy P) :
    A.key a < A.key (A.rej P h) := by
  by_contra hc
  exact rej_not_mem_greedy h (mem_greedy_of_key_le ha (rej_mem_pos h) (not_lt.1 hc))

/-- Every positive item preceding the rejected item is taken. -/
lemma mem_greedy_of_key_lt_rej (h : A.Rejects P) {a : Item ι} (ha : a ∈ A.pos)
    (hk : A.key a < A.key (A.rej P h)) : a ∈ A.greedy P := by
  by_contra hc
  have : a ∈ A.overSet P := mem_overSet.2 ⟨ha, not_le.1 fun h' => hc (mem_greedy.2 ⟨ha, h'⟩)⟩
  exact absurd ((rej_spec h).2 a this) (not_le.2 hk)

lemma μ_of_rejects (h : A.Rejects P) : A.μ P = A.dens (A.rej P h) := by
  simp [μ, h]

lemma μ_of_not_rejects (h : ¬ A.Rejects P) : A.μ P = 0 := by
  simp [μ, h]

lemma vRej_of_rejects (h : A.Rejects P) : A.vRej P = A.val (A.rej P h) := by
  simp [vRej, h]

lemma vRej_of_not_rejects (h : ¬ A.Rejects P) : A.vRej P = 0 := by
  simp [vRej, h]

lemma μ_nonneg : 0 ≤ A.μ P := by
  by_cases h : A.Rejects P
  · rw [μ_of_rejects h]; exact ((mem_pos.1 (rej_mem_pos h)).2).le
  · rw [μ_of_not_rejects h]

lemma vRej_nonneg : 0 ≤ A.vRej P := by
  by_cases h : A.Rejects P
  · rw [vRej_of_rejects h, val_eq_mul_dens]
    exact mul_nonneg (A.w_pos _).le ((mem_pos.1 (rej_mem_pos h)).2).le
  · rw [vRej_of_not_rejects h]

/-- Taken items have density at least `μ`. -/
lemma μ_le_dens_of_mem_greedy {a : Item ι} (ha : a ∈ A.greedy P) : A.μ P ≤ A.dens a := by
  by_cases h : A.Rejects P
  · rw [μ_of_rejects h]; exact A.dens_le_of_key_le (key_lt_rej h ha).le
  · rw [μ_of_not_rejects h]; exact ((mem_pos.1 (greedy_subset_pos ha)).2).le

/-- Items not taken have density at most `μ`. -/
lemma dens_le_μ_of_not_mem_greedy {a : Item ι} (ha : a ∈ A.items) (hg : a ∉ A.greedy P) :
    A.dens a ≤ A.μ P := by
  by_cases hp : 0 < A.dens a
  · have hapos : a ∈ A.pos := mem_filter.2 ⟨ha, hp⟩
    have hover : a ∈ A.overSet P :=
      mem_overSet.2 ⟨hapos, not_le.1 fun h' => hg (mem_greedy.2 ⟨hapos, h'⟩)⟩
    have h : A.Rejects P := ⟨a, hover⟩
    rw [μ_of_rejects h]
    exact A.dens_le_of_key_le ((rej_spec h).2 a hover)
  · exact (not_lt.1 hp).trans μ_nonneg

/-- Within a layer, the greedy selection is downward closed. -/
lemma mem_greedy_of_le {ℓ : ι} {i j : ℕ} (hij : i ≤ j) (hj : (⟨ℓ, j⟩ : Item ι) ∈ A.greedy P) :
    (⟨ℓ, i⟩ : Item ι) ∈ A.greedy P := by
  have hjpos := mem_pos.1 (greedy_subset_pos hj)
  refine mem_greedy_of_key_le hj (mem_pos.2 ⟨lt_of_le_of_lt hij hjpos.1, ?_⟩) (A.key_le_of_le hij)
  exact hjpos.2.trans_le (A.dens_anti hij)

/-- A downward-closed predicate on `{0, …, m−1}` holds exactly below its count. -/
lemma downClosed_iff_lt_card {p : ℕ → Prop} [DecidablePred p] {m : ℕ}
    (hp : ∀ i j, i ≤ j → p j → p i) {i : ℕ} (hi : i < m) :
    p i ↔ i < ((range m).filter p).card := by
  constructor
  · intro h
    have : range (i + 1) ⊆ (range m).filter p := fun j hj => by
      rw [mem_range] at hj
      exact mem_filter.2 ⟨mem_range.2 (by omega), hp j i (by omega) h⟩
    simpa using card_le_card this
  · intro h
    by_contra hn
    have : (range m).filter p ⊆ range i := fun j hj => by
      rw [mem_filter] at hj
      exact mem_range.2 (not_le.1 fun hij => hn (hp i j hij hj.2))
    have := card_le_card this
    simp at this
    omega

/-- **The greedy selection is a prefix in every layer:** `(ℓ, i)` is taken iff `i < r^G_ℓ`. -/
theorem greedy_mem_iff {ℓ : ι} {i : ℕ} : (⟨ℓ, i⟩ : Item ι) ∈ A.greedy P ↔ i < A.rG P ℓ := by
  classical
  by_cases hi : i < A.m ℓ
  · rw [rG]
    convert downClosed_iff_lt_card (p := fun i => (⟨ℓ, i⟩ : Item ι) ∈ A.greedy P)
      (fun i j hij hj => mem_greedy_of_le hij hj) hi
  · constructor
    · intro h; exact absurd (mem_pos.1 (greedy_subset_pos h)).1 hi
    · intro h
      exfalso
      have : A.rG P ℓ ≤ A.m ℓ := by
        rw [rG]; simpa using card_filter_le (range (A.m ℓ)) _
      omega

lemma rG_feasible : A.Feasible (A.rG P) := fun ℓ => by
  classical
  rw [rG]; simpa using card_filter_le (range (A.m ℓ)) _

/-- The items `a` with `a.2 < r^G_{a.1}` are exactly the greedy selection. -/
lemma items_filter_rG : A.items.filter (fun a => a.2 < A.rG P a.1) = A.greedy P := by
  ext ⟨ℓ, i⟩
  simp only [mem_filter]
  rw [← greedy_mem_iff]
  exact ⟨fun h => h.2, fun h => ⟨greedy_subset_items h, h⟩⟩

/-- `|r^G|_w` is the weight of the greedy selection. -/
lemma cost_rG : A.cost (A.rG P) = ∑ a ∈ A.greedy P, A.w a.1 := by
  rw [A.cost_eq _ rG_feasible, ← sum_filter, items_filter_rG]

/-- The value of `r^G` is the value of the greedy selection. -/
lemma selVal_rG : A.selVal (A.rG P) = ∑ a ∈ A.greedy P, A.val a := by
  rw [selVal, ← sum_filter, items_filter_rG]

/-- Greedy spends at most `P` (for `P ≥ 0`). -/
lemma cost_rG_le (hP : 0 ≤ P) : A.cost (A.rG P) ≤ P := by
  rw [cost_rG]
  rcases (A.greedy P).eq_empty_or_nonempty with h | h
  · simp [h, hP]
  · obtain ⟨g, hg, hmax⟩ := exists_max_image (A.greedy P) A.key h
    calc ∑ a ∈ A.greedy P, A.w a.1 ≤ A.cumW g :=
          sum_le_sum_of_subset_of_nonneg
            (fun c hc => mem_filter.2 ⟨greedy_subset_pos hc, hmax c hc⟩)
            (fun c _ _ => (A.w_pos c.1).le)
      _ ≤ P := (mem_greedy.1 hg).2

/-- When an item is rejected, it did not fit: `|r^G|_w + w_rej > P`. -/
lemma lt_cost_rG_add_w_rej (h : A.Rejects P) :
    P < A.cost (A.rG P) + A.w (A.rej P h).1 := by
  classical
  have hover := mem_overSet.1 (rej_spec h).1
  calc P < A.cumW (A.rej P h) := hover.2
    _ ≤ ∑ a ∈ insert (A.rej P h) (A.greedy P), A.w a.1 := by
        refine sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) (fun c _ _ => (A.w_pos c.1).le)
        rw [mem_filter] at hc
        rcases hc.2.lt_or_eq with hlt | heq
        · exact mem_insert_of_mem (mem_greedy_of_key_lt_rej h hc.1 hlt)
        · exact mem_insert.2 (Or.inl (A.key_injective heq))
    _ = A.cost (A.rG P) + A.w (A.rej P h).1 := by
        rw [sum_insert (rej_not_mem_greedy h), cost_rG, add_comm]

/-- The rejected item is the next direction of its layer: it is `(ℓ, r^G_ℓ)` (0-based). -/
lemma rej_eq (h : A.Rejects P) : (A.rej P h).2 = A.rG P (A.rej P h).1 := by
  have hapos := mem_pos.1 (rej_mem_pos h)
  set a := A.rej P h with ha_def
  apply le_antisymm
  · -- every earlier direction of the layer is taken
    by_contra hc
    have hlt : A.rG P a.1 < a.2 := not_le.1 hc
    have hmem : (⟨a.1, A.rG P a.1⟩ : Item ι) ∈ A.greedy P := by
      refine mem_greedy_of_key_lt_rej h (mem_pos.2 ⟨by simp; omega, ?_⟩) ?_
      · exact hapos.2.trans_le (A.dens_anti hlt.le)
      · refine lt_of_le_of_ne (A.key_le_of_le hlt.le) fun heq => ?_
        have h2 : A.rG P a.1 = a.2 := congrArg Sigma.snd (A.key_injective heq)
        omega
    exact lt_irrefl _ (greedy_mem_iff.1 hmem)
  · exact not_lt.1 fun hlt => rej_not_mem_greedy h (greedy_mem_iff.2 hlt)

end AllocProblem

end LoraRank
