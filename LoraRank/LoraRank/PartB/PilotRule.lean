import LoraRank.Alloc.Defs
import LoraRank.PartB.PilotSpectrum

/-!
# Proposition B4, Step 3 and item 1: the pilot rule is within a factor 4

Per layer `ℓ`, with noise floor `φ_ℓ = βw_ℓ`, true weighted singular values `s_{ℓ,i}` and pilot
singular values `ŝ_{ℓ,i}`, the pilot rule keeps `r̂_ℓ = #{i : ŝ_{ℓ,i}² ≥ βw_ℓ}` directions.

* `AllocProblem.F_eq_sum_ite`: `F(r) = ∑_ℓ ∑_i (φ_ℓ if i ≤ r_ℓ else s_{ℓ,i}²)`.
* `AllocProblem.F_isLeast`: `min_r F(r) = ∑_ℓ ∑_i min(s_{ℓ,i}², φ_ℓ)` (sorted energies).
* `pilot_term_le` (Step 3, termwise): from `η² ≤ (27/256) φ` and Step 2's sandwich, each term
  of `F(r̂)` is at most `4 min(s², φ)`.
* `B4_item1`: `F(r̂) ≤ 4 min_r F(r)`, given Step 2's sandwich and `η_ℓ² ≤ (27/256) βw_ℓ`.
* `B4_item1_matrix`: the same with Step 2 discharged (`pilot_spectrum_sandwich`): the hypotheses
  are `G_ℓ G_ℓᵀ ∈ [1/2, 3/2]` and `‖N_ℓ‖_op² ≤ (27/256) βw_ℓ`.

The paper's Step 3 rounds through 0.325, 0.55, 0.304, 3.29 and 1.88, 3.6. The Lean proof uses
`η ≤ 0.33 √φ` and gets `φ ≤ 3.35 s²` for kept directions and `s² < 3.54 φ` for dropped ones; both
are below 4, the constant claimed.
-/

open Finset
open scoped Matrix

namespace LoraRank

/-- A downward-closed filter of `range m` is an initial segment. -/
lemma filter_range_eq_range_card {p : ℕ → Prop} [DecidablePred p]
    (hp : ∀ i j, i ≤ j → p j → p i) (m : ℕ) :
    (range m).filter p = range ((range m).filter p).card := by
  induction m with
  | zero => simp
  | succ k ih =>
    by_cases hk : p k
    · have : (range (k + 1)).filter p = range (k + 1) :=
        filter_true_of_mem fun i hi => hp i k (by rw [mem_range] at hi; omega) hk
      rw [this, card_range]
    · rw [range_add_one, filter_insert, ite_eq_right hk]
      exact ih

lemma lt_card_filter_iff {p : ℕ → Prop} [DecidablePred p] (hp : ∀ i j, i ≤ j → p j → p i)
    {m i : ℕ} (hi : i < m) : i < ((range m).filter p).card ↔ p i := by
  rw [← mem_range, ← filter_range_eq_range_card hp, mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩

/-- **Proposition B4, Step 3 (termwise).** If `η² ≤ (27/256) φ` and
`s/√2 − η ≤ ŝ ≤ √(3/2) s + η`, the pilot's term (`φ` if `ŝ² ≥ φ`, else `s²`) is at most
`4 min(s², φ)`. -/
theorem pilot_term_le {s sh η φ : ℝ} (hφ : 0 < φ) (hs : 0 ≤ s) (hsh : 0 ≤ sh) (hη0 : 0 ≤ η)
    (hη : η ^ 2 ≤ 27 / 256 * φ) (hlo : 1 / √2 * s - η ≤ sh) (hhi : sh ≤ √(3 / 2) * s + η) :
    (if φ ≤ sh ^ 2 then φ else s ^ 2) ≤ 4 * min (s ^ 2) φ := by
  set t := √φ
  have ht0 : 0 < t := Real.sqrt_pos.2 hφ
  have htt : t ^ 2 = φ := Real.sq_sqrt hφ.le
  have hηt : η ≤ 33 / 100 * t := by
    rw [← pow_le_pow_iff_left₀ hη0 (by positivity) two_ne_zero]
    nlinarith
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  split_ifs with h
  · -- kept: `ŝ ≥ √φ`, so `√(3/2) s ≥ 0.67 √φ` and `φ ≤ 4 s²`
    have hsht : t ≤ sh := (pow_le_pow_iff_left₀ ht0.le hsh two_ne_zero).1 (htt ▸ h)
    have hu : √(3 / 2 : ℝ) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have h1 : 67 / 100 * t ≤ √(3 / 2) * s := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, hu] at h2
    have h3 : φ ≤ 4 * s ^ 2 := by nlinarith
    rcases min_cases (s ^ 2) φ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> linarith
  · -- dropped: `ŝ < √φ`, so `s/√2 < 1.33 √φ` and `s² ≤ 4 φ`
    have hsht : sh < t := (pow_lt_pow_iff_left₀ hsh ht0.le two_ne_zero).1 (htt ▸ not_le.1 h)
    have hv : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
    have h1 : 1 / √2 * s ≤ 133 / 100 * t := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, hv] at h2
    have h3 : s ^ 2 ≤ 4 * φ := by nlinarith
    rcases min_cases (s ^ 2) φ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> linarith

namespace AllocProblem

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A : AllocProblem ι)

/-- `F(r) = ∑_ℓ ∑_{i < m_ℓ} (βw_ℓ if i < r_ℓ else e_{ℓ,i})` for admissible `r`. -/
lemma F_eq_sum_ite (r : ι → ℕ) (hr : A.Feasible r) :
    A.F r = ∑ ℓ, ∑ i ∈ range (A.m ℓ), (if i < r ℓ then A.β * A.w ℓ else A.e ℓ i) := by
  rw [F, cost, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [← sum_range_add_sum_Ico _ (hr ℓ), tail,
    sum_congr rfl (fun i hi => ite_eq_left (mem_range.1 hi)),
    sum_congr rfl (fun i hi => ite_eq_right (not_lt.2 (mem_Ico.1 hi).1)), sum_const, card_range,
    nsmul_eq_mul]
  ring

/-- `F(r) ≥ ∑_ℓ ∑_i min(e_{ℓ,i}, βw_ℓ)`. -/
lemma sum_min_le_F (r : ι → ℕ) (hr : A.Feasible r) :
    ∑ ℓ, ∑ i ∈ range (A.m ℓ), min (A.e ℓ i) (A.β * A.w ℓ) ≤ A.F r := by
  rw [A.F_eq_sum_ite r hr]
  exact sum_le_sum fun ℓ _ => sum_le_sum fun i _ => by
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _

/-- **Closed form of the minimum** (Proposition B4, item 1):
`min_r F(r) = ∑_ℓ ∑_i min(e_{ℓ,i}, βw_ℓ)`, attained at `r_ℓ = #{i : e_{ℓ,i} > βw_ℓ}`. -/
theorem F_isLeast :
    IsLeast {x | ∃ r, A.Feasible r ∧ x = A.F r}
      (∑ ℓ, ∑ i ∈ range (A.m ℓ), min (A.e ℓ i) (A.β * A.w ℓ)) := by
  refine ⟨⟨fun ℓ => ((range (A.m ℓ)).filter fun i => A.β * A.w ℓ < A.e ℓ i).card,
    fun ℓ => (card_filter_le _ _).trans (card_range _).le, ?_⟩,
    fun _ ⟨r, hr, hx⟩ => hx ▸ A.sum_min_le_F r hr⟩
  rw [F_eq_sum_ite _ _ fun ℓ => (card_filter_le _ _).trans (card_range _).le]
  refine sum_congr rfl fun ℓ _ => sum_congr rfl fun i hi => ?_
  have hp : ∀ i j, i ≤ j → A.β * A.w ℓ < A.e ℓ j → A.β * A.w ℓ < A.e ℓ i :=
    fun i j hij h => h.trans_le (A.e_anti ℓ hij)
  have hiff := lt_card_filter_iff hp (mem_range.1 hi)
  split_ifs with h
  · exact min_eq_right (hiff.1 h).le
  · exact min_eq_left (not_lt.1 (mt hiff.2 h))

end AllocProblem

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Proposition B4, item 1 (deterministic, Steps 2–3).** Let `e_{ℓ,i} = s_{ℓ,i}²`, let the
pilot values `ŝ_{ℓ,i} ≥ 0` be sorted, and suppose `η_ℓ² ≤ (27/256) βw_ℓ` and Step 2's sandwich
`s/√2 − η_ℓ ≤ ŝ ≤ √(3/2) s + η_ℓ`. Then `r̂_ℓ = #{i : ŝ_{ℓ,i}² ≥ βw_ℓ}` is admissible and
`F(r̂) ≤ 4 F(r)` for every admissible `r`; the minimum of `F` is `∑∑ min(s², βw)`
(`AllocProblem.F_isLeast`). -/
theorem B4_item1 (A : AllocProblem ι) (s sh : ι → ℕ → ℝ) (η : ι → ℝ) (hβ : 0 < A.β)
    (he : ∀ ℓ i, A.e ℓ i = s ℓ i ^ 2) (hs : ∀ ℓ i, 0 ≤ s ℓ i) (hsh : ∀ ℓ i, 0 ≤ sh ℓ i)
    (hsha : ∀ ℓ, Antitone (sh ℓ)) (hη0 : ∀ ℓ, 0 ≤ η ℓ)
    (hη : ∀ ℓ, η ℓ ^ 2 ≤ 27 / 256 * (A.β * A.w ℓ))
    (hsand : ∀ ℓ i, 1 / √2 * s ℓ i - η ℓ ≤ sh ℓ i ∧ sh ℓ i ≤ √(3 / 2) * s ℓ i + η ℓ) :
    let rhat := fun ℓ => ((range (A.m ℓ)).filter fun i => A.β * A.w ℓ ≤ sh ℓ i ^ 2).card
    A.Feasible rhat ∧ ∀ r, A.Feasible r → A.F rhat ≤ 4 * A.F r := by
  intro rhat
  have hfeas : A.Feasible rhat := fun ℓ => (card_filter_le _ _).trans (card_range _).le
  refine ⟨hfeas, fun r hr => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.sum_min_le_F r hr) (by norm_num))
  rw [A.F_eq_sum_ite rhat hfeas, mul_sum]
  refine sum_le_sum fun ℓ _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hp : ∀ i j, i ≤ j → A.β * A.w ℓ ≤ sh ℓ j ^ 2 → A.β * A.w ℓ ≤ sh ℓ i ^ 2 :=
    fun i j hij h => h.trans (pow_le_pow_left₀ (hsh ℓ j) (hsha ℓ hij) 2)
  change (if i < ((range (A.m ℓ)).filter fun i => A.β * A.w ℓ ≤ sh ℓ i ^ 2).card then _ else _)
    ≤ _
  have hiff := lt_card_filter_iff hp (mem_range.1 hi)
  have key := pilot_term_le (mul_pos hβ (A.w_pos ℓ)) (hs ℓ i) (hsh ℓ i) (hη0 ℓ) (hη ℓ)
    (hsand ℓ i).1 (hsand ℓ i).2
  rw [← he] at key
  by_cases h : A.β * A.w ℓ ≤ sh ℓ i ^ 2
  · rw [ite_eq_left (hiff.2 h)]; rw [ite_eq_left h] at key; exact key
  · rw [ite_eq_right (mt hiff.1 h)]; rw [ite_eq_right h] at key; exact key

/-- **Proposition B4, item 1, matrix form.** Per layer, `M̂_ℓ = M*_ℓ G_ℓ + N_ℓ` with
`xᵀx/2 ≤ xᵀ(G_ℓ G_ℓᵀ)x ≤ 3xᵀx/2` and `‖N_ℓ‖_op² ≤ (27/256) βw_ℓ`, and the energies are
`e_{ℓ,i} = σᵢ(M*_ℓ)²`. Then the pilot rule `r̂_ℓ = #{i : σᵢ(M̂_ℓ)² ≥ βw_ℓ}` satisfies
`F(r̂) ≤ 4 F(r)` for every admissible `r`. -/
theorem B4_item1_matrix {k : Type*} [Fintype k] [DecidableEq k] {n : ι → Type*}
    [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)] (A : AllocProblem ι) (hβ : 0 < A.β)
    (Ms N : ∀ ℓ, Matrix k (n ℓ) ℝ) (G : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ)
    (he : ∀ ℓ i, A.e ℓ i = msv (Ms ℓ) i ^ 2)
    (hG : ∀ ℓ, ∀ x : n ℓ → ℝ, 1 / 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((G ℓ * (G ℓ)ᵀ) *ᵥ x) ∧
      x ⬝ᵥ ((G ℓ * (G ℓ)ᵀ) *ᵥ x) ≤ 3 / 2 * (x ⬝ᵥ x))
    (hη : ∀ ℓ, msv (N ℓ) 0 ^ 2 ≤ 27 / 256 * (A.β * A.w ℓ)) :
    let rhat := fun ℓ => ((range (A.m ℓ)).filter fun i =>
      A.β * A.w ℓ ≤ msv (Ms ℓ * G ℓ + N ℓ) i ^ 2).card
    A.Feasible rhat ∧ ∀ r, A.Feasible r → A.F rhat ≤ 4 * A.F r :=
  B4_item1 A (fun ℓ i => msv (Ms ℓ) i) (fun ℓ i => msv (Ms ℓ * G ℓ + N ℓ) i)
    (fun ℓ => msv (N ℓ) 0) hβ he (fun _ i => sv_nonneg _ i) (fun _ i => sv_nonneg _ i)
    (fun _ => sv_antitone _) (fun _ => sv_nonneg _ 0) hη
    (fun ℓ i => pilot_spectrum_sandwich (Ms ℓ) (G ℓ) (N ℓ) (hG ℓ) i)

end LoraRank
