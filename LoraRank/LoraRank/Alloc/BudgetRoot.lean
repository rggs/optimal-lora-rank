import LoraRank.Alloc.Envelope

/-!
# The budget root `τ_P` (Theorem B1(ii))

`g(τ) = ∑_ℓ w_ℓ min(m_ℓ, (C_ℓ²/(τw_ℓ))^{γ_ℓ})` is non-increasing and continuous on `(0, ∞)`,
and tends to `0` as `τ → ∞`. For `P > 0`, `τ_P = inf {τ > 0 : g(τ) ≤ P}` therefore satisfies:

* `g(τ) ≤ P` for every `τ > 0` with `τ ≥ τ_P` (`g_le_of_τP_le`);
* `g(τ_P) = P` whenever `τ_P > 0` (`g_τP_eq`).
-/

open Finset Filter Topology

namespace LoraRank

namespace Envelope

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (E : Envelope ι)

/-- `x_ℓ` is non-increasing on `(0, ∞)`. -/
lemma x_anti (ℓ : ι) {τ τ' : ℝ} (hτ : 0 < τ) (h : τ ≤ τ') : E.x ℓ τ' ≤ E.x ℓ τ := by
  have hw := E.w_pos ℓ
  have hτ' : 0 < τ' := hτ.trans_le h
  simp only [x]
  refine Real.rpow_le_rpow (by positivity) ?_ (E.γ_pos ℓ).le
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right h hw.le)

/-- `g` is non-increasing on `(0, ∞)`. -/
lemma g_anti {τ τ' : ℝ} (hτ : 0 < τ) (h : τ ≤ τ') : E.g τ' ≤ E.g τ :=
  sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (min_le_min le_rfl (E.x_anti ℓ hτ h)) (E.w_pos ℓ).le

/-- `g` is continuous at every `τ > 0`. -/
lemma g_continuousAt {τ : ℝ} (hτ : 0 < τ) : ContinuousAt E.g τ := by
  have hg : E.g = fun τ => ∑ ℓ, E.w ℓ * min (E.m ℓ : ℝ) (E.x ℓ τ) := rfl
  rw [hg]
  refine tendsto_finsetSum _ fun ℓ _ => ?_
  have hw := E.w_pos ℓ
  have hx : ContinuousAt (E.x ℓ) τ := by
    show ContinuousAt (fun τ => (E.C ℓ ^ 2 / (τ * E.w ℓ)) ^ E.γ ℓ) τ
    refine ContinuousAt.rpow_const ?_ (Or.inr (E.γ_pos ℓ).le)
    exact continuousAt_const.div (continuousAt_id.mul continuousAt_const)
      (mul_pos hτ hw).ne'
  have hmin : ContinuousAt (fun τ => min (E.m ℓ : ℝ) (E.x ℓ τ)) τ :=
    Filter.Tendsto.min (f := fun _ => (E.m ℓ : ℝ)) tendsto_const_nhds hx
  exact ContinuousAt.mul (f := fun _ => E.w ℓ) continuousAt_const hmin

/-- `g(τ) → 0` as `τ → ∞`. -/
lemma tendsto_g : Tendsto E.g atTop (𝓝 0) := by
  have : Tendsto E.g atTop (𝓝 (∑ ℓ : ι, E.w ℓ * min (E.m ℓ : ℝ) 0)) := by
    refine tendsto_finsetSum _ fun ℓ _ => ?_
    have hw := E.w_pos ℓ
    have h1 : Tendsto (fun τ => E.C ℓ ^ 2 / (τ * E.w ℓ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hw)
    have h2 : Tendsto (E.x ℓ) atTop (𝓝 0) := by
      have := h1.rpow_const (p := E.γ ℓ) (Or.inr (E.γ_pos ℓ).le)
      rwa [Real.zero_rpow (E.γ_pos ℓ).ne'] at this
    exact tendsto_const_nhds.mul (tendsto_const_nhds.min h2)
  simpa using this

/-- For `P > 0` the set `{τ > 0 : g(τ) ≤ P}` is nonempty. -/
lemma τP_set_nonempty {P : ℝ} (hP : 0 < P) : {τ | 0 < τ ∧ E.g τ ≤ P}.Nonempty := by
  obtain ⟨τ, hτ⟩ := ((E.tendsto_g.eventually (gt_mem_nhds hP)).and
    (eventually_gt_atTop 0)).exists
  exact ⟨τ, hτ.2, hτ.1.le⟩

lemma τP_set_bdd (P : ℝ) : BddBelow {τ | 0 < τ ∧ E.g τ ≤ P} := ⟨0, fun _ h => h.1.le⟩

lemma τP_nonneg (P : ℝ) : 0 ≤ E.τP P :=
  Real.sInf_nonneg fun _ h => h.1.le

lemma τbar_pos (P : ℝ) : 0 < E.τbar P := lt_max_of_lt_left E.β_pos

/-- **`g(τ) ≤ P` above `τ_P`.** For `P > 0` and `τ > 0` with `τ_P ≤ τ`. -/
theorem g_le_of_τP_le {P τ : ℝ} (hP : 0 < P) (hτ : 0 < τ) (h : E.τP P ≤ τ) : E.g τ ≤ P := by
  rcases h.lt_or_eq with hlt | heq
  · obtain ⟨τ', hτ', hτ'τ⟩ := exists_lt_of_csInf_lt (E.τP_set_nonempty hP) hlt
    exact (E.g_anti hτ'.1 hτ'τ.le).trans hτ'.2
  · -- `τ = τ_P > 0`: by continuity, `g(τ_P) > P` would contradict points of the set near `τ_P`
    subst heq
    by_contra hgt
    have hev := (E.g_continuousAt hτ).eventually (lt_mem_nhds (not_le.1 hgt))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨τ', hτ', hτ'lt⟩ :=
      exists_lt_of_csInf_lt (E.τP_set_nonempty hP) (lt_add_of_pos_right (E.τP P) hε)
    have hge : E.τP P ≤ τ' := csInf_le (E.τP_set_bdd P) hτ'
    have : dist τ' (E.τP P) < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    exact absurd hτ'.2 (not_le.2 (hball this))

/-- **`g(τ_P) = P`** whenever `τ_P > 0` (and `P > 0`). -/
theorem g_τP_eq {P : ℝ} (hP : 0 < P) (hpos : 0 < E.τP P) : E.g (E.τP P) = P := by
  refine le_antisymm (E.g_le_of_τP_le hP hpos le_rfl) ?_
  by_contra hlt
  have hev := (E.g_continuousAt hpos).eventually (gt_mem_nhds (not_le.1 hlt))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (ε / 2) (E.τP P / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hmem : E.τP P - δ ∈ {τ | 0 < τ ∧ E.g τ ≤ P} := by
    refine ⟨by linarith [min_le_right (ε / 2) (E.τP P / 2)], (hball ?_).le⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (ε / 2) (E.τP P / 2)]
  have := csInf_le (E.τP_set_bdd P) hmem
  change E.τP P ≤ E.τP P - δ at this
  linarith

end Envelope

end LoraRank
