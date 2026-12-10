import Mathlib

/-!
# Nets of the unit ball (volumetric argument)

For a finite-dimensional real normed space `E` of dimension `d` and `ε ∈ (0, 1]`, the closed unit
ball has an `ε`-net `N` **inside the ball** with `|N| ≤ (3/ε)^d` (Vershynin, *HDP*, Cor. 4.2.13).
Used for the scale coordinates `t ∈ B^{L₊}` in Lemma B.N.

* `card_le_of_separated`: an `ε`-separated finite subset of the unit ball has at most
  `(1 + 2/ε)^d` points (disjoint balls of radius `ε/2` inside the ball of radius `1 + ε/2`).
* `exists_net_of_subset_ball`: a maximal separated subset of any `A ⊆ B(0,1)` is an `ε`-net
  of `A` inside `A` with at most `(1 + 2/ε)^d` points (also used for `LowRankNet`).
* `exists_ball_net`: the case `A = B(0,1)`, with `(3/ε)^d` for `ε ≤ 1`.
-/

open MeasureTheory Metric Module
open scoped ENNReal NNReal

namespace LoraRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Volumetric bound.** An `ε`-separated finite subset of the unit ball has at most
`(1 + 2/ε)^d` points. -/
theorem card_le_of_separated {ε : ℝ} (hε : 0 < ε) (C : Finset E) (hC : ∀ x ∈ C, ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ε < dist x y) :
    (C.card : ℝ) ≤ (1 + 2 / ε) ^ finrank ℝ E := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set μ : Measure E := Measure.addHaar
  set d := finrank ℝ E
  set V := μ (ball 0 1)
  have hV0 : V ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (C : Set E).PairwiseDisjoint fun x => ball x (ε / 2) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun z hzx hzy => ?_
    have h1 := hsep x hx y hy hxy
    have h2 : dist x y < ε := by
      calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          rw [mem_ball] at hzx hzy
          rw [dist_comm] at hzx
          exact add_lt_add hzx hzy
        _ = ε := by ring
    linarith
  have hsub : (⋃ x ∈ C, ball x (ε / 2)) ⊆ ball (0 : E) (1 + ε / 2) := by
    intro z hz
    simp only [Set.mem_iUnion, mem_ball] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    rw [mem_ball, dist_zero_right]
    calc ‖z‖ ≤ ‖x‖ + dist z x := by
          rw [dist_eq_norm]; linarith [norm_sub_norm_le z x]
      _ < 1 + ε / 2 := by linarith [hC x hx]
  have hmeas := measure_biUnion_finset (μ := μ) hdisj fun x _ => measurableSet_ball
  have hle := measure_mono (μ := μ) hsub
  rw [hmeas, Measure.addHaar_ball_of_pos μ _ (by positivity)] at hle
  simp_rw [Measure.addHaar_ball_of_pos μ _ (half_pos hε)] at hle
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hle
  have h2 := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have hpos : (0 : ℝ) < (ε / 2) ^ d := by positivity
  calc (C.card : ℝ) ≤ (1 + ε / 2) ^ d / (ε / 2) ^ d := by rw [le_div_iff₀ hpos]; exact h2
    _ = (1 + 2 / ε) ^ d := by
      rw [← div_pow]; congr 1; field_simp; ring

/-- **ε-net of a subset of the unit ball, inside the subset.** If `A` lies in the closed unit ball
and `ε > 0`, a maximal `ε`-separated subset of `A` is a finite `ε`-net of `A`, contained in `A`,
with at most `(1 + 2/ε)^d` points. -/
theorem exists_net_of_subset_ball {A : Set E} (hA : ∀ x ∈ A, ‖x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset E, (∀ y ∈ N, y ∈ A) ∧ (∀ x ∈ A, ∃ y ∈ N, ‖x - y‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (1 + 2 / ε) ^ finrank ℝ E := by
  classical
  set ε' : ℝ≥0 := ⟨ε, hε.le⟩
  set K : ℕ := ⌊(1 + 2 / ε) ^ finrank ℝ E⌋₊
  -- every finite separated subset of `A` has at most `K` points
  have hfin : ∀ t : Finset E, (t : Set E) ⊆ A → Metric.IsSeparated (ε' : ℝ≥0∞) (t : Set E) →
      t.card ≤ K := by
    intro t htA hsep
    apply Nat.le_floor
    refine card_le_of_separated hε t (fun x hx => hA x (htA hx)) fun x hx y hy hxy => ?_
    have : (ε' : ℝ≥0∞) < edist x y := hsep hx hy hxy
    rwa [edist_dist, ENNReal.coe_nnreal_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by exact ε'.2)] at this
  have hpack : Metric.packingNumber ε' A ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENat.natCast_ne_top K) ?_
    refine iSup₂_le fun C hCA => iSup_le fun hsep => ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨t, htC, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe (by rw [htc]; rfl)
    have hcard := hfin htf.toFinset (by simpa using htC.trans hCA)
      (by rw [Set.Finite.coe_toFinset]; exact hsep.mono htC)
    rw [Set.Finite.encard_eq_coe_toFinset_card htf] at htc
    have : htf.toFinset.card = K + 1 := by exact_mod_cast htc
    omega
  set C := Metric.maximalSeparatedSet ε' A
  have hCfin : C.Finite := by
    have := Metric.encard_maximalSeparatedSet hpack
    exact Set.encard_ne_top_iff.1 (this ▸ hpack)
  refine ⟨hCfin.toFinset, fun y hy => ?_, fun x hx => ?_, ?_⟩
  · exact Metric.maximalSeparatedSet_subset (Set.Finite.mem_toFinset hCfin |>.1 hy)
  · obtain ⟨y, hy, hxy⟩ := Metric.isCover_maximalSeparatedSet hpack (x := x) hx
    refine ⟨y, hCfin.mem_toFinset.2 hy, ?_⟩
    have : edist x y ≤ (ε' : ℝ≥0∞) := hxy
    rw [edist_dist, ENNReal.coe_nnreal_eq, ENNReal.ofReal_le_ofReal_iff (by exact ε'.2)] at this
    rw [← dist_eq_norm]; exact this
  · refine card_le_of_separated hε _ (fun y hy => ?_) fun x hx y hy hxy => ?_
    · exact hA y (Metric.maximalSeparatedSet_subset (hCfin.mem_toFinset.1 hy))
    · have : (ε' : ℝ≥0∞) < edist x y := Metric.isSeparated_maximalSeparatedSet (ε := ε')
        (A := A) (hCfin.mem_toFinset.1 hx) (hCfin.mem_toFinset.1 hy) hxy
      rwa [edist_dist, ENNReal.coe_nnreal_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (by exact ε'.2)] at this

/-- **ε-net of the unit ball inside the ball.** For `ε ∈ (0, 1]` there is a finite `N` in the
closed unit ball with every point of the ball within `ε` of `N` and `|N| ≤ (3/ε)^d`. -/
theorem exists_ball_net {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset E, (∀ y ∈ N, ‖y‖ ≤ 1) ∧ (∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (3 / ε) ^ finrank ℝ E := by
  obtain ⟨N, hN1, hN2, hN3⟩ :=
    exists_net_of_subset_ball (A := {x : E | ‖x‖ ≤ 1}) (fun x hx => hx) hε
  refine ⟨N, hN1, fun x hx => hN2 x hx, hN3.trans (pow_le_pow_left₀ (by positivity) ?_ _)⟩
  rw [show (1 : ℝ) + 2 / ε = (ε + 2) / ε by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) hε.le

end LoraRank
