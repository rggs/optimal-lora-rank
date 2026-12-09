import LoraRank.Alloc.WeightedAMGM

/-!
# Theorem B2: when a uniform rank is optimal

Common exponent `α > 1/2`, `γ = 1/(2α)`, `p = 2α − 1 > 0`, weights `a_ℓ > 0` (the paper's
`a_ℓ = C_ℓ²/(2α−1)`), widths `w_ℓ > 0`, `W = ∑ w_ℓ`, `S = ∑ a_ℓ^γ w_ℓ^{1−γ}`. Ranks are relaxed
to reals `r_ℓ > 0` that spend the whole budget, `∑ w_ℓ r_ℓ = P`. `Φ(r) = ∑ a_ℓ r_ℓ^{−p}`.

1. `B2_item1`: `Φ_opt = S^{2α} P^{−p}` is the minimum. It is attained exactly at
   `r*_ℓ = P (a_ℓ/w_ℓ)^γ / S`, equivalently (`B2_item1_prop`) exactly when
   `r_ℓ ∝ (a_ℓ/w_ℓ)^γ`. `rOpt_eq_B1ii`: `r*` is Theorem B1(ii)'s common-α allocation.
2. `B2_item2`: `Φ(P/W, …, P/W) = (∑ a_ℓ) W^p P^{−p}`.
3. `B2_item3`: `Φ_unif / Φ_opt = (∑ a)(∑ w)^{2α−1} / S^{2α} ≥ 1`, with equality iff
   `a_ℓ ∝ w_ℓ`.
4. `B2_item4`: allocations spending `P` have equal estimation terms `βP`, so the gap in
   `Φ + β|r|_w` is `Φ_unif − Φ_opt ≥ 0`.

The paper uses Hölder twice. Here both applications, with their equality cases, follow from
two-point weighted AM-GM (`LoraRank.Alloc.WeightedAMGM`).
-/

open Finset

namespace LoraRank

/-- Data for Theorem B2. -/
structure PowerAlloc (ι : Type*) where
  a : ι → ℝ
  w : ι → ℝ
  α : ℝ
  a_pos : ∀ ℓ, 0 < a ℓ
  w_pos : ∀ ℓ, 0 < w ℓ
  α_gt : 1 / 2 < α

namespace PowerAlloc

variable {ι : Type*} [Fintype ι] [Nonempty ι] (B : PowerAlloc ι)

/-- `p = 2α − 1`. -/
def p : ℝ := 2 * B.α - 1
/-- `γ = 1/(2α)`. -/
noncomputable def γ : ℝ := 1 / (2 * B.α)
/-- Envelope approximation bound `Φ(r) = ∑ a_ℓ r_ℓ^{−p}`. -/
noncomputable def Φ (r : ι → ℝ) : ℝ := ∑ ℓ, B.a ℓ * r ℓ ^ (-B.p)
/-- `S = ∑ a_ℓ^γ w_ℓ^{1−γ}`. -/
noncomputable def S : ℝ := ∑ ℓ, B.a ℓ ^ B.γ * B.w ℓ ^ (1 - B.γ)
/-- `W = ∑ w_ℓ`. -/
def W : ℝ := ∑ ℓ, B.w ℓ
/-- `∑ a_ℓ`. -/
def Asum : ℝ := ∑ ℓ, B.a ℓ
/-- The optimal split `r*_ℓ = P (a_ℓ/w_ℓ)^γ / S`. -/
noncomputable def rOpt (P : ℝ) (ℓ : ι) : ℝ := P * (B.a ℓ / B.w ℓ) ^ B.γ / B.S
/-- `Φ_opt = S^{2α} P^{−p}`. -/
noncomputable def Φopt (P : ℝ) : ℝ := B.S ^ (2 * B.α) * P ^ (-B.p)
/-- `Φ_unif = (∑ a) W^p P^{−p}`. -/
noncomputable def Φunif (P : ℝ) : ℝ := B.Asum * B.W ^ B.p * P ^ (-B.p)
/-- `r` is a positive real allocation spending exactly `P`. -/
def Spends (P : ℝ) (r : ι → ℝ) : Prop := (∀ ℓ, 0 < r ℓ) ∧ ∑ ℓ, B.w ℓ * r ℓ = P

/-! ### Exponent and positivity facts -/

lemma two_α_pos : 0 < 2 * B.α := by linarith [B.α_gt]
lemma p_pos : 0 < B.p := by simp only [p]; linarith [B.α_gt]
lemma γ_pos : 0 < B.γ := by have := B.two_α_pos; simp only [γ]; positivity
lemma γ_lt_one : B.γ < 1 := by
  simp only [γ]; rw [div_lt_one B.two_α_pos]; linarith [B.α_gt]
lemma two_α_mul_γ : 2 * B.α * B.γ = 1 := by
  have : B.α ≠ 0 := by linarith [B.α_gt]
  simp only [γ]; field_simp
lemma neg_p_eq : -B.p = 1 - 2 * B.α := by simp only [p]; ring

lemma S_pos : 0 < B.S :=
  sum_pos (fun ℓ _ => mul_pos (Real.rpow_pos_of_pos (B.a_pos ℓ) _)
    (Real.rpow_pos_of_pos (B.w_pos ℓ) _)) univ_nonempty
lemma W_pos : 0 < B.W := sum_pos (fun ℓ _ => B.w_pos ℓ) univ_nonempty
lemma Asum_pos : 0 < B.Asum := sum_pos (fun ℓ _ => B.a_pos ℓ) univ_nonempty

/-- `w (a/w)^γ = a^γ w^{1−γ}`. -/
lemma w_mul_rpow (ℓ : ι) : B.w ℓ * (B.a ℓ / B.w ℓ) ^ B.γ = B.a ℓ ^ B.γ * B.w ℓ ^ (1 - B.γ) := by
  have hw := B.w_pos ℓ
  have ha := B.a_pos ℓ
  rw [Real.div_rpow ha.le hw.le, Real.rpow_sub hw, Real.rpow_one]
  have : 0 < B.w ℓ ^ B.γ := Real.rpow_pos_of_pos hw _
  field_simp

lemma rOpt_pos {P : ℝ} (hP : 0 < P) (ℓ : ι) : 0 < B.rOpt P ℓ := by
  have := B.S_pos
  have := Real.rpow_pos_of_pos (div_pos (B.a_pos ℓ) (B.w_pos ℓ)) B.γ
  simp only [rOpt]; positivity

/-- `r*` spends exactly `P`. -/
lemma rOpt_spends {P : ℝ} (hP : 0 < P) : B.Spends P (B.rOpt P) := by
  refine ⟨B.rOpt_pos hP, ?_⟩
  have hS := B.S_pos
  have : ∑ ℓ, B.w ℓ * B.rOpt P ℓ = P / B.S * ∑ ℓ, B.w ℓ * (B.a ℓ / B.w ℓ) ^ B.γ := by
    rw [mul_sum]; exact sum_congr rfl fun ℓ _ => by simp only [rOpt]; ring
  rw [this]
  simp only [w_mul_rpow]
  rw [← S]
  field_simp

/-- `K = (P/S)^{2α}`. -/
noncomputable def K (P : ℝ) : ℝ := (P / B.S) ^ (2 * B.α)

lemma K_pos {P : ℝ} (hP : 0 < P) : 0 < B.K P :=
  Real.rpow_pos_of_pos (div_pos hP B.S_pos) _

/-- `a_ℓ r*_ℓ^{−p} = w_ℓ r*_ℓ / K`. -/
lemma a_mul_rOpt {P : ℝ} (hP : 0 < P) (ℓ : ι) :
    B.a ℓ * B.rOpt P ℓ ^ (-B.p) = B.w ℓ * B.rOpt P ℓ / B.K P := by
  have hw := B.w_pos ℓ
  have ha := B.a_pos ℓ
  have hS := B.S_pos
  have hr := B.rOpt_pos hP ℓ
  -- `r*^{2α} = K · (a/w)`
  have hpow : B.rOpt P ℓ ^ (2 * B.α) = B.K P * (B.a ℓ / B.w ℓ) := by
    have : B.rOpt P ℓ = P / B.S * (B.a ℓ / B.w ℓ) ^ B.γ := by simp only [rOpt]; ring
    rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      mul_comm B.γ, B.two_α_mul_γ, Real.rpow_one, K]
  rw [B.neg_p_eq, Real.rpow_sub hr, Real.rpow_one, hpow]
  have := B.K_pos hP
  field_simp

/-- `Φ_opt = P / K`. -/
lemma Φopt_eq {P : ℝ} (hP : 0 < P) : B.Φopt P = P / B.K P := by
  have hS := B.S_pos
  rw [Φopt, K, B.neg_p_eq, Real.rpow_sub hP, Real.rpow_one, Real.div_rpow hP.le hS.le]
  have : 0 < P ^ (2 * B.α) := Real.rpow_pos_of_pos hP _
  have : 0 < B.S ^ (2 * B.α) := Real.rpow_pos_of_pos hS _
  field_simp

/-- **Key identity.** For `r` spending `P`, with `t_ℓ = r_ℓ / r*_ℓ`,
`Φ(r) − Φ_opt = ∑_ℓ (w_ℓ r*_ℓ / K) (t_ℓ^{−p} + p t_ℓ − (1 + p))`, a sum of non-negative terms
by the tangent bound. -/
lemma Φ_sub_Φopt {P : ℝ} (hP : 0 < P) {r : ι → ℝ} (hr : B.Spends P r) :
    B.Φ r - B.Φopt P = ∑ ℓ, B.w ℓ * B.rOpt P ℓ / B.K P *
      ((r ℓ / B.rOpt P ℓ) ^ (-B.p) + B.p * (r ℓ / B.rOpt P ℓ) - (1 + B.p)) := by
  have hK := B.K_pos hP
  -- each term of `Φ(r)` in terms of `t`
  have hterm : ∀ ℓ, B.a ℓ * r ℓ ^ (-B.p) =
      B.w ℓ * B.rOpt P ℓ / B.K P * (r ℓ / B.rOpt P ℓ) ^ (-B.p) := fun ℓ => by
    have hro := B.rOpt_pos hP ℓ
    have : r ℓ = B.rOpt P ℓ * (r ℓ / B.rOpt P ℓ) := by field_simp
    conv_lhs => rw [this, Real.mul_rpow hro.le (div_pos (hr.1 ℓ) hro).le, ← mul_assoc,
      B.a_mul_rOpt hP]
  have hspend := (B.rOpt_spends hP).2
  have hsum : ∑ ℓ, B.w ℓ * B.rOpt P ℓ / B.K P *
      ((r ℓ / B.rOpt P ℓ) ^ (-B.p) + B.p * (r ℓ / B.rOpt P ℓ) - (1 + B.p)) =
      B.Φ r + B.p / B.K P * ∑ ℓ, B.w ℓ * r ℓ -
        (1 + B.p) / B.K P * ∑ ℓ, B.w ℓ * B.rOpt P ℓ := by
    rw [Φ, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [hterm]
    have hro := (B.rOpt_pos hP ℓ).ne'
    field_simp
  rw [hsum, hr.2, hspend, B.Φopt_eq hP]
  field_simp
  ring

/-- **Theorem B2, item 1.** `r*` spends `P` and attains `Φ_opt = S^{2α}P^{−p}`. Every
allocation spending `P` has `Φ(r) ≥ Φ_opt`, with equality iff `r = r*`. -/
theorem B2_item1 {P : ℝ} (hP : 0 < P) :
    B.Spends P (B.rOpt P) ∧ B.Φ (B.rOpt P) = B.Φopt P ∧
      ∀ r, B.Spends P r → B.Φopt P ≤ B.Φ r ∧ (B.Φ r = B.Φopt P ↔ r = B.rOpt P) := by
  have hK := B.K_pos hP
  -- the slack terms are non-negative, and zero iff `t_ℓ = 1`
  have hslack : ∀ r, B.Spends P r → ∀ ℓ, 0 ≤ B.w ℓ * B.rOpt P ℓ / B.K P *
      ((r ℓ / B.rOpt P ℓ) ^ (-B.p) + B.p * (r ℓ / B.rOpt P ℓ) - (1 + B.p)) := fun r hr ℓ => by
    have hro := B.rOpt_pos hP ℓ
    have hw := B.w_pos ℓ
    have := tangent_le B.p_pos (div_pos (hr.1 ℓ) hro)
    exact mul_nonneg (by positivity) (by linarith)
  have hmain : ∀ r, B.Spends P r → B.Φopt P ≤ B.Φ r ∧ (B.Φ r = B.Φopt P ↔ r = B.rOpt P) :=
    fun r hr => by
      have hid := B.Φ_sub_Φopt hP hr
      refine ⟨by linarith [sum_nonneg fun ℓ (_ : ℓ ∈ univ) => hslack r hr ℓ], ?_⟩
      rw [← sub_eq_zero, hid, sum_eq_zero_iff_of_nonneg fun ℓ _ => hslack r hr ℓ]
      constructor
      · intro h
        funext ℓ
        have hro := B.rOpt_pos hP ℓ
        have hc : 0 < B.w ℓ * B.rOpt P ℓ / B.K P := by have := B.w_pos ℓ; positivity
        have h0 := h ℓ (mem_univ _)
        rw [mul_eq_zero] at h0
        rcases h0 with h0 | h0
        · exact absurd h0 hc.ne'
        · have := (tangent_eq_iff B.p_pos (div_pos (hr.1 ℓ) hro)).1 (by linarith)
          rwa [div_eq_one_iff_eq hro.ne'] at this
      · rintro rfl ℓ -
        rw [div_self (B.rOpt_pos hP ℓ).ne', Real.one_rpow]
        ring
  refine ⟨B.rOpt_spends hP, ?_, hmain⟩
  exact ((hmain _ (B.rOpt_spends hP)).2).2 rfl

/-- **Theorem B2, item 1, proportional form.** For `r` spending `P`,
`Φ(r) = Φ_opt ↔ ∃ c, ∀ ℓ, r_ℓ = c (a_ℓ/w_ℓ)^γ`. -/
theorem B2_item1_prop {P : ℝ} (hP : 0 < P) {r : ι → ℝ} (hr : B.Spends P r) :
    B.Φ r = B.Φopt P ↔ ∃ c : ℝ, ∀ ℓ, r ℓ = c * (B.a ℓ / B.w ℓ) ^ B.γ := by
  rw [((B.B2_item1 hP).2.2 r hr).2]
  constructor
  · rintro rfl
    exact ⟨P / B.S, fun ℓ => by simp only [rOpt]; ring⟩
  · rintro ⟨c, hc⟩
    have hS := B.S_pos
    have hcS : c * B.S = P := by
      rw [← hr.2, S, mul_sum]
      exact sum_congr rfl fun ℓ _ => by rw [hc, ← w_mul_rpow]; ring
    funext ℓ
    rw [hc, rOpt, ← hcS]
    field_simp

/-- **`r*` is Theorem B1(ii)'s allocation.** With `a_ℓ = C_ℓ²/(2α − 1)`,
`r*_ℓ = P (C_ℓ²/w_ℓ)^γ / ∑_m w_m^{1−γ} C_m^{2γ}`, the common-α display of Theorem B1(ii). -/
theorem rOpt_eq_B1ii (C : ι → ℝ) (hC : ∀ ℓ, 0 < C ℓ) (ha : ∀ ℓ, B.a ℓ = C ℓ ^ 2 / (2 * B.α - 1))
    (P : ℝ) (ℓ : ι) :
    B.rOpt P ℓ = P * (C ℓ ^ 2 / B.w ℓ) ^ B.γ / ∑ k, B.w k ^ (1 - B.γ) * C k ^ (2 * B.γ) := by
  have hp : 0 < 2 * B.α - 1 := B.p_pos
  set q := (2 * B.α - 1) ^ B.γ with hq
  have hqpos : 0 < q := Real.rpow_pos_of_pos hp _
  -- `(a/w)^γ = (C²/w)^γ / q` and `a^γ = C^{2γ} / q`
  have h1 : ∀ k, (B.a k / B.w k) ^ B.γ = (C k ^ 2 / B.w k) ^ B.γ / q := fun k => by
    have := B.w_pos k
    rw [ha, hq, ← Real.div_rpow (by positivity) hp.le]
    congr 1
    field_simp
  have h2 : ∀ k, B.a k ^ B.γ = C k ^ (2 * B.γ) / q := fun k => by
    rw [ha, hq, Real.div_rpow (by positivity) hp.le, Real.rpow_mul (hC k).le, Real.rpow_two]
  have hS : B.S = (∑ k, B.w k ^ (1 - B.γ) * C k ^ (2 * B.γ)) / q := by
    rw [S, sum_div]
    exact sum_congr rfl fun k _ => by rw [h2]; ring
  rw [rOpt, h1, hS]
  have : 0 < ∑ k, B.w k ^ (1 - B.γ) * C k ^ (2 * B.γ) :=
    sum_pos (fun k _ => mul_pos (Real.rpow_pos_of_pos (B.w_pos k) _)
      (Real.rpow_pos_of_pos (hC k) _)) univ_nonempty
  field_simp

/-- **Theorem B2, item 2.** The uniform split `r_ℓ = P/W` spends `P`, and
`Φ(P/W) = (∑ a_ℓ) W^p P^{−p}`. -/
theorem B2_item2 {P : ℝ} (hP : 0 < P) :
    B.Spends P (fun _ => P / B.W) ∧ B.Φ (fun _ => P / B.W) = B.Φunif P := by
  have hW := B.W_pos
  refine ⟨⟨fun _ => div_pos hP hW, ?_⟩, ?_⟩
  · rw [← sum_mul, ← W]; field_simp
  · rw [Φ, ← sum_mul, ← Asum, Φunif, Real.div_rpow hP.le hW.le, Real.rpow_neg hW.le]
    have : 0 < B.W ^ B.p := Real.rpow_pos_of_pos hW _
    field_simp

/-- AM-GM bound `S ≤ (∑ a)^γ (∑ w)^{1−γ}` (the second Hölder application), with the equality
case `a_ℓ/∑a = w_ℓ/∑w` for all `ℓ`. -/
lemma S_le : B.S ≤ B.Asum ^ B.γ * B.W ^ (1 - B.γ) ∧
    (B.S = B.Asum ^ B.γ * B.W ^ (1 - B.γ) ↔ ∀ ℓ, B.a ℓ / B.Asum = B.w ℓ / B.W) := by
  have hA := B.Asum_pos
  have hW := B.W_pos
  set M := B.Asum ^ B.γ * B.W ^ (1 - B.γ)
  have hM : 0 < M := mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hW _)
  -- term-wise factorization
  have hfac : ∀ ℓ, B.a ℓ ^ B.γ * B.w ℓ ^ (1 - B.γ) =
      M * ((B.a ℓ / B.Asum) ^ B.γ * (B.w ℓ / B.W) ^ (1 - B.γ)) := fun ℓ => by
    rw [Real.div_rpow (B.a_pos ℓ).le hA.le, Real.div_rpow (B.w_pos ℓ).le hW.le]
    have : 0 < B.Asum ^ B.γ := Real.rpow_pos_of_pos hA _
    have : 0 < B.W ^ (1 - B.γ) := Real.rpow_pos_of_pos hW _
    simp only [M]; field_simp
  have hS : B.S = M * ∑ ℓ, (B.a ℓ / B.Asum) ^ B.γ * (B.w ℓ / B.W) ^ (1 - B.γ) := by
    rw [S, mul_sum]; exact sum_congr rfl fun ℓ _ => hfac ℓ
  -- the arithmetic means sum to one
  have hone : ∑ ℓ, (B.γ * (B.a ℓ / B.Asum) + (1 - B.γ) * (B.w ℓ / B.W)) = 1 := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div, ← Asum, ← W,
      div_self hA.ne', div_self hW.ne']
    ring
  have hle : ∀ ℓ, (B.a ℓ / B.Asum) ^ B.γ * (B.w ℓ / B.W) ^ (1 - B.γ) ≤
      B.γ * (B.a ℓ / B.Asum) + (1 - B.γ) * (B.w ℓ / B.W) := fun ℓ =>
    amgm2_le B.γ_pos B.γ_lt_one (div_pos (B.a_pos ℓ) hA).le (div_pos (B.w_pos ℓ) hW).le
  have hsum_le := sum_le_sum fun ℓ (_ : ℓ ∈ univ) => hle ℓ
  rw [hone] at hsum_le
  refine ⟨by rw [hS]; nlinarith, ?_⟩
  rw [hS]
  constructor
  · intro h
    have h1 : ∑ ℓ, (B.a ℓ / B.Asum) ^ B.γ * (B.w ℓ / B.W) ^ (1 - B.γ) = 1 := by
      have := mul_left_cancel₀ hM.ne' (h.trans (mul_one M).symm)
      exact this
    have hz : ∑ ℓ, ((B.γ * (B.a ℓ / B.Asum) + (1 - B.γ) * (B.w ℓ / B.W)) -
        (B.a ℓ / B.Asum) ^ B.γ * (B.w ℓ / B.W) ^ (1 - B.γ)) = 0 := by
      rw [sum_sub_distrib, hone, h1, sub_self]
    rw [sum_eq_zero_iff_of_nonneg fun ℓ _ => sub_nonneg.2 (hle ℓ)] at hz
    intro ℓ
    exact (amgm2_eq_iff B.γ_pos B.γ_lt_one (div_pos (B.a_pos ℓ) hA).le
      (div_pos (B.w_pos ℓ) hW).le).1 (by linarith [hz ℓ (mem_univ _)])
  · intro h
    have : ∑ ℓ, (B.a ℓ / B.Asum) ^ B.γ * (B.w ℓ / B.W) ^ (1 - B.γ) = 1 := by
      refine (sum_congr rfl fun ℓ _ => ?_).trans hone
      exact (amgm2_eq_iff B.γ_pos B.γ_lt_one (div_pos (B.a_pos ℓ) hA).le
        (div_pos (B.w_pos ℓ) hW).le).2 (h ℓ)
    rw [this, mul_one]

/-- `(A^γ W^{1−γ})^{2α} = A W^p`. -/
lemma pow_M : (B.Asum ^ B.γ * B.W ^ (1 - B.γ)) ^ (2 * B.α) = B.Asum * B.W ^ B.p := by
  have hA := B.Asum_pos
  have hW := B.W_pos
  rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hW.le _),
    ← Real.rpow_mul hA.le, ← Real.rpow_mul hW.le, mul_comm B.γ, B.two_α_mul_γ, Real.rpow_one]
  congr 2
  have := B.two_α_mul_γ
  simp only [p]
  linarith

/-- **Theorem B2, item 3.** `Φ_opt ≤ Φ_unif`, with equality iff `a_ℓ ∝ w_ℓ` (i.e.
`C_ℓ²/w_ℓ` is the same for every layer). -/
theorem B2_item3 {P : ℝ} (hP : 0 < P) :
    B.Φopt P ≤ B.Φunif P ∧ (B.Φopt P = B.Φunif P ↔ ∃ c : ℝ, ∀ ℓ, B.a ℓ = c * B.w ℓ) := by
  obtain ⟨hle, heq⟩ := B.S_le
  have hS := B.S_pos
  have hA := B.Asum_pos
  have hW := B.W_pos
  have hPp : 0 < P ^ (-B.p) := Real.rpow_pos_of_pos hP _
  have hpow : B.S ^ (2 * B.α) ≤ B.Asum * B.W ^ B.p := by
    rw [← B.pow_M]
    exact Real.rpow_le_rpow hS.le hle B.two_α_pos.le
  have hΦ : B.Φunif P = B.Asum * B.W ^ B.p * P ^ (-B.p) := rfl
  refine ⟨by rw [Φopt, hΦ]; exact mul_le_mul_of_nonneg_right hpow hPp.le, ?_⟩
  rw [Φopt, hΦ, mul_left_inj' hPp.ne', ← B.pow_M,
    Real.rpow_left_inj hS.le (by positivity) B.two_α_pos.ne', heq]
  constructor
  · intro h
    refine ⟨B.Asum / B.W, fun ℓ => ?_⟩
    have := h ℓ
    rw [div_eq_div_iff hA.ne' hW.ne'] at this
    rw [div_mul_eq_mul_div, eq_div_iff hW.ne']
    linarith
  · rintro ⟨c, hc⟩ ℓ
    have hAc : B.Asum = c * B.W := by
      rw [Asum, W, mul_sum]; exact sum_congr rfl fun k _ => hc k
    have hc0 : c ≠ 0 := by rintro rfl; simp at hAc; linarith
    rw [hc, hAc]
    field_simp

/-- **Theorem B2, item 3, ratio form.**
`Φ_unif / Φ_opt = (∑ a)(∑ w)^{2α−1} / S^{2α} ≥ 1`. -/
theorem B2_item3_ratio {P : ℝ} (hP : 0 < P) :
    B.Φunif P / B.Φopt P = B.Asum * B.W ^ (2 * B.α - 1) / B.S ^ (2 * B.α) ∧
      1 ≤ B.Φunif P / B.Φopt P := by
  have hPp : 0 < P ^ (-B.p) := Real.rpow_pos_of_pos hP _
  have hSp : 0 < B.S ^ (2 * B.α) := Real.rpow_pos_of_pos B.S_pos _
  have hopt : 0 < B.Φopt P := mul_pos hSp hPp
  refine ⟨?_, (one_le_div hopt).2 (B.B2_item3 hP).1⟩
  rw [Φunif, Φopt, p]
  field_simp

/-- **Theorem B2, item 4.** Allocations that both spend `P` have the same estimation term `βP`,
so the gap in `Φ + β|r|_w` is the gap in `Φ`. For the uniform and optimal splits it is
`Φ_unif − Φ_opt ≥ 0`. -/
theorem B2_item4 {P : ℝ} (hP : 0 < P) (β : ℝ) :
    (B.Φ (fun _ => P / B.W) + β * ∑ ℓ, B.w ℓ * (P / B.W)) -
        (B.Φ (B.rOpt P) + β * ∑ ℓ, B.w ℓ * B.rOpt P ℓ) = B.Φunif P - B.Φopt P ∧
      0 ≤ B.Φunif P - B.Φopt P := by
  obtain ⟨hu, hΦu⟩ := B.B2_item2 hP
  obtain ⟨ho, hΦo, -⟩ := B.B2_item1 hP
  refine ⟨?_, sub_nonneg.2 (B.B2_item3 hP).1⟩
  rw [hu.2, ho.2, hΦu, hΦo]
  ring

end PowerAlloc

end LoraRank
