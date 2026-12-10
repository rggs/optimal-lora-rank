import LoraRank.Lower.PackingFamily
import LoraRank.LinAlg.MinMax

/-!
# Theorem A(ii), Steps 2–6, as a reusable family

`aii_family`: under A(ii)'s conditions for dimensions `(d₁, d₂) = (|p|, |q|)`, there are `N ≥ 2`
matrices `M_j ∈ ℝ^{q×p}` in the class `σᵢ(M_j) ≤ C(i+1)^{−α}`, a KL bound `b`
(`n‖M_j − M_k‖_F²/(2σ²) ≤ b`) and a separation `2s` with `(b + log 2)/log N ≤ 1/2` and
`s²/2 ≥ c C^{1/α}(σ²d/n)^{1 − 1/(2α)}`. Theorem A(ii) is Fano applied to this family; the
estimation floor of Theorem B1(iii) applies it to each layer of a product prior.

Constants: `c = c₀²c₁/512`, `c′ = 8/c₁`, `d₀ = 8 log 2/c₁`.
-/

open Matrix Finset

namespace LoraRank

section reindex

variable {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq n]
  [DecidableEq n'] [DecidableEq m] [DecidableEq m']

lemma msv_submatrix_row (A : Matrix m n ℝ) (e : m' ≃ m) (i : ℕ) :
    msv (A.submatrix e id) i = msv A i := by
  refine sv_eq_of_norm_eq _ _ (fun x => ?_) i
  have h : ‖Matrix.toEuclideanLin (A.submatrix e id) x‖ ^ 2 =
      ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply]
    rw [show A.submatrix e id = A.submatrix e (Equiv.refl n) from rfl, submatrix_mulVec_equiv]
    exact Equiv.sum_comp e (fun p => ((A *ᵥ x.ofLp) p) ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- Singular values are invariant under reindexing rows and columns. -/
lemma msv_reindex (A : Matrix m n ℝ) (e₁ : m ≃ m') (e₂ : n ≃ n') (i : ℕ) :
    msv (reindex e₁ e₂ A) i = msv A i := by
  rw [reindex_apply, show A.submatrix e₁.symm e₂.symm = (A.submatrix id e₂.symm).submatrix e₁.symm id
    from rfl, msv_submatrix_row, ← msv_transpose,
    show (A.submatrix id e₂.symm)ᵀ = Aᵀ.submatrix e₂.symm id from rfl, msv_submatrix_row,
    msv_transpose]

lemma frobSq_reindex (A : Matrix m n ℝ) (e₁ : m ≃ m') (e₂ : n ≃ n') :
    frobSq (reindex e₁ e₂ A) = frobSq A := by
  simp only [frobSq, reindex_apply, submatrix_apply]
  rw [← Equiv.sum_comp e₁ _]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp e₂ _]
  simp

lemma frob_reindex_sub (A B : Matrix m n ℝ) (e₁ : m ≃ m') (e₂ : n ≃ n') :
    frob (reindex e₁ e₂ A - reindex e₁ e₂ B) = frob (A - B) := by
  rw [frob, frob, ← frobSq_reindex (A - B) e₁ e₂]
  rfl

end reindex

/-- Step 6 arithmetic: `ε ≤ C r^{−α}` when `ε² = C²/Y` and `r ≤ Y^{1/(2α)}`. -/
lemma aii_membership {C α ε r Y : ℝ} (hC : 0 < C) (hα : 0 < α) (hr : 1 ≤ r) (hY : 0 < Y)
    (hrY : r ≤ Y ^ (1 / (2 * α))) (hε : ε ^ 2 = C ^ 2 / Y) (hε0 : 0 ≤ ε) :
    ε ≤ C * r ^ (-α) := by
  have hr0 : 0 < r := by linarith
  have h1 : r ^ (2 * α) ≤ Y := by
    have := Real.rpow_le_rpow hr0.le hrY (by positivity : (0 : ℝ) ≤ 2 * α)
    rwa [← Real.rpow_mul hY.le, one_div_mul_cancel (by positivity), Real.rpow_one] at this
  have hpow : (r ^ α) ^ 2 = r ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; ring_nf
  have h2 : (C * r ^ (-α)) ^ 2 = C ^ 2 / r ^ (2 * α) := by
    rw [Real.rpow_neg hr0.le, mul_pow, inv_pow, hpow, div_eq_mul_inv]
  have h3 : ε ^ 2 ≤ (C * r ^ (-α)) ^ 2 := by
    rw [hε, h2]
    exact div_le_div_of_nonneg_left (sq_nonneg C) (by positivity) h1
  exact (pow_le_pow_iff_left₀ hε0 (by positivity) two_ne_zero).1 h3

/-- Step 6 arithmetic: `x · Y^{1/(2α)} ≥ C^{1/α} x^{1 − 1/(2α)}` for `Y = c′C²/x`, `c′ ≥ 1`. -/
lemma aii_rate {C α x c' : ℝ} (hC : 0 < C) (hα : 0 < α) (hx : 0 < x) (hc' : 1 ≤ c') :
    C ^ (1 / α) * x ^ (1 - 1 / (2 * α)) ≤ x * (c' * C ^ 2 / x) ^ (1 / (2 * α)) := by
  set γ := 1 / (2 * α)
  have hγ : 0 ≤ γ := by positivity
  have hxγ : 0 < x ^ γ := Real.rpow_pos_of_pos hx γ
  have hC2 : (C ^ 2) ^ γ = C ^ (1 / α) := by
    rw [← Real.rpow_natCast C 2, ← Real.rpow_mul hC.le]
    congr 1; simp only [γ]; push_cast; field_simp
  have key : x * (c' * C ^ 2 / x) ^ γ = c' ^ γ * (C ^ (1 / α) * x ^ (1 - γ)) := by
    rw [Real.div_rpow (by positivity) hx.le, Real.mul_rpow (by positivity) (by positivity), hC2,
      Real.rpow_sub hx, Real.rpow_one]
    field_simp
  rw [key]
  have h1 : 1 ≤ c' ^ γ := Real.one_le_rpow hc' hγ
  have h0 : 0 ≤ C ^ (1 / α) * x ^ (1 - γ) := by positivity
  nlinarith

/-- **Theorem A(ii), Steps 2–6** (from `GrassmannianPacking`): the hypothesis family, its KL
bound `b`, separation `2s`, the Fano ratio `(b + log 2)/log N ≤ 1/2` (in the form
`s²/2 ≤ s²(1 − (b + log 2)/log N)`) and the rate `s²/2 ≥ c C^{1/α}(σ²d/n)^{1−1/(2α)}`. -/
theorem aii_family (hPack : Hyp.GrassmannianPacking) :
    ∃ c c' d₀ : ℝ, 0 < c ∧ 1 ≤ c' ∧ 0 < d₀ ∧
      ∀ (p q : Type) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (n σ α C : ℝ),
        0 ≤ n → 0 < σ → 1 / 2 < α → 0 < C →
        d₀ ≤ (max (Fintype.card p) (Fintype.card q) : ℕ) →
        2 ≤ (c' * C ^ 2 * n / (σ ^ 2 * (max (Fintype.card p) (Fintype.card q) : ℕ))) ^
          (1 / (2 * α)) →
        (c' * C ^ 2 * n / (σ ^ 2 * (max (Fintype.card p) (Fintype.card q) : ℕ))) ^
          (1 / (2 * α)) ≤ (min (Fintype.card p) (Fintype.card q) : ℕ) / 2 →
        ∃ (N : ℕ) (M : Fin N → Matrix q p ℝ) (b sp : ℝ), 2 ≤ N ∧ 0 ≤ b ∧ 0 < sp ∧
          (∀ j (i : ℕ), msv (M j) i ≤ C * ((i : ℝ) + 1) ^ (-α)) ∧
          (∀ j k, n * frobSq (M j - M k) / (2 * σ ^ 2) ≤ b) ∧
          (∀ j k, j ≠ k → 2 * sp ≤ frob (M j - M k)) ∧
          sp ^ 2 / 2 ≤ sp ^ 2 * (1 - (b + Real.log 2) / Real.log N) ∧
          c * C ^ (1 / α) * (σ ^ 2 * (max (Fintype.card p) (Fintype.card q) : ℕ) / n) ^
            (1 - 1 / (2 * α)) ≤ sp ^ 2 / 2 := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hc₁8, hfam⟩ := exists_packing_family hPack
  refine ⟨c₀ ^ 2 * c₁ / 512, 8 / c₁, 8 * Real.log 2 / c₁, by positivity,
    by rw [le_div_iff₀ hc₁]; linarith, by positivity, ?_⟩
  intro p q _ _ _ _ n σ α C hn0 hσ hα hC hd hρ2 hρmin
  set d₁ := Fintype.card p
  set d₂ := Fintype.card q
  set d : ℕ := max d₁ d₂
  set Y : ℝ := 8 / c₁ * C ^ 2 * n / (σ ^ 2 * d)
  set ρ' : ℝ := Y ^ (1 / (2 * α))
  have hα0 : 0 < α := by linarith
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd
  -- `n > 0`, else `ρ′ = 0`
  have hn : 0 < n := by
    rcases hn0.lt_or_eq with h | h
    · exact h
    · exfalso
      have : Y = 0 := by simp only [Y, ← h, mul_zero, zero_div]
      have h0 : ρ' = 0 := by
        simp only [ρ', this]; exact Real.zero_rpow (by positivity)
      linarith
  have hY : 0 < Y := by positivity
  -- the rank `r = ⌊ρ′⌋`
  set r : ℕ := ⌊ρ'⌋₊
  have hρ0 : 0 ≤ ρ' := by positivity
  have hr1 : 1 ≤ r := Nat.le_floor (by norm_num; linarith)
  have hrρ : (r : ℝ) ≤ ρ' := Nat.floor_le hρ0
  have hrhalf : ρ' / 2 ≤ r := by
    have := Nat.lt_floor_add_one ρ'
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  have hr2 : 2 * r ≤ min d₁ d₂ := by
    have : (2 * r : ℝ) ≤ (min d₁ d₂ : ℕ) := by linarith
    exact_mod_cast this
  -- the scale `ε² = c₁σ²d/(8n)`
  set ε : ℝ := √(c₁ * σ ^ 2 * d / (8 * n))
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hε2 : ε ^ 2 = c₁ * σ ^ 2 * d / (8 * n) := Real.sq_sqrt (by positivity)
  obtain ⟨N, M₀, hlog, hsv, hsv0, hsep, hdiam⟩ := hfam d₁ d₂ r ε hε0.le hr1 hr2
  -- move to the index types `q × p`
  set e₁ : Fin d₂ ≃ q := (Fintype.equivFin q).symm
  set e₂ : Fin d₁ ≃ p := (Fintype.equivFin p).symm
  set M : Fin N → Matrix q p ℝ := fun j => reindex e₁ e₂ (M₀ j)
  -- `N ≥ 2`
  have hrd : 0 < c₁ * r * (d : ℝ) := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    positivity
  have hN : 2 ≤ N := by
    by_contra h
    have : N ≤ 1 := by omega
    have hl : Real.log N ≤ 0 := by
      interval_cases N <;> simp
    linarith
  have hlogpos : 0 < Real.log N := lt_of_lt_of_le hrd hlog
  -- KL bound `b = c₁rd/4`
  set b : ℝ := c₁ * r * d / 4
  -- separation `2s` with `s = c₀ε√r/4`
  set sp : ℝ := c₀ * ε * √(r : ℝ) / 4
  have hsp : 0 < sp := by
    have : (0 : ℝ) < √(r : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr1)
    positivity
  refine ⟨N, M, b, sp, hN, by positivity, hsp, fun j i => ?_, fun j k => ?_, fun j k hjk => ?_,
    ?_, ?_⟩
  · -- class membership
    rw [msv_reindex]
    have hεC : ε ≤ C * (r : ℝ) ^ (-α) := by
      refine aii_membership hC hα0 (by exact_mod_cast hr1) hY hrρ ?_ hε0.le
      rw [hε2]; simp only [Y]; field_simp
    by_cases hi : r ≤ i
    · rw [hsv0 j i hi]; positivity
    · rw [not_le] at hi
      refine (hsv j i).trans (hεC.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast (show i + 1 ≤ r by omega)) (by linarith)
  · -- KL
    have h1 : frobSq (M j - M k) ≤ 4 * ε ^ 2 * r := by
      have h := hdiam j k
      rw [← frob_reindex_sub _ _ e₁ e₂] at h
      have h0 : 0 ≤ frob (M j - M k) := Real.sqrt_nonneg _
      have hsq : frob (M j - M k) ^ 2 = frobSq (M j - M k) := Real.sq_sqrt (frobSq_nonneg _)
      have : frob (M j - M k) ^ 2 ≤ (2 * ε * √(r : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h 2
      rw [hsq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)] at this
      linarith
    calc n * frobSq (M j - M k) / (2 * σ ^ 2) ≤ n * (4 * ε ^ 2 * r) / (2 * σ ^ 2) := by gcongr
      _ = b := by rw [hε2]; simp only [b]; field_simp; ring
  · have := hsep j k hjk
    rw [← frob_reindex_sub _ _ e₁ e₂] at this
    simp only [sp]; linarith
  · -- `(b + log 2)/log N ≤ 1/2`
    have hlog2 : (b + Real.log 2) / Real.log N ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogpos]
      have h8 : 8 * Real.log 2 ≤ c₁ * d := by
        have := (div_le_iff₀ hc₁).1 hd; linarith
      have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      have : c₁ * d ≤ c₁ * r * d := by nlinarith
      simp only [b]; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    nlinarith [sq_nonneg sp]
  · -- `c C^{1/α} x^{1−γ} ≤ (c₀²c₁/512) x ρ′ ≤ c₀²c₁ x r/256 = sp²/2`
    set x : ℝ := σ ^ 2 * d / n
    have hx : 0 < x := by positivity
    have hYx : Y = 8 / c₁ * C ^ 2 / x := by simp only [Y, x]; field_simp
    have hrate := aii_rate hC hα0 hx (by rw [le_div_iff₀ hc₁]; linarith : (1 : ℝ) ≤ 8 / c₁)
    rw [← hYx] at hrate
    have hsp2 : sp ^ 2 / 2 = c₀ ^ 2 * c₁ / 256 * x * r := by
      simp only [sp, x]
      rw [div_pow, mul_pow, mul_pow, hε2, Real.sq_sqrt (Nat.cast_nonneg r)]
      field_simp; ring
    rw [hsp2]
    calc c₀ ^ 2 * c₁ / 512 * C ^ (1 / α) * x ^ (1 - 1 / (2 * α))
        = c₀ ^ 2 * c₁ / 512 * (C ^ (1 / α) * x ^ (1 - 1 / (2 * α))) := by ring
      _ ≤ c₀ ^ 2 * c₁ / 512 * (x * ρ') := by gcongr
      _ ≤ c₀ ^ 2 * c₁ / 256 * x * r := by nlinarith [hrhalf]

end LoraRank
