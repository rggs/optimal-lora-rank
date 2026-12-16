import LoraRank.PartA.Lemma2Det
import LoraRank.LinAlg.MinMax
import LoraRank.Hypotheses

/-!
# Lemma 0 (covariance concentration), from `SampleCovBound`

The design is `X = W Rᵀ` with `RRᵀ = Σ` (rows `xᵢ = R wᵢ`), where the whitened rows `wᵢ` are
independent, mean zero, isotropic and `K`-sub-Gaussian (`(A1)`). There is an absolute constant
`C₀` such that, with `c_K = C₀ K⁴`, if `n ≥ c_K (d₁ + log(1/δ))` then with probability at least
`1 − δ`,

  `½ Σ ≼ Σ̂ ≼ (3/2) Σ`.

* `quadForm_transpose_mul`: `xᵀ(MᵀM)x = ‖Mx‖²`;
* `lemma0_det`: if `a ≤ s_min(W)`, `s_max(W) ≤ b`, `a ≥ 0`, `a² ≥ n/2`, `b² ≤ 3n/2`, then
  `X = WRᵀ` satisfies the sandwich (deterministic);
* `lemma0`: the probabilistic statement, from `Hyp.SampleCovBound` at `t = √log(2/δ)`.

Deviation from the paper's proof (which quotes HDP Thm 4.6.1): `SampleCovBound` is the
singular-value form of that theorem, so `s_min, s_max ∈ √n(1 ∓ 1/5)` is used in place of the
operator-norm form. See `notes/discrepancies.md`, H1.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal MatrixOrder

namespace LoraRank

variable {s n : Type} [Fintype s] [Fintype n] [DecidableEq s] [DecidableEq n]

/-- `xᵀ(MᵀM)x = (Mx)·(Mx)`. -/
lemma quadForm_transpose_mul {m : Type} [Fintype m] (M : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma dotProduct_self_eq_norm_sq (x : n → ℝ) :
    x ⬝ᵥ x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [dotProduct, Real.norm_eq_abs, sq]

lemma mulVec_dotProduct_eq_norm_sq {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m n ℝ) (x : n → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = ‖Matrix.toEuclideanLin M (WithLp.toLp 2 x)‖ ^ 2 := by
  rw [dotProduct_self_eq_norm_sq]; rfl

/-- `s_min(W)² ‖y‖² ≤ ‖Wy‖² ≤ s_max(W)² ‖y‖²`. -/
lemma quadForm_sv_bounds (W : Matrix s n ℝ) (y : n → ℝ) :
    Hyp.sv0 W (Fintype.card n - 1) ^ 2 * (y ⬝ᵥ y) ≤ (W *ᵥ y) ⬝ᵥ (W *ᵥ y) ∧
      (W *ᵥ y) ⬝ᵥ (W *ᵥ y) ≤ Hyp.sv0 W 0 ^ 2 * (y ⬝ᵥ y) := by
  rw [mulVec_dotProduct_eq_norm_sq, dotProduct_self_eq_norm_sq, ← mul_pow, ← mul_pow]
  have h0 : 0 ≤ Hyp.sv0 W (Fintype.card n - 1) := sv_nonneg _ _
  constructor
  · have := sv_min_mul_norm_le (Matrix.toEuclideanLin W) (WithLp.toLp 2 y)
    rw [finrank_euclideanSpace] at this
    exact pow_le_pow_left₀ (mul_nonneg h0 (norm_nonneg _)) this 2
  · exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_sv_zero _ _) 2

/-- **Lemma 0, deterministic step.** If `a ≥ 0`, `a ≤ s_min(W)`, `s_max(W) ≤ b`, `n/2 ≤ a²` and
`b² ≤ 3n/2`, then `X = WRᵀ` satisfies `½RRᵀ ≼ Σ̂ ≼ (3/2)RRᵀ`. -/
theorem lemma0_det (W : Matrix s n ℝ) (R : Matrix n n ℝ) (hn : 0 < Fintype.card s) {a b : ℝ}
    (ha : 0 ≤ a) (hlo : a ≤ Hyp.sv0 W (Fintype.card n - 1)) (hhi : Hyp.sv0 W 0 ≤ b)
    (ha2 : (Fintype.card s : ℝ) / 2 ≤ a ^ 2) (hb2 : b ^ 2 ≤ 3 * (Fintype.card s : ℝ) / 2) :
    (empCov (W * Rᵀ) - (1 / 2 : ℝ) • (R * Rᵀ)).PosSemidef ∧
      ((3 / 2 : ℝ) • (R * Rᵀ) - empCov (W * Rᵀ)).PosSemidef := by
  have hn' : (0 : ℝ) < Fintype.card s := by exact_mod_cast hn
  have hb : 0 ≤ b := (sv_nonneg _ _).trans hhi
  -- the two quadratic forms, in terms of `y = Rᵀx`
  have hq : ∀ x : n → ℝ, x ⬝ᵥ (empCov (W * Rᵀ) *ᵥ x) =
      (Fintype.card s : ℝ)⁻¹ * ((W *ᵥ (Rᵀ *ᵥ x)) ⬝ᵥ (W *ᵥ (Rᵀ *ᵥ x))) := fun x => by
    rw [empCov, Matrix.smul_mulVec, dotProduct_smul, quadForm_transpose_mul,
      ← Matrix.mulVec_mulVec, smul_eq_mul]
  have hSig : ∀ x : n → ℝ, x ⬝ᵥ ((R * Rᵀ) *ᵥ x) = (Rᵀ *ᵥ x) ⬝ᵥ (Rᵀ *ᵥ x) := fun x => by
    rw [← quadForm_transpose_mul, Matrix.transpose_transpose]
  have hherm : ∀ c : ℝ, (empCov (W * Rᵀ) - c • (R * Rᵀ)).IsHermitian ∧
      (c • (R * Rᵀ) - empCov (W * Rᵀ)).IsHermitian := fun c => by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, empCov,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, and_self]
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨(hherm _).1, fun x => ?_⟩,
    Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨(hherm _).2, fun x => ?_⟩⟩
  all_goals
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, hq, hSig]
    obtain ⟨h1, h2⟩ := quadForm_sv_bounds W (Rᵀ *ᵥ x)
    have hyy : 0 ≤ (Rᵀ *ᵥ x) ⬝ᵥ (Rᵀ *ᵥ x) := by
      rw [dotProduct_self_eq_norm_sq]; positivity
    have hlo2 : a ^ 2 ≤ Hyp.sv0 W (Fintype.card n - 1) ^ 2 := pow_le_pow_left₀ ha hlo 2
    have hhi2 : Hyp.sv0 W 0 ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (sv_nonneg _ _) hhi 2
    rw [sub_nonneg]
  · rw [le_inv_mul_iff₀ hn']
    nlinarith [mul_le_mul_of_nonneg_right hlo2 hyy]
  · rw [inv_mul_le_iff₀ hn']
    nlinarith [mul_le_mul_of_nonneg_right hhi2 hyy]

/-- `(√d + t)² ≤ 4(d + log(1/δ))` for `t² = log(2/δ)`, `d ≥ 1`, `δ ≤ 1`. -/
lemma sq_sqrt_add_le {dd δ : ℝ} (hd : 1 ≤ dd) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (√dd + √(Real.log (2 / δ))) ^ 2 ≤ 4 * (dd + Real.log (1 / δ)) := by
  have hl1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hl2 : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have ht : 0 ≤ Real.log (2 / δ) := by rw [hl2]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have e1 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ dd)
  have e2 := Real.sq_sqrt ht
  nlinarith [sq_nonneg (√dd - √(Real.log (2 / δ)))]

/-- The absolute constant of Lemma 0: `C₀ = 100 C²`, `C` the constant of `SampleCovBound`
(so `c_K = C₀ K⁴`). -/
noncomputable def lemma0Const (hcov : Hyp.SampleCovBound) : ℝ :=
  100 * (Classical.choose hcov.bound) ^ 2

lemma lemma0Const_pos (hcov : Hyp.SampleCovBound) : 0 < lemma0Const hcov := by
  have := (Classical.choose_spec hcov.bound).1
  unfold lemma0Const; positivity

/-- **Lemma 0 (covariance concentration), from `SampleCovBound`.** With the absolute constant
`C₀ = lemma0Const`: if the whitened design `W` has independent, mean-zero, isotropic,
`K`-sub-Gaussian rows, `RRᵀ = Σ`, `0 < δ ≤ 1`, `d₁ ≥ 1` and `n ≥ C₀ K⁴ (d₁ + log(1/δ))`, then
with probability at least `1 − δ` the design `X = WRᵀ` satisfies `½Σ ≼ Σ̂ ≼ (3/2)Σ`. -/
theorem lemma0 (hcov : Hyp.SampleCovBound)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Matrix s n ℝ) {K : ℝ} (hK : 0 < K)
    (hmeas : ∀ i, Measurable fun ω => W ω i)
    (hind : iIndepFun (fun i ω => W ω i) μ)
    (hmean : ∀ i (x : n → ℝ), ∫ ω, (W ω *ᵥ x) i ∂μ = 0)
    (hiso : ∀ i (x : n → ℝ), ∫ ω, (W ω *ᵥ x) i ^ 2 ∂μ = x ⬝ᵥ x)
    (hsub : ∀ i (x : n → ℝ), x ⬝ᵥ x = 1 →
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((W ω *ᵥ x) i ^ 2 / K ^ 2)) ∂μ ≤ 2)
    (R : Matrix n n ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : 1 ≤ Fintype.card n)
    (hN : lemma0Const hcov * K ^ 4 * (Fintype.card n + Real.log (1 / δ)) ≤ Fintype.card s) :
    1 - ENNReal.ofReal δ ≤ μ {ω | (empCov (W ω * Rᵀ) - (1 / 2 : ℝ) • (R * Rᵀ)).PosSemidef ∧
      ((3 / 2 : ℝ) • (R * Rᵀ) - empCov (W ω * Rᵀ)).PosSemidef} := by
  obtain ⟨hC, hbound⟩ := Classical.choose_spec hcov.bound
  set C := Classical.choose hcov.bound
  rw [lemma0Const] at hN
  set t := √(Real.log (2 / δ))
  have hl2 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hexp : 2 * Real.exp (-t ^ 2) = δ := by
    rw [Real.sq_sqrt hl2, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  haveI : Nonempty n := Fintype.card_pos_iff.mp hd
  have h := hbound μ W K hK hmeas hind hmean hiso hsub t (Real.sqrt_nonneg _)
  rw [hexp] at h
  refine h.trans (measure_mono fun ω hω => ?_)
  obtain ⟨hlo, hhi⟩ := hω
  -- `C K² (√d + t) ≤ √n / 5`
  set N : ℝ := (Fintype.card s : ℝ)
  set D : ℝ := (Fintype.card n : ℝ)
  have hN0 : 0 < N := by
    have h1 : (0 : ℝ) < 100 * C ^ 2 * K ^ 4 * (D + Real.log (1 / δ)) := by
      have : (1 : ℝ) ≤ D := Nat.one_le_cast.2 hd
      have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
      positivity
    linarith
  set g := C * K ^ 2 * (√D + t)
  have hg0 : 0 ≤ g := by positivity
  have hg : g ≤ √N / 5 := by
    have hsq := sq_sqrt_add_le (dd := D) (Nat.one_le_cast.2 hd) hδ hδ1
    have : g ^ 2 ≤ (√N / 5) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hN0.le]
      calc g ^ 2 = C ^ 2 * K ^ 4 * (√D + t) ^ 2 := by ring
        _ ≤ C ^ 2 * K ^ 4 * (4 * (D + Real.log (1 / δ))) := by gcongr
        _ ≤ N / 25 := by nlinarith
        _ = N / 5 ^ 2 := by norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this
  have hsN := Real.sq_sqrt hN0.le
  have hsN0 := Real.sqrt_nonneg N
  refine lemma0_det (W ω) R (by simpa [N] using hN0) (a := √N - g) (b := √N + g)
    (by linarith) hlo hhi ?_ ?_
  · nlinarith
  · nlinarith

end LoraRank
