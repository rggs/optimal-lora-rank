import LoraRank.Prob.Measurability
import LoraRank.Prob.Lemma0

/-!
# From "conditional on the design" to joint probability

Model: the whitened design `W` and the standardized noise `E₀` are independent, `E₀` has i.i.d.
`N(0, 1)` entries, and the design is `X = WRᵀ`. If an event `G` of `(W, E₀)` is measurable and,
for every `w` in Lemma 0's event `ℰ₀`, has noise-probability at least `1 − δ`, then
`P((W, E₀) ∈ G) ≥ 1 − 2δ` (`model_joint`), using Lemma 0 for `P(ℰ₀) ≥ 1 − δ` and Fubini.

* `joint_of_cond`: the general Fubini step, `P(G) ≥ 1 − (δ₀ + δ₁)`.
* `measurableSet_design`: `ℰ₀` is closed, hence measurable.
* `measurableSet_good_rank`, `measurableSet_good_blockRank`: the "every minimizer" events of the
  single-layer and block models are measurable (`measurableSet_forall_min`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal MatrixOrder

namespace LoraRank

instance (m n : Type) [Fintype m] [Fintype n] :
    IsProbabilityMeasure (Hyp.stdGaussMatrix m n) := by
  exact (inferInstance : IsProbabilityMeasure
    (Measure.pi fun _ : m => Measure.pi fun _ : n => gaussianReal 0 1))

instance (m n : Type) [Fintype m] [Fintype n] : SigmaCompactSpace (Matrix m n ℝ) :=
  inferInstanceAs (SigmaCompactSpace (m → n → ℝ))

instance (m n : Type) [Fintype m] [Fintype n] : SecondCountableTopology (Matrix m n ℝ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℝ))

/-- **Fubini step.** If `X ⊥ E`, `P(X ∈ A) ≥ 1 − δ₀` and every section `G_x`, `x ∈ A`, has
`P(E ∈ G_x) ≥ 1 − δ₁`, then `P((X, E) ∈ G) ≥ 1 − (δ₀ + δ₁)`. -/
theorem joint_of_cond {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} {E : Ω → β} (hX : Measurable X)
    (hE : Measurable E) (hind : IndepFun X E μ) {G : Set (α × β)} (hG : MeasurableSet G)
    {A : Set α} (hA : MeasurableSet A) {δ₀ δ₁ : ℝ} (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁)
    (h0 : 1 - ENNReal.ofReal δ₀ ≤ μ (X ⁻¹' A))
    (h1 : ∀ x ∈ A, 1 - ENNReal.ofReal δ₁ ≤ (μ.map E) (Prod.mk x ⁻¹' G)) :
    1 - ENNReal.ofReal (δ₀ + δ₁) ≤ μ ((fun ω => (X ω, E ω)) ⁻¹' G) := by
  set ν := μ.map E
  set ρ := μ.map X
  have hpair : Measurable fun ω => (X ω, E ω) := hX.prodMk hE
  -- the bad set has measure at most `δ₀ + δ₁`
  have hbad : μ ((fun ω => (X ω, E ω)) ⁻¹' Gᶜ) ≤ ENNReal.ofReal δ₀ + ENNReal.ofReal δ₁ := by
    rw [← Measure.map_apply hpair hG.compl,
      (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hE.aemeasurable).1 hind,
      Measure.prod_apply hG.compl]
    have hsec : ∀ x, ν (Prod.mk x ⁻¹' Gᶜ) ≤ Aᶜ.indicator 1 x + ENNReal.ofReal δ₁ := fun x => by
      rw [preimage_compl, prob_compl_eq_one_sub (measurable_prodMk_left hG)]
      by_cases hx : x ∈ A
      · rw [indicator_of_notMem (by simpa using hx), zero_add, tsub_le_iff_left]
        exact le_add_of_le_add_left (by rw [add_comm]; exact tsub_le_iff_left.1 (h1 x hx)) le_rfl
      · rw [indicator_of_mem (by simpa using hx)]
        exact tsub_le_self.trans (le_add_right le_rfl)
    calc ∫⁻ x, ν (Prod.mk x ⁻¹' Gᶜ) ∂ρ
        ≤ ∫⁻ x, (Aᶜ.indicator 1 x + ENNReal.ofReal δ₁) ∂ρ := lintegral_mono hsec
      _ = ρ Aᶜ + ENNReal.ofReal δ₁ := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hA.compl,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal δ₀ + ENNReal.ofReal δ₁ := by
          gcongr
          have : IsProbabilityMeasure ρ :=
            (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
          rw [prob_compl_eq_one_sub hA, Measure.map_apply hX hA, tsub_le_iff_left]
          rw [add_comm]; exact tsub_le_iff_left.1 h0
  rw [ENNReal.ofReal_add hδ₀ hδ₁]
  have := prob_compl_eq_one_sub (μ := μ) (hpair hG)
  rw [preimage_compl, this] at hbad
  calc 1 - (ENNReal.ofReal δ₀ + ENNReal.ofReal δ₁)
      ≤ 1 - (1 - μ ((fun ω => (X ω, E ω)) ⁻¹' G)) := tsub_le_tsub_left hbad _
    _ ≤ μ ((fun ω => (X ω, E ω)) ⁻¹' G) := by
        rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- The PSD cone is closed. -/
lemma isClosed_posSemidef {n : Type} [Fintype n] :
    IsClosed {M : Matrix n n ℝ | M.PosSemidef} := by
  have : {M : Matrix n n ℝ | M.PosSemidef} =
      {M | Mᵀ = M} ∩ ⋂ x : n → ℝ, {M | 0 ≤ x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [this]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun x => ?_)
  exact isClosed_le continuous_const (by fun_prop)

variable {s n κ : Type} [Fintype s] [Fintype n] [Fintype κ] [DecidableEq s] [DecidableEq n]
  [DecidableEq κ]

/-- Lemma 0's event, as a set of whitened designs `w`, is measurable. -/
lemma measurableSet_design (R : Matrix n n ℝ) :
    MeasurableSet {w : Matrix s n ℝ | (empCov (w * Rᵀ) - (1 / 2 : ℝ) • (R * Rᵀ)).PosSemidef ∧
      ((3 / 2 : ℝ) • (R * Rᵀ) - empCov (w * Rᵀ)).PosSemidef} := by
  refine IsClosed.measurableSet ((isClosed_posSemidef.preimage ?_).inter
    (isClosed_posSemidef.preimage ?_)) <;>
  · unfold empCov; fun_prop

lemma continuous_empLoss {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂] (R : Matrix d₁ d₁ ℝ)
    (Δs : Matrix d₂ d₁ ℝ) (σ : ℝ) :
    Continuous fun q : (Matrix s d₁ ℝ × Matrix s d₂ ℝ) × Matrix d₂ d₁ ℝ =>
      empLoss (q.1.1 * Rᵀ) Δs (σ • q.1.2) q.2 := by
  unfold empLoss frobSq; fun_prop

lemma continuous_wSq {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂] (Δs : Matrix d₂ d₁ ℝ)
    (S : Matrix d₁ d₁ ℝ) : Continuous fun Δ : Matrix d₂ d₁ ℝ => wSq (Δ - Δs) S := by
  unfold wSq; fun_prop

/-- The single-layer "every rank-`≤ r` minimizer has risk `≤ c`" event is measurable. -/
lemma measurableSet_good_rank {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    [DecidableEq d₂]
    (R S : Matrix d₁ d₁ ℝ) (Δs : Matrix d₂ d₁ ℝ) (σ : ℝ) (r : ℕ) (c : ℝ) :
    MeasurableSet {p : Matrix s d₁ ℝ × Matrix s d₂ ℝ | ∀ Δh : Matrix d₂ d₁ ℝ, Δh.rank ≤ r →
      (∀ Δ : Matrix d₂ d₁ ℝ, Δ.rank ≤ r →
        empLoss (p.1 * Rᵀ) Δs (σ • p.2) Δh ≤ empLoss (p.1 * Rᵀ) Δs (σ • p.2) Δ) →
      wSq (Δh - Δs) S ≤ c} :=
  measurableSet_forall_min (isClosed_rank_le r) (continuous_empLoss R Δs σ)
    (continuous_wSq Δs S) c

variable {ι : Type} [Fintype ι] {d : ι → Type} [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)]

/-- The block "every block-rank-`≤ r` minimizer has risk `≤ c`" event is measurable. -/
lemma measurableSet_good_blockRank (R S : Matrix (Σ ℓ, d ℓ) (Σ ℓ, d ℓ) ℝ)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) (σ : ℝ) (r : ι → ℕ) (c : ℝ) :
    MeasurableSet {p : Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ | ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
      (∀ ℓ, (blk Δh ℓ).rank ≤ r ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ r ℓ) →
        empLoss (p.1 * Rᵀ) Δs (σ • p.2) Δh ≤ empLoss (p.1 * Rᵀ) Δs (σ • p.2) Δ) →
      wSq (Δh - Δs) S ≤ c} :=
  measurableSet_forall_min (isClosed_blockRank_le r) (continuous_empLoss R Δs σ)
    (continuous_wSq Δs S) c

/-- **The random design and noise model** (assumptions (A1)–(A2) / (S1)–(S2)): the whitened design
`W` has independent, mean-zero, isotropic, `K`-sub-Gaussian rows (`ψ₂`-norm in the MGF form of
`SampleCovBound`), the standardized noise `E₀` has i.i.d. `N(0, 1)` entries, and `W ⊥ E₀`. The
design is `X = WRᵀ` with `RRᵀ = Σ`. These are model assumptions (premises), not unproved
ingredients. -/
structure DesignModel {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (W : Ω → Matrix s n ℝ)
    (E₀ : Ω → Matrix s κ ℝ) (K : ℝ) : Prop where
  K_pos : 0 < K
  meas_W : Measurable W
  meas_E : Measurable E₀
  indep : IndepFun W E₀ μ
  law_E : HasLaw E₀ (Hyp.stdGaussMatrix s κ) μ
  meas_rows : ∀ i, Measurable fun ω => W ω i
  indep_rows : iIndepFun (fun i ω => W ω i) μ
  mean_zero : ∀ i (x : n → ℝ), ∫ ω, (W ω *ᵥ x) i ∂μ = 0
  isotropic : ∀ i (x : n → ℝ), ∫ ω, (W ω *ᵥ x) i ^ 2 ∂μ = x ⬝ᵥ x
  subGaussian : ∀ i (x : n → ℝ), x ⬝ᵥ x = 1 →
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((W ω *ᵥ x) i ^ 2 / K ^ 2)) ∂μ ≤ 2

/-- **Design and noise, jointly.** Under `DesignModel`, if `n ≥ C₀K⁴(d + log(1/δ))`, `G` is
measurable and, for every design in `ℰ₀`, the noise lands in `G` with probability at least
`1 − δ`, then `P((W, E₀) ∈ G) ≥ 1 − 2δ`. -/
theorem model_joint (hcov : Hyp.SampleCovBound)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Matrix s n ℝ} {E₀ : Ω → Matrix s κ ℝ} {K : ℝ} (hM : DesignModel μ W E₀ K)
    (R : Matrix n n ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : 1 ≤ Fintype.card n)
    (hN : lemma0Const hcov * K ^ 4 * (Fintype.card n + Real.log (1 / δ)) ≤ Fintype.card s)
    {G : Set (Matrix s n ℝ × Matrix s κ ℝ)} (hG : MeasurableSet G)
    (hcond : ∀ w : Matrix s n ℝ, (empCov (w * Rᵀ) - (1 / 2 : ℝ) • (R * Rᵀ)).PosSemidef →
      ((3 / 2 : ℝ) • (R * Rᵀ) - empCov (w * Rᵀ)).PosSemidef →
      1 - ENNReal.ofReal δ ≤ Hyp.stdGaussMatrix s κ {e | (w, e) ∈ G}) :
    1 - ENNReal.ofReal (2 * δ) ≤ μ {ω | (W ω, E₀ ω) ∈ G} := by
  have h0 := lemma0 hcov μ W hM.K_pos hM.meas_rows hM.indep_rows hM.mean_zero hM.isotropic
    hM.subGaussian R hδ hδ1 hd hN
  rw [two_mul]
  exact joint_of_cond μ hM.meas_W hM.meas_E hM.indep hG (measurableSet_design R) hδ.le hδ.le h0
    fun w hw => by rw [hM.law_E.map_eq]; exact hcond w hw.1 hw.2

end LoraRank
