import LoraRank.Lower.GaussianShift
import LoraRank.LinAlg.Nuclear
import LoraRank.Prob.LemmaBN

/-!
# KL divergence in the Gaussian linear model (Theorem A(ii), Step 4)

The data law of the whitened model is `P_M = law(W, WMᵀ + σE)` with `W` (`n × p`) and `E`
(`n × q`) independent with i.i.d. `N(0,1)` entries (`dataLaw`).

* `frobInner_stdGaussMatrix_moments`: `⟨x, C⟩ ∼ N(0, ‖C‖_F²)` has mean `0` and second moment `‖C‖_F²`.
* `shiftLaw_eq_withDensity`: `law(W, E + WBᵀ) = law(W, E) · exp(⟨WBᵀ, E⟩ − ‖WBᵀ‖_F²/2)`.
* `klDiv_shiftLaw`: `KL(law(W, E + WBᵀ) ‖ law(W, E)) = n‖B‖_F²/2`.
* `klDiv_dataLaw_le` (**Step 4**): `KL(P_M ‖ P_{M'}) ≤ n‖M − M'‖_F²/(2σ²)`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix InformationTheory
open scoped ENNReal NNReal

namespace LoraRank

instance (m n : Type) [Fintype m] [Fintype n] : SecondCountableTopology (Matrix m n ℝ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℝ))

section moments

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

instance (m n : Type) [Fintype m] [Fintype n] :
    IsProbabilityMeasure (Hyp.stdGaussMatrix m n) :=
  (inferInstance : IsProbabilityMeasure (Measure.pi fun _ : m => Measure.pi fun _ : n =>
    gaussianReal 0 1))

lemma measurable_frobInner_left (C : Matrix m n ℝ) :
    Measurable fun x : Matrix m n ℝ => frobInner x C := by
  unfold frobInner
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp (measurable_pi_apply (X := fun _ : m => n → ℝ) i)).mul
      measurable_const

/-- Moments of `⟨x, C⟩` under the standard Gaussian matrix law. -/
lemma frobInner_stdGaussMatrix_moments (C : Matrix m n ℝ) :
    Integrable (fun x => frobInner x C) (Hyp.stdGaussMatrix m n) ∧
      ∫ x, frobInner x C ∂(Hyp.stdGaussMatrix m n) = 0 ∧
      Integrable (fun x => frobInner x C ^ 2) (Hyp.stdGaussMatrix m n) ∧
      ∫ x, frobInner x C ^ 2 ∂(Hyp.stdGaussMatrix m n) = frobSq C := by
  have hmap := map_frobInner_stdGaussMatrix C
  have hg := measurable_frobInner_left C
  have i1 : Integrable id (gaussianReal 0 (frobSq C).toNNReal) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (frobSq C).toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← hmap] at i1 i2
  refine ⟨(integrable_map_measure (by fun_prop) hg.aemeasurable).1 i1, ?_,
    (integrable_map_measure (by fun_prop) hg.aemeasurable).1 i2, ?_⟩
  · have := integral_map (μ := Hyp.stdGaussMatrix m n) hg.aemeasurable
      (f := fun y : ℝ => y) (by fun_prop)
    rw [← this, hmap, integral_id_gaussianReal]
  · have := integral_map (μ := Hyp.stdGaussMatrix m n) hg.aemeasurable
      (f := fun y : ℝ => y ^ 2) (by fun_prop)
    have hv := variance_of_integral_eq_zero (X := id)
      (μ := gaussianReal 0 (frobSq C).toNNReal) aemeasurable_id integral_id_gaussianReal
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ (frobSq_nonneg C)] at hv
    rw [← this, hmap]
    exact hv.symm

end moments

section shift

variable {s p q : Type} [Fintype s] [Fintype p] [Fintype q] [DecidableEq s] [DecidableEq p]
  [DecidableEq q]

/-- The joint law of `(W, E)`. -/
noncomputable abbrev baseLaw (s p q : Type) [Fintype s] [Fintype p] [Fintype q] :
    Measure (Matrix s p ℝ × Matrix s q ℝ) :=
  (Hyp.stdGaussMatrix s p).prod (Hyp.stdGaussMatrix s q)

/-- The shift `(w, e) ↦ (w, e + wBᵀ)`. -/
def shiftB (B : Matrix q p ℝ) (x : Matrix s p ℝ × Matrix s q ℝ) : Matrix s p ℝ × Matrix s q ℝ :=
  (x.1, x.2 + x.1 * Bᵀ)

lemma continuous_shiftB (B : Matrix q p ℝ) : Continuous (shiftB (s := s) B) := by
  unfold shiftB; fun_prop

lemma continuous_tiltM_uncurry {m n : Type} [Fintype m] [Fintype n] :
    Continuous fun x : Matrix m n ℝ × Matrix m n ℝ => tiltM x.1 x.2 := by
  unfold tiltM
  refine ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp ?_)
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
  have h1 : Continuous fun x : Matrix m n ℝ × Matrix m n ℝ => x.1 i k :=
    (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)
  have h2 : Continuous fun x : Matrix m n ℝ × Matrix m n ℝ => x.2 i k :=
    (continuous_apply k).comp ((continuous_apply i).comp continuous_snd)
  exact (h1.mul h2).sub ((h1.pow 2).div_const 2)

/-- The tilt density of the shifted joint law. -/
noncomputable def shiftDens (B : Matrix q p ℝ) (x : Matrix s p ℝ × Matrix s q ℝ) : ℝ≥0∞ :=
  tiltM (x.1 * Bᵀ) x.2

lemma measurable_shiftDens (B : Matrix q p ℝ) : Measurable (shiftDens (s := s) B) := by
  have : Continuous fun x : Matrix s p ℝ × Matrix s q ℝ => (x.1 * Bᵀ, x.2) := by fun_prop
  exact (continuous_tiltM_uncurry.comp this).measurable

/-- **Joint shift density**: `law(W, E + WBᵀ) = law(W, E) · exp(⟨WBᵀ, E⟩ − ‖WBᵀ‖_F²/2)`. -/
theorem shiftLaw_eq_withDensity (B : Matrix q p ℝ) :
    (baseLaw s p q).map (shiftB B) = (baseLaw s p q).withDensity (shiftDens B) := by
  ext S hS
  have hsh := (continuous_shiftB (s := s) B).measurable
  rw [Measure.map_apply hsh hS, withDensity_apply _ hS, Measure.prod_apply (hsh hS),
    ← lintegral_indicator hS, lintegral_prod _
      ((measurable_shiftDens B).indicator hS).aemeasurable]
  refine lintegral_congr fun w => ?_
  have hS' : MeasurableSet (Prod.mk w ⁻¹' S) := measurable_prodMk_left hS
  have h1 : (Hyp.stdGaussMatrix s q) (Prod.mk w ⁻¹' (shiftB B ⁻¹' S)) =
      ((Hyp.stdGaussMatrix s q).map (· + w * Bᵀ)) (Prod.mk w ⁻¹' S) := by
    rw [Measure.map_apply (measurable_add_const _) hS']; rfl
  rw [h1, stdGaussMatrix_map_add, withDensity_apply _ hS', ← lintegral_indicator hS']
  rfl

/-- The row-`i` matrix carrying the `k`-th row of `B`: `(wBᵀ)_{ik} = ⟨w, Cᵢₖ⟩`. -/
def rowMat (B : Matrix q p ℝ) (i : s) (k : q) : Matrix s p ℝ :=
  Matrix.of fun i' j => if i' = i then B k j else 0

lemma mul_transpose_apply_eq_frobInner (B : Matrix q p ℝ) (w : Matrix s p ℝ) (i : s) (k : q) :
    (w * Bᵀ) i k = frobInner w (rowMat B i k) := by
  rw [Matrix.mul_apply]
  simp [frobInner, rowMat, mul_ite, mul_zero]

lemma sum_frobSq_rowMat (B : Matrix q p ℝ) :
    ∑ i : s, ∑ k, frobSq (rowMat B i k) = Fintype.card s * frobSq B := by
  have : ∀ (i : s) (k : q), frobSq (rowMat B i k) = ∑ j, B k j ^ 2 := fun i k => by
    simp [frobSq, rowMat, ite_pow]
  simp_rw [this]
  rw [sum_const, card_univ, nsmul_eq_mul]
  rfl

lemma frobInner_single (e : Matrix s q ℝ) (i : s) (k : q) :
    frobInner e (Matrix.single i k 1) = e i k := by
  simp [frobInner, Matrix.single_apply, mul_ite, ite_and]

/-- The log-density `φ(w, e) = ⟨wBᵀ, e⟩ − ‖wBᵀ‖_F²/2`. -/
noncomputable def shiftLogDens (B : Matrix q p ℝ) (x : Matrix s p ℝ × Matrix s q ℝ) : ℝ :=
  ∑ i, ∑ k, ((x.1 * Bᵀ) i k * x.2 i k - (x.1 * Bᵀ) i k ^ 2 / 2)

lemma shiftLogDens_shiftB (B : Matrix q p ℝ) (x : Matrix s p ℝ × Matrix s q ℝ) :
    shiftLogDens B (shiftB B x) =
      ∑ i, ∑ k, (frobInner x.1 (rowMat B i k) * frobInner x.2 (Matrix.single i k 1) +
        frobInner x.1 (rowMat B i k) ^ 2 / 2) := by
  simp only [shiftLogDens, shiftB, Matrix.add_apply]
  simp only [mul_transpose_apply_eq_frobInner, frobInner_single]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  ring

lemma integrable_shiftTerm (B : Matrix q p ℝ) (i : s) (k : q) :
    Integrable (fun x : Matrix s p ℝ × Matrix s q ℝ => frobInner x.1 (rowMat B i k) *
      frobInner x.2 (Matrix.single i k 1) + frobInner x.1 (rowMat B i k) ^ 2 / 2)
      (baseLaw s p q) := by
  obtain ⟨a1, -, a2, -⟩ := frobInner_stdGaussMatrix_moments (m := s) (n := p) (rowMat B i k)
  obtain ⟨e1, -, -, -⟩ := frobInner_stdGaussMatrix_moments (m := s) (n := q) (Matrix.single i k 1)
  have := (a2.div_const 2).mul_prod (integrable_const (1 : ℝ) (μ := Hyp.stdGaussMatrix s q))
  simp only [mul_one] at this
  exact (a1.mul_prod e1).add this

lemma integrable_shiftLogDens_shiftB (B : Matrix q p ℝ) :
    Integrable (fun x => shiftLogDens B (shiftB B x)) (baseLaw s p q) := by
  simp_rw [shiftLogDens_shiftB]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    integrable_shiftTerm B i k

lemma integral_shiftLogDens_shiftB (B : Matrix q p ℝ) :
    ∫ x, shiftLogDens B (shiftB B x) ∂(baseLaw s p q) = Fintype.card s * frobSq B / 2 := by
  simp_rw [shiftLogDens_shiftB]
  have key : ∀ (i : s) (k : q), ∫ x, (frobInner x.1 (rowMat B i k) *
      frobInner x.2 (Matrix.single i k 1) + frobInner x.1 (rowMat B i k) ^ 2 / 2)
        ∂(baseLaw s p q) = frobSq (rowMat B i k) / 2 := fun i k => by
    obtain ⟨a1, -, a2, a4⟩ := frobInner_stdGaussMatrix_moments (m := s) (n := p) (rowMat B i k)
    obtain ⟨e1, e2, -, -⟩ :=
      frobInner_stdGaussMatrix_moments (m := s) (n := q) (Matrix.single i k 1)
    have i2 := (a2.div_const 2).mul_prod (integrable_const (1 : ℝ) (μ := Hyp.stdGaussMatrix s q))
    simp only [mul_one] at i2
    rw [integral_add (a1.mul_prod e1) i2]
    have h1 := integral_prod_mul (μ := Hyp.stdGaussMatrix s p) (ν := Hyp.stdGaussMatrix s q)
      (fun w => frobInner w (rowMat B i k)) (fun e => frobInner e (Matrix.single i k 1))
    have h2 := integral_prod_mul (μ := Hyp.stdGaussMatrix s p) (ν := Hyp.stdGaussMatrix s q)
      (fun w => frobInner w (rowMat B i k) ^ 2 / 2) (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h2
    rw [h1, h2, e2, mul_zero, zero_add, integral_div, a4]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => integrable_shiftTerm B i k]
  simp_rw [integral_finsetSum _ fun k _ => integrable_shiftTerm B _ k]
  simp_rw [key, ← sum_div, sum_frobSq_rowMat]

lemma shiftDens_eq (B : Matrix q p ℝ) (x : Matrix s p ℝ × Matrix s q ℝ) :
    shiftDens B x = ENNReal.ofReal (Real.exp (shiftLogDens B x)) := rfl

/-- **KL of the shifted joint law**: `KL(law(W, E + WBᵀ) ‖ law(W, E)) = n‖B‖_F²/2`. -/
theorem klDiv_shiftLaw (B : Matrix q p ℝ) :
    klDiv ((baseLaw s p q).map (shiftB B)) (baseLaw s p q) =
      ENNReal.ofReal (Fintype.card s * frobSq B / 2) := by
  have hsh := (continuous_shiftB (s := s) B).measurable
  have hP : IsProbabilityMeasure ((baseLaw s p q).map (shiftB B)) :=
    (Measure.isProbabilityMeasure_map_iff hsh.aemeasurable).2 inferInstance
  have hmeasφ : Measurable (shiftLogDens (s := s) B) := by
    have : Continuous (shiftLogDens (s := s) B) := by
      unfold shiftLogDens
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
      have h1 : Continuous fun x : Matrix s p ℝ × Matrix s q ℝ => (x.1 * Bᵀ) i k :=
        (continuous_apply k).comp ((continuous_apply i).comp (by fun_prop))
      have h2 : Continuous fun x : Matrix s p ℝ × Matrix s q ℝ => x.2 i k :=
        (continuous_apply k).comp ((continuous_apply i).comp continuous_snd)
      exact (h1.mul h2).sub ((h1.pow 2).div_const 2)
    exact this.measurable
  have hac : (baseLaw s p q).map (shiftB B) ≪ baseLaw s p q := by
    rw [shiftLaw_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  have hrn : ∀ᵐ x ∂((baseLaw s p q).map (shiftB B)),
      llr ((baseLaw s p q).map (shiftB B)) (baseLaw s p q) x = shiftLogDens B x := by
    have h := Measure.rnDeriv_withDensity (baseLaw s p q) (measurable_shiftDens (s := s) B)
    rw [← shiftLaw_eq_withDensity] at h
    filter_upwards [hac.ae_le h] with x hx
    rw [llr, hx, shiftDens_eq, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hint : Integrable (shiftLogDens B) ((baseLaw s p q).map (shiftB B)) :=
    (integrable_map_measure hmeasφ.aestronglyMeasurable hsh.aemeasurable).2
      (integrable_shiftLogDens_shiftB B)
  rw [klDiv_of_ac_of_integrable hac (hint.congr (hrn.mono fun x hx => hx.symm)),
    integral_congr_ae hrn, integral_map hsh.aemeasurable hmeasφ.aestronglyMeasurable,
    integral_shiftLogDens_shiftB]
  simp

end shift

/-- The data law of the whitened model: `P_M = law(W, WMᵀ + σE)`. -/
noncomputable def dataLaw (s p q : Type) [Fintype s] [Fintype p] [Fintype q] (σ : ℝ)
    (M : Matrix q p ℝ) : Measure (Matrix s p ℝ × Matrix s q ℝ) :=
  (baseLaw s p q).map fun x => (x.1, x.1 * Mᵀ + σ • x.2)

section data

variable {s p q : Type} [Fintype s] [Fintype p] [Fintype q] [DecidableEq s] [DecidableEq p]
  [DecidableEq q]

lemma continuous_dataMap (σ : ℝ) (M : Matrix q p ℝ) :
    Continuous fun x : Matrix s p ℝ × Matrix s q ℝ => (x.1, x.1 * Mᵀ + σ • x.2) := by fun_prop

instance (σ : ℝ) (M : Matrix q p ℝ) : IsProbabilityMeasure (dataLaw s p q σ M) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_dataMap σ M).measurable.aemeasurable).2
    inferInstance

/-- **Theorem A(ii), Step 4**: `KL(P_M ‖ P_{M'}) ≤ n‖M − M'‖_F²/(2σ²)`. -/
theorem klDiv_dataLaw_le {σ : ℝ} (hσ : 0 < σ) (M M' : Matrix q p ℝ) :
    klDiv (dataLaw s p q σ M) (dataLaw s p q σ M') ≤
      ENNReal.ofReal (Fintype.card s * frobSq (M - M') / (2 * σ ^ 2)) := by
  set B := σ⁻¹ • (M - M')
  have hT := (continuous_dataMap (s := s) σ M').measurable
  have hsh := (continuous_shiftB (s := s) B).measurable
  have hM : dataLaw s p q σ M = ((baseLaw s p q).map (shiftB B)).map
      (fun x : Matrix s p ℝ × Matrix s q ℝ => (x.1, x.1 * M'ᵀ + σ • x.2)) := by
    rw [Measure.map_map hT hsh, dataLaw]
    congr 1
    funext x
    simp only [Function.comp_apply, shiftB, B, Prod.mk.injEq, true_and]
    rw [smul_add, transpose_smul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul,
      transpose_sub, Matrix.mul_sub]
    abel
  rw [hM, dataLaw]
  refine (klDiv_map_le _ _ hT).trans ?_
  rw [klDiv_shiftLaw, frobSq_smul]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

end data

end LoraRank
