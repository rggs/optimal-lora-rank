import LoraRank.Prob.GaussianMatrix

/-!
# Shifting a standard Gaussian: densities (Cameron–Martin in finite dimension)

* `gaussianReal_map_add_eq_withDensity`: `N(0,1) ∘ (· + a)⁻¹ = N(0,1) · e^{ax − a²/2}`.
* `pi_withDensity`: a product of probability measures with densities is the product measure with
  the product density.
* `stdGaussMatrix_map_add`: for the standard Gaussian matrix law,
  `law(E + A) = law(E) · exp(⟨A, x⟩ − ‖A‖_F²/2)`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace LoraRank

/-- The one-dimensional tilt density `x ↦ e^{ax − a²/2}`. -/
noncomputable def tilt1 (a : ℝ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (a * x - a ^ 2 / 2))

lemma measurable_tilt1 (a : ℝ) : Measurable (tilt1 a) := by
  unfold tilt1; fun_prop

/-- **Shifted standard normal**: `law(G + a) = N(0,1)` with density `e^{ax − a²/2}`. -/
lemma gaussianReal_map_add_eq_withDensity (a : ℝ) :
    (gaussianReal 0 1).map (· + a) = (gaussianReal 0 1).withDensity (tilt1 a) := by
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_tilt1 a)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF_def, tilt1, gaussianPDFReal_def, NNReal.coe_one]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_assoc (√(2 * Real.pi * 1))⁻¹, ← Real.exp_add]
  congr 2
  ring

/-- **Product of densities.** For probability measures `μ i` and densities `f i`,
`∏ᵢ (μ i · f i) = (∏ᵢ μ i) · ∏ᵢ f i(xᵢ)`. -/
lemma pi_withDensity {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (f : ∀ i, X i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have h1 : ∀ x : ∀ i, X i, (Set.univ.pi s).indicator (fun x => ∏ i, f i (x i)) x =
      ∏ i, (s i).indicator (f i) (x i) := fun x => by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [h1]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ
    (fun i (x : ∀ i, X i) => (s i).indicator (f i) (x i))
    (iIndepFun_pi (X := fun i => (s i).indicator (f i))
      fun i => ((hf i).indicator (hs i)).aemeasurable)
    fun i => ((hf i).indicator (hs i)).comp (measurable_pi_apply i)]
  refine prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact (lintegral_map ((hf i).indicator (hs i)) (measurable_pi_apply i)).symm.trans
    (by rw [Measure.pi_map_eval]; simp)

lemma isProbabilityMeasure_withDensity_tilt1 (a : ℝ) :
    IsProbabilityMeasure ((gaussianReal 0 1).withDensity (tilt1 a)) := by
  rw [← gaussianReal_map_add_eq_withDensity]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- **Shifted standard Gaussian vector**: `law(G + a) = law(G) · ∏ᵢ e^{aᵢxᵢ − aᵢ²/2}`. -/
lemma pi_gaussian_map_add {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (· + a) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).withDensity
        (fun x => ∏ i, tilt1 (a i) (x i)) := by
  have hI : ∀ i, IsProbabilityMeasure ((gaussianReal 0 1).withDensity (tilt1 (a i))) :=
    fun i => isProbabilityMeasure_withDensity_tilt1 _
  have hM : ∀ i, SigmaFinite ((gaussianReal 0 1).map (fun x : ℝ => x + a i)) := fun i => by
    rw [gaussianReal_map_add_eq_withDensity]; infer_instance
  have : (fun x : ι → ℝ => x + a) = fun x i => x i + a i := rfl
  rw [this, Measure.pi_map_pi (fun i => (measurable_add_const (a i)).aemeasurable)]
  simp_rw [gaussianReal_map_add_eq_withDensity]
  exact pi_withDensity _ _ fun i => measurable_tilt1 _

lemma measurable_prod_tilt1 {ι : Type} [Fintype ι] (a : ι → ℝ) :
    Measurable fun x : ι → ℝ => ∏ i, tilt1 (a i) (x i) :=
  Finset.measurable_prod _ fun i _ => (measurable_tilt1 _).comp (measurable_pi_apply i)

lemma isProbabilityMeasure_pi_tilt {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    IsProbabilityMeasure ((Measure.pi fun _ : ι => gaussianReal 0 1).withDensity
      (fun x => ∏ i, tilt1 (a i) (x i))) := by
  rw [← pi_gaussian_map_add]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- The Gaussian tilt density on matrices, `x ↦ exp(⟨A, x⟩ − ‖A‖_F²/2)`. -/
noncomputable def tiltM {m n : Type} [Fintype m] [Fintype n] (A x : Matrix m n ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ i, ∑ k, (A i k * x i k - A i k ^ 2 / 2)))

lemma tiltM_eq_prod {m n : Type} [Fintype m] [Fintype n] (A x : Matrix m n ℝ) :
    tiltM A x = ∏ i, ∏ k, tilt1 (A i k) (x i k) := by
  simp only [tiltM, tilt1, Real.exp_sum]
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
  exact prod_congr rfl fun i _ => ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity

lemma measurable_tiltM {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Measurable (tiltM A) := by
  unfold tiltM
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
  exact ((measurable_const.mul ((measurable_pi_apply k).comp
    (measurable_pi_apply (X := fun _ : m => n → ℝ) i))).sub measurable_const)

lemma pi_pi_gaussian_map_add {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : m → n → ℝ) :
    (Measure.pi fun _ : m => Measure.pi fun _ : n => gaussianReal 0 1).map (· + A) =
      (Measure.pi fun _ : m => Measure.pi fun _ : n => gaussianReal 0 1).withDensity
        (fun x => ∏ i, ∏ k, tilt1 (A i k) (x i k)) := by
  have hI : ∀ i, IsProbabilityMeasure ((Measure.pi fun _ : n => gaussianReal 0 1).withDensity
      (fun x => ∏ k, tilt1 (A i k) (x k))) := fun i => isProbabilityMeasure_pi_tilt _
  have hM : ∀ i, SigmaFinite ((Measure.pi fun _ : n => gaussianReal 0 1).map
      (fun x : n → ℝ => x + A i)) := fun i => by
    rw [pi_gaussian_map_add]; infer_instance
  have : (fun x : m → n → ℝ => x + A) = fun x i => x i + A i := rfl
  rw [this, Measure.pi_map_pi (fun i => (measurable_add_const (A i)).aemeasurable)]
  simp_rw [pi_gaussian_map_add]
  exact pi_withDensity _ _ fun i => measurable_prod_tilt1 _

/-- **Shifted standard Gaussian matrix** (finite-dimensional Cameron–Martin):
`law(E + A) = law(E) · exp(⟨A, x⟩ − ‖A‖_F²/2)`. -/
theorem stdGaussMatrix_map_add {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n ℝ) :
    (Hyp.stdGaussMatrix m n).map (· + A) = (Hyp.stdGaussMatrix m n).withDensity (tiltM A) := by
  have h := pi_pi_gaussian_map_add (m := m) (n := n) A
  have e : (tiltM A) = fun x : Matrix m n ℝ => ∏ i, ∏ k, tilt1 (A i k) (x i k) :=
    funext fun x => tiltM_eq_prod A x
  rw [e]
  exact h

end LoraRank
