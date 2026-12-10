import LoraRank.Lower.GaussianKL
import LoraRank.Lower.FanoEstimation
import LoraRank.Lower.AiiFamily
import LoraRank.LinAlg.WeightedNorm
import LoraRank.Prob.Joint
import LoraRank.LinAlg.Sqrt

/-!
# Theorem A(ii): the minimax lower bound

Gaussian design `x = Rw`, `w ∼ N(0, I)` (`Σ = RRᵀ`), noise `σE`. For every measurable estimator
`Δ̂(X, Z)` there is `Δ* ∈ 𝒜(α, C)` with
`E R(Δ̂) ≥ c C^{1/α} (σ²d/n)^{1 − 1/(2α)}`, where `d = max(d₁, d₂)`, whenever `d ≥ d₀` and
`2 ≤ ρ′ = (c′C²n/(σ²d))^{1/(2α)} ≤ min(d₁, d₂)/2`. The constants are `c = c₀²c₁/512`,
`c′ = 8/c₁ ≥ 1` and `d₀ = 8 log 2/c₁`, from `Hyp.GrassmannianPacking` (`c₀, c₁`); the proof
uses `Hyp.Fano`.

The infimum over estimators is "for every measurable `Δ̂`, some `Δ*` in the class"; the
estimator may depend on `Σ`, `σ` and the class (it is any fixed measurable function).

* `designLaw`: the law of `(X, Z) = (WRᵀ, WRᵀΔᵀ + σE)`.
* `risk_eq_whitened` (Step 1): the risk equals the whitened risk `E‖M̂ − ΔR‖_F²` of
  `M̂(W, Z) = Δ̂(WRᵀ, Z) R` under `dataLaw σ (ΔR)`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix InformationTheory
open scoped ENNReal MatrixOrder

namespace LoraRank

/-- The law of the data `(X, Z) = (WRᵀ, XΔᵀ + σE)` under Gaussian design `x = Rw`. -/
noncomputable def designLaw (s : Type) [Fintype s] {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂]
    (R : Matrix d₁ d₁ ℝ) (σ : ℝ) (Δ : Matrix d₂ d₁ ℝ) : Measure (Matrix s d₁ ℝ × Matrix s d₂ ℝ) :=
  (baseLaw s d₁ d₂).map fun x => (x.1 * Rᵀ, x.1 * Rᵀ * Δᵀ + σ • x.2)

section whiten

variable {s d₁ d₂ : Type} [Fintype s] [Fintype d₁] [Fintype d₂] [DecidableEq s] [DecidableEq d₁]
  [DecidableEq d₂]

lemma designLaw_eq (R : Matrix d₁ d₁ ℝ) (σ : ℝ) (Δ : Matrix d₂ d₁ ℝ) :
    designLaw s R σ Δ = (dataLaw s d₁ d₂ σ (Δ * R)).map
      (fun x : Matrix s d₁ ℝ × Matrix s d₂ ℝ => (x.1 * Rᵀ, x.2)) := by
  have hg : Measurable fun x : Matrix s d₁ ℝ × Matrix s d₂ ℝ => (x.1 * Rᵀ, x.2) :=
    ((continuous_fst.matrix_mul continuous_const).prodMk continuous_snd).measurable
  rw [dataLaw, Measure.map_map hg (continuous_dataMap σ _).measurable, designLaw]
  congr 1
  funext x
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  rw [transpose_mul, Matrix.mul_assoc]

/-- **Step 1 (whitening).** -/
lemma risk_eq_whitened (R : Matrix d₁ d₁ ℝ) (σ : ℝ) (Δ : Matrix d₂ d₁ ℝ)
    (f : Matrix s d₁ ℝ × Matrix s d₂ ℝ → Matrix d₂ d₁ ℝ) (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (wSq (f x - Δ) (R * Rᵀ)) ∂(designLaw s R σ Δ) =
      ∫⁻ x, ENNReal.ofReal (frobSq (f (x.1 * Rᵀ, x.2) * R - Δ * R))
        ∂(dataLaw s d₁ d₂ σ (Δ * R)) := by
  have hg : Measurable fun x : Matrix s d₁ ℝ × Matrix s d₂ ℝ => (x.1 * Rᵀ, x.2) :=
    ((continuous_fst.matrix_mul continuous_const).prodMk continuous_snd).measurable
  have hw : Measurable fun A : Matrix d₂ d₁ ℝ => ENNReal.ofReal (wSq (A - Δ) (R * Rᵀ)) :=
    ENNReal.measurable_ofReal.comp (continuous_wSq Δ (R * Rᵀ)).measurable
  rw [designLaw_eq, lintegral_map (f := fun x => ENNReal.ofReal (wSq (f x - Δ) (R * Rᵀ)))
    (hw.comp hf) hg]
  refine lintegral_congr fun x => ?_
  show ENNReal.ofReal (wSq (f (x.1 * Rᵀ, x.2) - Δ) (R * Rᵀ)) = _
  rw [wSq_eq_frobSq _ rfl, Matrix.sub_mul]

end whiten

/-- Some term is at least a lower bound on the average: `a ≤ N⁻¹ ∑ⱼ gⱼ` gives `a ≤ gⱼ`. -/
lemma exists_le_of_avg_le {N : ℕ} (hN : 0 < N) {a : ℝ≥0∞} {g : Fin N → ℝ≥0∞}
    (h : a ≤ (N : ℝ≥0∞)⁻¹ * ∑ j, g j) : ∃ j, a ≤ g j := by
  have hNne : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨j, -, hj⟩ := ENNReal.exists_le_of_sum_le (s := univ) (f := fun _ => a) (g := g)
    (univ_nonempty_iff.2 ⟨⟨0, hN⟩⟩) (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (N : ℝ≥0∞) * a ≤ N * ((N : ℝ≥0∞)⁻¹ * ∑ j, g j) := by gcongr
        _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hNne (ENNReal.natCast_ne_top N),
            one_mul])
  exact ⟨j, hj⟩

/-- **Theorem A(ii)** (from `GrassmannianPacking` and `Fano`). There are absolute constants
`c, d₀ > 0` and `c′ ≥ 1` such that, for Gaussian design `x = Rw` (`Σ = RRᵀ`), whenever
`d = max(d₁, d₂) ≥ d₀` and `2 ≤ ρ′ = (c′C²n/(σ²d))^{1/(2α)} ≤ min(d₁, d₂)/2`, every measurable
estimator `Δ̂` has some `Δ* ∈ 𝒜(α, C)` (`σᵢ(Δ*R) ≤ C(i+1)^{−α}`) with
`E R(Δ̂) ≥ c C^{1/α}(σ²d/n)^{1 − 1/(2α)}`. -/
theorem theoremA_ii (hPack : Hyp.GrassmannianPacking) (hFano : Hyp.Fano) :
    ∃ c c' d₀ : ℝ, 0 < c ∧ 1 ≤ c' ∧ 0 < d₀ ∧
      ∀ (s : Type) [Fintype s] [DecidableEq s] (d₁ d₂ : ℕ) (R : Matrix (Fin d₁) (Fin d₁) ℝ),
        IsUnit R.det → ∀ σ α C : ℝ, 0 < σ → 1 / 2 < α → 0 < C →
        d₀ ≤ (max d₁ d₂ : ℕ) →
        2 ≤ (c' * C ^ 2 * Fintype.card s / (σ ^ 2 * (max d₁ d₂ : ℕ))) ^ (1 / (2 * α)) →
        (c' * C ^ 2 * Fintype.card s / (σ ^ 2 * (max d₁ d₂ : ℕ))) ^ (1 / (2 * α)) ≤
          (min d₁ d₂ : ℕ) / 2 →
        ∀ f : Matrix s (Fin d₁) ℝ × Matrix s (Fin d₂) ℝ → Matrix (Fin d₂) (Fin d₁) ℝ,
          Measurable f → ∃ Δ : Matrix (Fin d₂) (Fin d₁) ℝ,
            (∀ i : ℕ, msv (Δ * R) i ≤ C * ((i : ℝ) + 1) ^ (-α)) ∧
            ENNReal.ofReal (c * C ^ (1 / α) *
                (σ ^ 2 * (max d₁ d₂ : ℕ) / Fintype.card s) ^ (1 - 1 / (2 * α))) ≤
              ∫⁻ x, ENNReal.ofReal (wSq (f x - Δ) (R * Rᵀ)) ∂(designLaw s R σ Δ) := by
  obtain ⟨c, c', d₀, hc, hc', hd₀, hfam⟩ := aii_family hPack
  refine ⟨c, c', d₀, hc, hc', hd₀, ?_⟩
  intro s _ _ d₁ d₂ R hR σ α C hσ hα hC hd hρ2 hρmin f hf
  obtain ⟨N, M, b, sp, hN, hb, hsp, hsv, hKL, hsep, hratio, hrate⟩ :=
    hfam (Fin d₁) (Fin d₂) (Fintype.card s) σ α C (Nat.cast_nonneg _) hσ hα hC
      (by simpa using hd) (by simpa using hρ2) (by simpa using hρmin)
  simp only [Fintype.card_fin] at hrate
  -- the whitened estimator and Fano
  set Mh : Matrix s (Fin d₁) ℝ × Matrix s (Fin d₂) ℝ → Matrix (Fin d₂) (Fin d₁) ℝ :=
    fun x => f (x.1 * Rᵀ, x.2) * R
  have hMh : Measurable Mh :=
    (Continuous.measurable (continuous_id.matrix_mul continuous_const :
      Continuous fun A : Matrix (Fin d₂) (Fin d₁) ℝ => A * R)).comp
      (hf.comp ((continuous_fst.matrix_mul continuous_const).prodMk continuous_snd).measurable)
  have hF := fano_estimation hFano hN (fun j => dataLaw s (Fin d₁) (Fin d₂) σ (M j)) hb
    (fun j k => (klDiv_dataLaw_le hσ (M j) (M k)).trans (ENNReal.ofReal_le_ofReal (hKL j k)))
    M hsp hsep Mh hMh
  have hF' : ENNReal.ofReal (sp ^ 2 / 2) ≤ (N : ℝ≥0∞)⁻¹ * ∑ j,
      ∫⁻ x, ENNReal.ofReal (frobSq (Mh x - M j)) ∂(dataLaw s (Fin d₁) (Fin d₂) σ (M j)) :=
    (ENNReal.ofReal_le_ofReal hratio).trans hF
  -- some hypothesis has risk at least the average
  obtain ⟨j, hj⟩ := exists_le_of_avg_le (by omega) hF'
  -- the target `Δ* = M_j R⁻¹`
  have hMR : M j * R⁻¹ * R = M j := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hR, Matrix.mul_one]
  refine ⟨M j * R⁻¹, fun i => by rw [hMR]; exact hsv j i, ?_⟩
  rw [risk_eq_whitened R σ _ f hf, hMR]
  exact (ENNReal.ofReal_le_ofReal hrate).trans hj

/-- **Theorem A(ii), `Σ^{1/2}` form** (the paper's statement): design `x = Σ^{1/2}w ∼ N(0, Σ)`
with `Σ ≻ 0`, class `σᵢ(Δ*Σ^{1/2}) ≤ C(i+1)^{−α}`, risk `‖Δ̂ − Δ*‖_Σ²`. -/
theorem theoremA_ii_sqrt (hPack : Hyp.GrassmannianPacking) (hFano : Hyp.Fano) :
    ∃ c c' d₀ : ℝ, 0 < c ∧ 1 ≤ c' ∧ 0 < d₀ ∧
      ∀ (s : Type) [Fintype s] [DecidableEq s] (d₁ d₂ : ℕ) (S : Matrix (Fin d₁) (Fin d₁) ℝ),
        S.PosDef → ∀ σ α C : ℝ, 0 < σ → 1 / 2 < α → 0 < C →
        d₀ ≤ (max d₁ d₂ : ℕ) →
        2 ≤ (c' * C ^ 2 * Fintype.card s / (σ ^ 2 * (max d₁ d₂ : ℕ))) ^ (1 / (2 * α)) →
        (c' * C ^ 2 * Fintype.card s / (σ ^ 2 * (max d₁ d₂ : ℕ))) ^ (1 / (2 * α)) ≤
          (min d₁ d₂ : ℕ) / 2 →
        ∀ f : Matrix s (Fin d₁) ℝ × Matrix s (Fin d₂) ℝ → Matrix (Fin d₂) (Fin d₁) ℝ,
          Measurable f → ∃ Δ : Matrix (Fin d₂) (Fin d₁) ℝ,
            (∀ i : ℕ, msv (Δ * CFC.sqrt S) i ≤ C * ((i : ℝ) + 1) ^ (-α)) ∧
            ENNReal.ofReal (c * C ^ (1 / α) *
                (σ ^ 2 * (max d₁ d₂ : ℕ) / Fintype.card s) ^ (1 - 1 / (2 * α))) ≤
              ∫⁻ x, ENNReal.ofReal (wSq (f x - Δ) S) ∂(designLaw s (CFC.sqrt S) σ Δ) := by
  obtain ⟨c, c', d₀, hc, hc', hd₀, h⟩ := theoremA_ii hPack hFano
  refine ⟨c, c', d₀, hc, hc', hd₀, fun s _ _ d₁ d₂ S hS σ α C hσ hα hC hd hρ1 hρ2 f hf => ?_⟩
  have := h s d₁ d₂ (CFC.sqrt S) (isUnit_det_sqrt hS) σ α C hσ hα hC hd hρ1 hρ2 f hf
  rwa [sqrt_mul_transpose_sqrt hS.posSemidef] at this

end LoraRank
