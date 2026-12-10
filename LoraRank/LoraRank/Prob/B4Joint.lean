import LoraRank.Prob.B4Pilot
import LoraRank.Prob.Joint

/-!
# Proposition B4, end to end (design and noise jointly)

* `msv_eq_of_transpose_mul_eq`: singular values depend only on `AᵀA`.
* `msv_pilotM`: `σᵢ(M̂_ℓ) = σᵢ(n^{-1/2} X_ℓ (Δ̂^OLS_ℓ)ᵀ)`, a formula without the matrix square root,
  so the pilot ranks `r̂` are measurable functions of `(X, Z)` (`measurable_pilotRank`).
* `measurableSet_B4_event`: the B4 event (items 1 and 2) is jointly measurable.
* `B4_joint` (`SampleCovBound`, `GaussianOpNormBound`): with probability at least `1 − 4.1δ` over
  design and noise, items 1–2 of Proposition B4 hold; `B4_joint_5δ` is the paper's `1 − 5δ` form.
  Lemma 0 contributes `δ`, the noise event `3.1δ` (Step 1: `δ`; Step 4: `2.1δ`).
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Matrix ENNReal MatrixOrder

namespace LoraRank

section sv

variable {m m' n : Type} [Fintype m] [Fintype m'] [Fintype n] [DecidableEq m] [DecidableEq m']
  [DecidableEq n]

lemma eigenvalues_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S₁ S₂ : E →ₗ[ℝ] E} (h₁ : S₁.IsSymmetric) (h₂ : S₂.IsSymmetric)
    (h : S₁ = S₂) {k : ℕ} (hk : Module.finrank ℝ E = k) : h₁.eigenvalues hk = h₂.eigenvalues hk := by
  subst h; rfl

/-- Singular values depend only on `AᵀA`. -/
theorem msv_eq_of_transpose_mul_eq {A : Matrix m n ℝ} {B : Matrix m' n ℝ} (h : Aᵀ * A = Bᵀ * B) (i : ℕ) :
    msv A i = msv B i := by
  have hT : LinearMap.adjoint (Matrix.toEuclideanLin A) ∘ₗ Matrix.toEuclideanLin A =
      LinearMap.adjoint (Matrix.toEuclideanLin B) ∘ₗ Matrix.toEuclideanLin B := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      conjTranspose_eq_transpose_of_trivial, ← Matrix.toLpLin_mul, ← Matrix.toLpLin_mul, h]
  have he := eigenvalues_congr (Matrix.toEuclideanLin A).isSymmetric_adjoint_comp_self
    (Matrix.toEuclideanLin B).isSymmetric_adjoint_comp_self hT (rfl : Module.finrank ℝ _ = _)
  simp only [msv, sv, LinearMap.singularValues, he]

end sv

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
  {d : ι → Type} [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)]
  {s : Type} [Fintype s] [DecidableEq s]

lemma hatS_eq (X : Matrix s (Σ ℓ, d ℓ) ℝ) (ℓ : ι) :
    hatS X ℓ = ((Fintype.card s : ℝ))⁻¹ • ((blk X ℓ)ᵀ * blk X ℓ) := by
  ext i j
  simp only [hatS, empCov, submatrix_apply]
  rfl

lemma hatS_posSemidef' (X : Matrix s (Σ ℓ, d ℓ) ℝ) (ℓ : ι) : (hatS X ℓ).PosSemidef := by
  rw [hatS_eq]
  refine PosSemidef.smul ?_ (by positivity)
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self (blk X ℓ)

/-- **`σᵢ(M̂_ℓ)` without the square root**: `σᵢ(Δ̂^OLS_ℓ Σ̂_ℓ^{1/2}) = σᵢ(n^{-1/2} X_ℓ (Δ̂^OLS_ℓ)ᵀ)`. -/
theorem msv_pilotM (X : Matrix s (Σ ℓ, d ℓ) ℝ) (Z : Matrix s κ ℝ) (ℓ : ι) (i : ℕ) :
    msv (pilotM X Z ℓ) i =
      msv (Real.sqrt ((Fintype.card s : ℝ))⁻¹ • (blk X ℓ * (blk (ols X Z) ℓ)ᵀ)) i := by
  have hQ := sqrt_mul_transpose_sqrt (hatS_posSemidef' X ℓ)
  have hL : pilotM X Z ℓ * (pilotM X Z ℓ)ᵀ = ((Fintype.card s : ℝ))⁻¹ •
      (blk (ols X Z) ℓ * ((blk X ℓ)ᵀ * blk X ℓ) * (blk (ols X Z) ℓ)ᵀ) := by
    rw [pilotM, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt (hatS X ℓ)), hQ,
      hatS_eq, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  have hR : (Real.sqrt ((Fintype.card s : ℝ))⁻¹ • (blk X ℓ * (blk (ols X Z) ℓ)ᵀ))ᵀ *
      (Real.sqrt ((Fintype.card s : ℝ))⁻¹ • (blk X ℓ * (blk (ols X Z) ℓ)ᵀ)) =
      ((Fintype.card s : ℝ))⁻¹ •
      (blk (ols X Z) ℓ * ((blk X ℓ)ᵀ * blk X ℓ) * (blk (ols X Z) ℓ)ᵀ) := by
    rw [transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt (by positivity)]
    simp only [Matrix.mul_assoc]
  have hAB : ((pilotM X Z ℓ)ᵀ)ᵀ * (pilotM X Z ℓ)ᵀ =
      (Real.sqrt ((Fintype.card s : ℝ))⁻¹ • (blk X ℓ * (blk (ols X Z) ℓ)ᵀ))ᵀ *
      (Real.sqrt ((Fintype.card s : ℝ))⁻¹ • (blk X ℓ * (blk (ols X Z) ℓ)ᵀ)) := by
    rw [transpose_transpose, hL, hR]
  have h1 : msv (pilotM X Z ℓ)ᵀ i = msv (pilotM X Z ℓ) i := msv_transpose (pilotM X Z ℓ) i
  rw [← h1]
  exact msv_eq_of_transpose_mul_eq hAB i

/-- Matrix inversion is measurable. -/
lemma measurable_matrix_inv {n : Type} [Fintype n] [DecidableEq n] :
    Measurable fun M : Matrix n n ℝ => M⁻¹ := by
  have h : (fun M : Matrix n n ℝ => M⁻¹) =
      (fun q : ℝ × Matrix n n ℝ => q.1 • q.2.adjugate) ∘ fun M => (M.det⁻¹, M) := by
    funext M; simp only [Function.comp_apply, Matrix.inv_def, Ring.inverse_eq_inv]
  rw [h]
  refine (Continuous.measurable ?_).comp ?_
  · exact continuous_fst.smul (continuous_snd.matrix_adjugate)
  · exact (measurable_inv.comp (continuous_id.matrix_det).measurable).prodMk measurable_id

lemma continuous_blk {m : Type} (ℓ : ι) :
    Continuous fun Δ : Matrix m (Σ ℓ, d ℓ) ℝ => blk Δ ℓ :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (⟨ℓ, j⟩ : Σ ℓ, d ℓ)).comp (continuous_apply i)

/-- `(w, e) ↦ σᵢ(M̂_ℓ)` for the design `X = wRᵀ` and response `Z = XΔ*ᵀ + σe` is measurable. -/
lemma measurable_msv_pilotM (Rb : Matrix (Σ ℓ, d ℓ) (Σ ℓ, d ℓ) ℝ) (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ)
    (σ : ℝ) (ℓ : ι) (i : ℕ) :
    Measurable fun p : Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ =>
      msv (pilotM (p.1 * Rbᵀ) (p.1 * Rbᵀ * Δsᵀ + σ • p.2) ℓ) i := by
  set c := Real.sqrt ((Fintype.card s : ℝ))⁻¹
  let T := (Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ) × Matrix (Σ ℓ, d ℓ) (Σ ℓ, d ℓ) ℝ
  have hX : Continuous fun q : T => q.1.1 * Rbᵀ :=
    (continuous_fst.comp continuous_fst).matrix_mul continuous_const
  have hZ : Continuous fun q : T => q.1.1 * Rbᵀ * Δsᵀ + σ • q.1.2 :=
    (hX.matrix_mul continuous_const).add ((continuous_snd.comp continuous_fst).const_smul σ)
  have hO : Continuous fun q : T => (q.1.1 * Rbᵀ * Δsᵀ + σ • q.1.2)ᵀ * (q.1.1 * Rbᵀ) * q.2 :=
    (hZ.matrix_transpose.matrix_mul hX).matrix_mul continuous_snd
  have hc : Continuous fun q : T => msv (c • (blk (q.1.1 * Rbᵀ) ℓ *
      (blk ((q.1.1 * Rbᵀ * Δsᵀ + σ • q.1.2)ᵀ * (q.1.1 * Rbᵀ) * q.2) ℓ)ᵀ)) i :=
    (continuous_msv i).comp ((((continuous_blk ℓ).comp hX).matrix_mul
      ((continuous_blk ℓ).comp hO).matrix_transpose).const_smul c)
  have hinv : Measurable fun p : Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ =>
      ((p.1 * Rbᵀ)ᵀ * (p.1 * Rbᵀ))⁻¹ :=
    measurable_matrix_inv.comp (Continuous.measurable
      ((continuous_fst.matrix_mul continuous_const).matrix_transpose.matrix_mul
        (continuous_fst.matrix_mul continuous_const)))
  have e : (fun p : Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ =>
      msv (pilotM (p.1 * Rbᵀ) (p.1 * Rbᵀ * Δsᵀ + σ • p.2) ℓ) i) =
      (fun q : T => msv (c • (blk (q.1.1 * Rbᵀ) ℓ *
        (blk ((q.1.1 * Rbᵀ * Δsᵀ + σ • q.1.2)ᵀ * (q.1.1 * Rbᵀ) * q.2) ℓ)ᵀ)) i) ∘
      fun p => (p, ((p.1 * Rbᵀ)ᵀ * (p.1 * Rbᵀ))⁻¹) := by
    funext p; exact msv_pilotM _ _ ℓ i
  rw [e]
  exact hc.measurable.comp (measurable_id.prodMk hinv)

variable [LinearOrder ι]

/-- The pilot ranks are measurable functions of `(w, e)`. -/
lemma measurable_pilotRank (A : AllocProblem ι) (Rb : Matrix (Σ ℓ, d ℓ) (Σ ℓ, d ℓ) ℝ)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) (σ : ℝ) :
    Measurable fun p : Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ =>
      pilotRank A (p.1 * Rbᵀ) (p.1 * Rbᵀ * Δsᵀ + σ • p.2) := by
  refine measurable_pi_iff.2 fun ℓ => ?_
  simp only [pilotRank, card_filter]
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const ((measurable_msv_pilotM Rb Δs σ ℓ i).pow_const 2)

/-- A predicate evaluated at a measurable `ℕ`-vector is measurable if it is for each value. -/
lemma measurableSet_of_countable_eval {α : Type*} [MeasurableSpace α] {f : α → ι → ℕ}
    (hf : Measurable f) {P : (ι → ℕ) → α → Prop} (hP : ∀ c, MeasurableSet {p | P c p}) :
    MeasurableSet {p | P (f p) p} := by
  have : {p | P (f p) p} = ⋃ c, f ⁻¹' {c} ∩ {p | P c p} := by
    ext p; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h => ⟨f p, rfl, h⟩, fun ⟨c, hc, h⟩ => by subst hc; exact h⟩
  rw [this]
  exact MeasurableSet.iUnion fun c => (hf (measurableSet_singleton c)).inter (hP c)

/-- **The B4 event is jointly measurable** in `(w, e)`. -/
theorem measurableSet_B4_event (A : AllocProblem ι) (Rb : Matrix (Σ ℓ, d ℓ) (Σ ℓ, d ℓ) ℝ)
    (S : Matrix (Σ ℓ, d ℓ) (Σ ℓ, d ℓ) ℝ) (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) (σ c : ℝ) :
    MeasurableSet {p : Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ |
      (∀ r, A.Feasible r →
        A.F (pilotRank A (p.1 * Rbᵀ) (p.1 * Rbᵀ * Δsᵀ + σ • p.2)) ≤ 4 * A.F r) ∧
      ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
        (∀ ℓ, (blk Δh ℓ).rank ≤ pilotRank A (p.1 * Rbᵀ) (p.1 * Rbᵀ * Δsᵀ + σ • p.2) ℓ) →
        (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤
            pilotRank A (p.1 * Rbᵀ) (p.1 * Rbᵀ * Δsᵀ + σ • p.2) ℓ) →
          empLoss (p.1 * Rbᵀ) Δs (σ • p.2) Δh ≤ empLoss (p.1 * Rbᵀ) Δs (σ • p.2) Δ) →
        ∀ r, A.Feasible r → wSq (Δh - Δs) S ≤ 96 * A.F r + c} := by
  have hf := measurable_pilotRank A Rb Δs σ (s := s)
  have h1 := measurableSet_of_countable_eval hf (P := fun rh _ => ∀ r, A.Feasible r →
    A.F rh ≤ 4 * A.F r) fun _ => MeasurableSet.const _
  have h2 : MeasurableSet {p : Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ | ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
      (∀ ℓ, (blk Δh ℓ).rank ≤ pilotRank A (p.1 * Rbᵀ) (p.1 * Rbᵀ * Δsᵀ + σ • p.2) ℓ) →
      (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤
          pilotRank A (p.1 * Rbᵀ) (p.1 * Rbᵀ * Δsᵀ + σ • p.2) ℓ) →
        empLoss (p.1 * Rbᵀ) Δs (σ • p.2) Δh ≤ empLoss (p.1 * Rbᵀ) Δs (σ • p.2) Δ) →
      ∀ r, A.Feasible r → wSq (Δh - Δs) S ≤ 96 * A.F r + c} := ?_
  · exact h1.inter h2
  refine measurableSet_of_countable_eval hf (P := fun rh p => ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
    (∀ ℓ, (blk Δh ℓ).rank ≤ rh ℓ) → (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ rh ℓ) →
      empLoss (p.1 * Rbᵀ) Δs (σ • p.2) Δh ≤ empLoss (p.1 * Rbᵀ) Δs (σ • p.2) Δ) →
    ∀ r, A.Feasible r → wSq (Δh - Δs) S ≤ 96 * A.F r + c) fun rh => ?_
  have : {p : Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ | ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
      (∀ ℓ, (blk Δh ℓ).rank ≤ rh ℓ) → (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ,
        (∀ ℓ, (blk Δ ℓ).rank ≤ rh ℓ) →
        empLoss (p.1 * Rbᵀ) Δs (σ • p.2) Δh ≤ empLoss (p.1 * Rbᵀ) Δs (σ • p.2) Δ) →
      ∀ r, A.Feasible r → wSq (Δh - Δs) S ≤ 96 * A.F r + c} =
      ⋂ r ∈ {r | A.Feasible r}, {p | ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
        (∀ ℓ, (blk Δh ℓ).rank ≤ rh ℓ) → (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ,
          (∀ ℓ, (blk Δ ℓ).rank ≤ rh ℓ) →
          empLoss (p.1 * Rbᵀ) Δs (σ • p.2) Δh ≤ empLoss (p.1 * Rbᵀ) Δs (σ • p.2) Δ) →
        wSq (Δh - Δs) S ≤ 96 * A.F r + c} := by
    ext p
    simp only [Set.mem_iInter]
    exact ⟨fun h r hr Δh h1 h2 => h Δh h1 h2 r hr, fun h Δh h1 h2 r hr => h r hr Δh h1 h2⟩
  rw [this]
  exact MeasurableSet.biInter (Set.to_countable _) fun r _ =>
    measurableSet_good_blockRank Rb S Δs σ rh _

/-- **Proposition B4, items 1–2, end to end** (`SampleCovBound`, `GaussianOpNormBound`). With
probability at least `1 − 4.1δ` over design and noise: (1) `F(r̂) ≤ 4 F(r)` and (2) every
block-rank-`r̂` minimizer has `R(Δ̂_{r̂}) ≤ 96 F(r) + c₂σ² log(1/δ)/n`, for every admissible `r`.
Lemma 0 contributes `δ`; Step 1 `δ`; Step 4 `2.1δ`. -/
theorem B4_joint (hcov : Hyp.SampleCovBound) (hGauss : Hyp.GaussianOpNormBound) [Nonempty ι]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Matrix s (Σ ℓ, d ℓ) ℝ} {E₀ : Ω → Matrix s κ ℝ} {K : ℝ} (hM : DesignModel μ W E₀ K)
    {R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ} (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) {δ : ℝ} (hδ : 0 < δ)
    (hδe : δ ≤ Real.exp (-1)) (hd : 1 ≤ Fintype.card (Σ ℓ, d ℓ))
    (hN : lemma0Const hcov * K ^ 4 * (Fintype.card (Σ ℓ, d ℓ) + Real.log (1 / δ)) ≤
      Fintype.card s)
    (hw : ∀ ℓ, Real.log (Fintype.card ι / δ) ≤ Fintype.card (d ℓ) + Fintype.card κ)
    (hk : 0 < Fintype.card κ) :
    1 - ENNReal.ofReal (4.1 * δ) ≤ μ {ω |
      (∀ r, (matProblem κ d Δs R σ (Fintype.card s) hk).Feasible r →
        (matProblem κ d Δs R σ (Fintype.card s) hk).F
          (pilotRank (matProblem κ d Δs R σ (Fintype.card s) hk) (W ω * (blockDiagonal' R)ᵀ)
            (W ω * (blockDiagonal' R)ᵀ * Δsᵀ + σ • E₀ ω)) ≤
        4 * (matProblem κ d Δs R σ (Fintype.card s) hk).F r) ∧
      ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
        (∀ ℓ, (blk Δh ℓ).rank ≤ pilotRank (matProblem κ d Δs R σ (Fintype.card s) hk)
          (W ω * (blockDiagonal' R)ᵀ) (W ω * (blockDiagonal' R)ᵀ * Δsᵀ + σ • E₀ ω) ℓ) →
        (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤
            pilotRank (matProblem κ d Δs R σ (Fintype.card s) hk) (W ω * (blockDiagonal' R)ᵀ)
              (W ω * (blockDiagonal' R)ᵀ * Δsᵀ + σ • E₀ ω) ℓ) →
          empLoss (W ω * (blockDiagonal' R)ᵀ) Δs (σ • E₀ ω) Δh ≤
            empLoss (W ω * (blockDiagonal' R)ᵀ) Δs (σ • E₀ ω) Δ) →
        ∀ r, (matProblem κ d Δs R σ (Fintype.card s) hk).Feasible r →
          wSq (Δh - Δs) (blockDiagonal' fun ℓ => R ℓ * (R ℓ)ᵀ) ≤
            96 * (matProblem κ d Δs R σ (Fintype.card s) hk).F r +
              3072 * σ ^ 2 * Real.log (1 / δ) / Fintype.card s} := by
  have hδ1 : δ ≤ 1 := hδe.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hBD := blockDiagonal'_mul_transpose (R := R) (S := fun ℓ => R ℓ * (R ℓ)ᵀ) fun _ => rfl
  have h0 := lemma0 hcov μ W hM.K_pos hM.meas_rows hM.indep_rows hM.mean_zero hM.isotropic
    hM.subGaussian (blockDiagonal' R) hδ hδ1 hd hN
  have h := joint_of_cond μ hM.meas_W hM.meas_E hM.indep
    (measurableSet_B4_event (matProblem κ d Δs R σ (Fintype.card s) hk) (blockDiagonal' R)
      (blockDiagonal' fun ℓ => R ℓ * (R ℓ)ᵀ) Δs σ
      (3072 * σ ^ 2 * Real.log (1 / δ) / Fintype.card s))
    (measurableSet_design (blockDiagonal' R)) hδ.le (by positivity : (0 : ℝ) ≤ 3.1 * δ) h0
    fun w hwD => by
      rw [hM.law_E.map_eq]
      have h₁ := hwD.1; have h₂ := hwD.2
      rw [hBD] at h₁ h₂
      exact B4_cond hGauss (Hyp.stdGaussMatrix s κ) (w * (blockDiagonal' R)ᵀ)
        (S := fun ℓ => R ℓ * (R ℓ)ᵀ) (fun _ => rfl) hdet hn h₁ h₂ Δs hσ id HasLaw.id hδ hδe hw hk
  rw [show δ + 3.1 * δ = 4.1 * δ by ring] at h
  exact h

/-- **Proposition B4, end to end, the paper's `1 − 5δ` form.** -/
theorem B4_joint_5δ (hcov : Hyp.SampleCovBound) (hGauss : Hyp.GaussianOpNormBound) [Nonempty ι]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Matrix s (Σ ℓ, d ℓ) ℝ} {E₀ : Ω → Matrix s κ ℝ} {K : ℝ} (hM : DesignModel μ W E₀ K)
    {R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ} (hdet : ∀ ℓ, IsUnit (R ℓ).det) (hn : 0 < Fintype.card s)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) {σ : ℝ} (hσ : 0 < σ) {δ : ℝ} (hδ : 0 < δ)
    (hδe : δ ≤ Real.exp (-1)) (hd : 1 ≤ Fintype.card (Σ ℓ, d ℓ))
    (hN : lemma0Const hcov * K ^ 4 * (Fintype.card (Σ ℓ, d ℓ) + Real.log (1 / δ)) ≤
      Fintype.card s)
    (hw : ∀ ℓ, Real.log (Fintype.card ι / δ) ≤ Fintype.card (d ℓ) + Fintype.card κ)
    (hk : 0 < Fintype.card κ) :
    1 - ENNReal.ofReal (5 * δ) ≤ μ {ω |
      (∀ r, (matProblem κ d Δs R σ (Fintype.card s) hk).Feasible r →
        (matProblem κ d Δs R σ (Fintype.card s) hk).F
          (pilotRank (matProblem κ d Δs R σ (Fintype.card s) hk) (W ω * (blockDiagonal' R)ᵀ)
            (W ω * (blockDiagonal' R)ᵀ * Δsᵀ + σ • E₀ ω)) ≤
        4 * (matProblem κ d Δs R σ (Fintype.card s) hk).F r) ∧
      ∀ Δh : Matrix κ (Σ ℓ, d ℓ) ℝ,
        (∀ ℓ, (blk Δh ℓ).rank ≤ pilotRank (matProblem κ d Δs R σ (Fintype.card s) hk)
          (W ω * (blockDiagonal' R)ᵀ) (W ω * (blockDiagonal' R)ᵀ * Δsᵀ + σ • E₀ ω) ℓ) →
        (∀ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤
            pilotRank (matProblem κ d Δs R σ (Fintype.card s) hk) (W ω * (blockDiagonal' R)ᵀ)
              (W ω * (blockDiagonal' R)ᵀ * Δsᵀ + σ • E₀ ω) ℓ) →
          empLoss (W ω * (blockDiagonal' R)ᵀ) Δs (σ • E₀ ω) Δh ≤
            empLoss (W ω * (blockDiagonal' R)ᵀ) Δs (σ • E₀ ω) Δ) →
        ∀ r, (matProblem κ d Δs R σ (Fintype.card s) hk).Feasible r →
          wSq (Δh - Δs) (blockDiagonal' fun ℓ => R ℓ * (R ℓ)ᵀ) ≤
            96 * (matProblem κ d Δs R σ (Fintype.card s) hk).F r +
              3072 * σ ^ 2 * Real.log (1 / δ) / Fintype.card s} :=
  le_trans (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (by linarith)) 1)
    (B4_joint hcov hGauss hM hdet hn Δs hσ hδ hδe hd hN hw hk)

end LoraRank
