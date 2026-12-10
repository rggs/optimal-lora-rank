import LoraRank.Hypotheses
import LoraRank.LinAlg.ProjectionDiff
import LoraRank.LinAlg.Nuclear

/-!
# Gaussian matrices

A random `m × n` matrix with independent `N(0,1)` entries is the standard Gaussian vector of the
Hilbert space `MatL2 m n` (rows in `ℓ²`, glued in `ℓ²`: the Frobenius geometry).

* `map_toMatL2_stdGaussMatrix`: the law of `toMatL2 A` is `stdGaussian (MatL2 m n)`.
* `hasLaw_frobInner`: `⟨E, B⟩_F ~ N(0, ‖B‖_F²)` when `E` has independent `N(0,1)` entries.
* `hasLaw_transpose_mul`: **rotation invariance** — if `E` has independent `N(0,1)` entries and
  `QᵀQ = I`, then `QᵀE` has independent `N(0,1)` entries (Lemma 2, Step 2).
-/

open MeasureTheory ProbabilityTheory Complex
open scoped Matrix NNReal ENNReal RealInnerProductSpace

namespace LoraRank

/-- Matrices with the Frobenius inner product: rows in `EuclideanSpace`, glued in `ℓ²`. -/
abbrev MatL2 (m n : Type) [Fintype m] [Fintype n] := PiLp 2 (fun _ : m => EuclideanSpace ℝ n)

variable {m n : Type} [Fintype m] [Fintype n]

/-- The Frobenius embedding of a matrix. -/
def toMatL2 (M : Matrix m n ℝ) : MatL2 m n := WithLp.toLp 2 (fun i => WithLp.toLp 2 (M i))

lemma measurable_toMatL2 : Measurable (toMatL2 (m := m) (n := n)) := by
  unfold toMatL2
  fun_prop

/-- The iid-entries law, seen in `MatL2`, is the standard Gaussian. -/
theorem map_toMatL2_stdGaussMatrix :
    (Hyp.stdGaussMatrix m n).map toMatL2 = stdGaussian (MatL2 m n) := by
  have h1 : (Hyp.stdGaussMatrix m n).map (fun M i => WithLp.toLp 2 (M i)) =
      Measure.pi fun _ : m => stdGaussian (EuclideanSpace ℝ n) := by
    change (Measure.pi fun _ : m => Measure.pi fun _ : n => gaussianReal 0 1).map
        (fun (x : m → n → ℝ) i => WithLp.toLp 2 (x i)) = _
    rw [Measure.pi_map_pi (f := fun (_ : m) (x : n → ℝ) => WithLp.toLp 2 x)
      (fun _ => by fun_prop)]
    simp_rw [map_pi_eq_stdGaussian]
  have h2 : toMatL2 (m := m) (n := n) =
      (WithLp.toLp 2) ∘ (fun (M : Matrix m n ℝ) (i : m) => WithLp.toLp 2 (M i)) := rfl
  rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), h1]
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_pi, charFun_stdGaussian]
  simp_rw [charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  have hn : ‖t‖ ^ 2 = ∑ i, ‖t i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ t
  simp only [← Complex.ofReal_pow, hn]
  push_cast
  simp only [neg_div, Finset.sum_neg_distrib, Finset.sum_div]

/-- The inverse of `toMatL2`. -/
def ofMatL2 (x : MatL2 m n) : Matrix m n ℝ := fun i j => x i j

@[simp] lemma ofMatL2_toMatL2 (M : Matrix m n ℝ) : ofMatL2 (toMatL2 M) = M := rfl
@[simp] lemma toMatL2_ofMatL2 (x : MatL2 m n) : toMatL2 (ofMatL2 x) = x := rfl

lemma measurable_ofMatL2 : Measurable (ofMatL2 (m := m) (n := n)) := by
  unfold ofMatL2
  fun_prop

/-- `⟪toMatL2 A, toMatL2 B⟫ = ⟨B, A⟩_F`. -/
lemma inner_toMatL2 (A B : Matrix m n ℝ) : ⟪toMatL2 A, toMatL2 B⟫ = frobInner B A := by
  simp [toMatL2, PiLp.inner_apply, frobInner]

lemma norm_sq_toMatL2 (A : Matrix m n ℝ) : ‖toMatL2 A‖ ^ 2 = frobSq A := by
  rw [← real_inner_self_eq_norm_sq, inner_toMatL2, frobSq, frobInner]
  simp [sq]

/-- **Rotation invariance.** If `QᵀQ = I`, the map `X ↦ QᵀX` sends the iid-`N(0,1)` law on
`m × n` matrices to the iid-`N(0,1)` law on `k × n` matrices. -/
theorem map_transpose_mul_stdGaussMatrix [DecidableEq m] [DecidableEq n] {k : Type} [Fintype k] [DecidableEq k]
    (Q : Matrix m k ℝ) (hQ : Qᵀ * Q = 1) :
    (Hyp.stdGaussMatrix m n).map (fun M => Qᵀ * M) = Hyp.stdGaussMatrix k n := by
  have hmeas : Measurable (fun M : Matrix m n ℝ => Qᵀ * M) := by
    have : Continuous (fun M : Matrix m n ℝ => Qᵀ * M) := by fun_prop
    exact this.measurable
  -- the corresponding map on `MatL2`
  let Lf : MatL2 m n → MatL2 k n := fun x => toMatL2 (Qᵀ * ofMatL2 x)
  have hLf : Measurable Lf := measurable_toMatL2.comp (hmeas.comp measurable_ofMatL2)
  have key : (stdGaussian (MatL2 m n)).map Lf = stdGaussian (MatL2 k n) := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_stdGaussian, charFun_apply, integral_map hLf.aemeasurable
      (by fun_prop)]
    have hin : ∀ x : MatL2 m n, ⟪Lf x, t⟫ = ⟪x, toMatL2 (Q * ofMatL2 t)⟫ := fun x => by
      rw [show t = toMatL2 (ofMatL2 t) from rfl, show x = toMatL2 (ofMatL2 x) from rfl]
      simp only [Lf, ofMatL2_toMatL2, inner_toMatL2]
      rw [frobInner_comm, frobInner_transpose_mul, frobInner_comm]
    simp_rw [hin]
    have hn : ‖toMatL2 (Q * ofMatL2 t)‖ = ‖t‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toMatL2,
        frobSq_mul_left_of_orthonormal hQ, ← norm_sq_toMatL2]
      rfl
    rw [← charFun_apply, charFun_stdGaussian, hn]
  have hinj : ∀ ν₁ ν₂ : Measure (Matrix k n ℝ), ν₁.map toMatL2 = ν₂.map toMatL2 → ν₁ = ν₂ := by
    intro ν₁ ν₂ h
    have h' := congrArg (fun ν => ν.map ofMatL2) h
    simp only [Measure.map_map measurable_ofMatL2 measurable_toMatL2] at h'
    have hid : (ofMatL2 ∘ toMatL2 : Matrix k n ℝ → Matrix k n ℝ) = id := rfl
    simpa [hid] using h'
  apply hinj
  rw [map_toMatL2_stdGaussMatrix, Measure.map_map measurable_toMatL2 hmeas,
    show toMatL2 ∘ (fun M : Matrix m n ℝ => Qᵀ * M) = Lf ∘ toMatL2 from rfl,
    ← Measure.map_map hLf measurable_toMatL2, map_toMatL2_stdGaussMatrix, key]

/-- **Rotation invariance for random matrices.** -/
theorem hasLaw_transpose_mul [DecidableEq m] [DecidableEq n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Type} [Fintype k] [DecidableEq k] {E : Ω → Matrix m n ℝ}
    (hE : HasLaw E (Hyp.stdGaussMatrix m n) μ) (Q : Matrix m k ℝ) (hQ : Qᵀ * Q = 1) :
    HasLaw (fun ω => Qᵀ * E ω) (Hyp.stdGaussMatrix k n) μ := by
  have hmeas : Measurable (fun M : Matrix m n ℝ => Qᵀ * M) := by
    have : Continuous (fun M : Matrix m n ℝ => Qᵀ * M) := by fun_prop
    exact this.measurable
  have hY : HasLaw (fun M : Matrix m n ℝ => Qᵀ * M) (Hyp.stdGaussMatrix k n)
      (Hyp.stdGaussMatrix m n) := ⟨hmeas.aemeasurable, map_transpose_mul_stdGaussMatrix Q hQ⟩
  exact hY.comp hE

/-- The law of a Frobenius linear functional of the iid-`N(0,1)` matrix: `N(0, ‖B‖_F²)`. -/
theorem map_frobInner_stdGaussMatrix [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) :
    (Hyp.stdGaussMatrix m n).map (fun M => frobInner M B) =
      gaussianReal 0 (frobSq B).toNNReal := by
  have hg : Measurable (fun x : MatL2 m n => ⟪toMatL2 B, x⟫) := by fun_prop
  have hfac : (fun M : Matrix m n ℝ => frobInner M B) =
      (fun x : MatL2 m n => ⟪toMatL2 B, x⟫) ∘ toMatL2 := by
    funext M; simp [inner_toMatL2]
  rw [hfac, ← Measure.map_map hg measurable_toMatL2, map_toMatL2_stdGaussMatrix]
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map hg.aemeasurable (by fun_prop), charFun_gaussianReal]
  have hin : ∀ x : MatL2 m n, (t : ℂ) * (⟪toMatL2 B, x⟫ : ℝ) = ((⟪x, t • toMatL2 B⟫ : ℝ) : ℂ) :=
    fun x => by rw [real_inner_smul_right, real_inner_comm]; push_cast; ring
  simp_rw [hin]
  rw [← charFun_apply, charFun_stdGaussian, norm_smul]
  have h2 : ((‖t‖ * ‖toMatL2 B‖ : ℝ) : ℂ) ^ 2 = ((t ^ 2 * frobSq B : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, mul_pow, norm_sq_toMatL2, Real.norm_eq_abs, sq_abs]
  rw [h2, Real.coe_toNNReal _ (frobSq_nonneg B)]
  congr 1
  push_cast
  ring

/-- `⟨E, B⟩_F ~ N(0, ‖B‖_F²)` for a random matrix `E` with independent `N(0,1)` entries. -/
theorem hasLaw_frobInner [DecidableEq m] [DecidableEq n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → Matrix m n ℝ}
    (hE : HasLaw E (Hyp.stdGaussMatrix m n) μ) (B : Matrix m n ℝ) :
    HasLaw (fun ω => frobInner (E ω) B) (gaussianReal 0 (frobSq B).toNNReal) μ := by
  have hmeas : Measurable (fun M : Matrix m n ℝ => frobInner M B) := by
    unfold frobInner; fun_prop
  have hY : HasLaw (fun M : Matrix m n ℝ => frobInner M B)
      (gaussianReal 0 (frobSq B).toNNReal) (Hyp.stdGaussMatrix m n) :=
    ⟨hmeas.aemeasurable, map_frobInner_stdGaussMatrix B⟩
  exact hY.comp hE

end LoraRank
