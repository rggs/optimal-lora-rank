import LoraRank.PartB.PilotRule
import LoraRank.PartB.LemmaB1
import LoraRank.PartA.Lemma2Det
import LoraRank.LinAlg.Sqrt
import LoraRank.LinAlg.MinMax
import LoraRank.LinAlg.PrincipalSubmatrix

/-!
# Proposition B4: the pilot's algebra (deterministic)

Design `X ∈ ℝ^{n×D}`, `D = ∑_ℓ d_ℓ`, on `ℰ₀`: `½Σ ≼ Σ̂ ≼ (3/2)Σ` with `Σ = diag(Σ_ℓ)`,
`Σ_ℓ = R_ℓR_ℓᵀ`, `R_ℓ` invertible. Response `Z = XΔ*ᵀ + E`.

* `hatS X ℓ` is `Σ̂_ℓ`, the `ℓ`-th diagonal block of `Σ̂`; `ols X Z = ZᵀX(XᵀX)⁻¹`;
  `pilotM X Z ℓ = Δ̂^OLS_ℓ Σ̂_ℓ^{1/2}`, the pilot's weighted matrix `M̂_ℓ`.
* `ols_sub`: `Δ̂^OLS − Δ* = EᵀX(XᵀX)⁻¹`.
* `pilotY X ℓ = [X(XᵀX)⁻¹]_ℓ Σ̂_ℓ^{1/2}`, so the per-block pilot error is
  `N_ℓ = (Δ̂^OLS_ℓ − Δ*_ℓ)Σ̂_ℓ^{1/2} = Eᵀ Y_ℓ` (`pilotN_eq`).
* `pilotY_quad_le`: `‖Y_ℓ v‖² ≤ (3/n)‖v‖²`, the paper's `‖B_ℓ‖_op² ≤ 3` (scaled by `1/n`), by a
  variational argument (no inverse monotonicity needed); `msv_pilotY_le`.
* `pilotY_posDef`: `Y_ℓᵀY_ℓ ≻ 0`, so `Y_ℓ = Q_ℓQ_ℓᵀY_ℓ` for some `Q_ℓ` with orthonormal columns.
* `pilotG_quad`: `G_ℓ = R_ℓ⁻¹Σ̂_ℓ^{1/2}` has `½‖x‖² ≤ xᵀG_ℓG_ℓᵀx ≤ (3/2)‖x‖²`, and
  `pilotM_eq`: `M̂_ℓ = (Δ*_ℓR_ℓ)G_ℓ + N_ℓ` (Step 2's decomposition).
-/

open Finset Matrix
open scoped Matrix MatrixOrder

namespace LoraRank

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
  {d : ι → Type} [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)]
  {s : Type} [Fintype s] [DecidableEq s]

/-- `xᵀ(MᵀM)x = (Mx)·(Mx)`. -/
lemma dot_transpose_mul_mulVec {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (x : n → ℝ) : x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-! ### Blocks and zero-extension -/

/-- Zero-extension of a block-`ℓ` vector to `ℝ^D`. -/
noncomputable def extB (ℓ : ι) (u : d ℓ → ℝ) : (Σ ℓ, d ℓ) → ℝ :=
  Function.extend (Sigma.mk ℓ) u 0

lemma extB_dot (ℓ : ι) (u : d ℓ → ℝ) (h : (Σ ℓ, d ℓ) → ℝ) :
    extB ℓ u ⬝ᵥ h = ∑ k, u k * h ⟨ℓ, k⟩ :=
  dotProduct_extend sigma_mk_injective u h

lemma blk_mulVec {m : Type} (B : Matrix m (Σ ℓ, d ℓ) ℝ) (ℓ : ι) (u : d ℓ → ℝ) :
    blk B ℓ *ᵥ u = B *ᵥ extB ℓ u := by
  funext i
  rw [mulVec, mulVec, dotProduct_comm (B i), extB_dot]
  simp [dotProduct, blk, mul_comm]

lemma extB_eq_zero {ℓ : ι} {u : d ℓ → ℝ} (h : extB ℓ u = 0) : u = 0 := by
  funext k
  have := congr_fun h ⟨ℓ, k⟩
  rwa [extB, sigma_mk_injective.extend_apply] at this

/-- `uᵀ S_{ℓℓ} u = (ext u)ᵀ S (ext u)`. -/
lemma quad_submatrix (S : Matrix (Σ ℓ, d ℓ) (Σ ℓ, d ℓ) ℝ) (ℓ : ι) (u : d ℓ → ℝ) :
    u ⬝ᵥ (S.submatrix (Sigma.mk ℓ) (Sigma.mk ℓ) *ᵥ u) = extB ℓ u ⬝ᵥ (S *ᵥ extB ℓ u) := by
  rw [extB_dot]
  simp only [dotProduct, mulVec, submatrix_apply]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  rw [show (∑ j, S ⟨ℓ, k⟩ j * extB ℓ u j) = extB ℓ u ⬝ᵥ (fun j => S ⟨ℓ, k⟩ j) by
    simp [dotProduct, mul_comm], extB_dot]
  simp [mul_comm]

lemma blockDiagonal'_submatrix_mk (S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ) (ℓ : ι) :
    (blockDiagonal' S).submatrix (Sigma.mk ℓ) (Sigma.mk ℓ) = S ℓ := by
  ext i j; simp

lemma blockDiagonal'_mulVec_mk (S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ) (y : (Σ ℓ, d ℓ) → ℝ)
    (m : ι) (i : d m) :
    (blockDiagonal' S *ᵥ y) ⟨m, i⟩ = (S m *ᵥ fun j => y ⟨m, j⟩) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, blockDiagonal'_apply]
  rw [sum_eq_single m]
  · simp
  · intro b _ hb
    exact sum_eq_zero fun j _ => by simp [Ne.symm hb]
  · intro h; exact absurd (mem_univ m) h

/-- The quadratic form of `diag(S_m)` dominates its block-`ℓ` term when every `S_m ⪰ 0`. -/
lemma quad_blk_le_blockDiagonal' (S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ)
    (hS : ∀ m (x : d m → ℝ), 0 ≤ x ⬝ᵥ (S m *ᵥ x)) (y : (Σ ℓ, d ℓ) → ℝ) (ℓ : ι) :
    (fun j => y ⟨ℓ, j⟩) ⬝ᵥ (S ℓ *ᵥ fun j => y ⟨ℓ, j⟩) ≤ y ⬝ᵥ (blockDiagonal' S *ᵥ y) := by
  have : y ⬝ᵥ (blockDiagonal' S *ᵥ y) =
      ∑ m, (fun j => y ⟨m, j⟩) ⬝ᵥ (S m *ᵥ fun j => y ⟨m, j⟩) := by
    simp only [dotProduct, Fintype.sum_sigma, blockDiagonal'_mulVec_mk]
  rw [this]
  exact single_le_sum (f := fun m => (fun j => y ⟨m, j⟩) ⬝ᵥ (S m *ᵥ fun j => y ⟨m, j⟩))
    (fun m _ => hS m _) (mem_univ ℓ)

/-! ### Definitions -/

/-- `Σ̂_ℓ`, the `ℓ`-th diagonal block of `Σ̂`. -/
noncomputable def hatS (X : Matrix s (Σ ℓ, d ℓ) ℝ) (ℓ : ι) : Matrix (d ℓ) (d ℓ) ℝ :=
  (empCov X).submatrix (Sigma.mk ℓ) (Sigma.mk ℓ)

/-- The OLS fit `Δ̂^OLS = Zᵀ X (XᵀX)⁻¹`. -/
noncomputable def ols (X : Matrix s (Σ ℓ, d ℓ) ℝ) (Z : Matrix s κ ℝ) : Matrix κ (Σ ℓ, d ℓ) ℝ :=
  Zᵀ * X * (Xᵀ * X)⁻¹

/-- The pilot's weighted matrix `M̂_ℓ = Δ̂^OLS_ℓ Σ̂_ℓ^{1/2}`. -/
noncomputable def pilotM (X : Matrix s (Σ ℓ, d ℓ) ℝ) (Z : Matrix s κ ℝ) (ℓ : ι) :
    Matrix κ (d ℓ) ℝ :=
  blk (ols X Z) ℓ * CFC.sqrt (hatS X ℓ)

/-- `Y_ℓ = [X(XᵀX)⁻¹]_ℓ Σ̂_ℓ^{1/2}`: the per-block pilot error is `Eᵀ Y_ℓ`. -/
noncomputable def pilotY (X : Matrix s (Σ ℓ, d ℓ) ℝ) (ℓ : ι) : Matrix s (d ℓ) ℝ :=
  blk (X * (Xᵀ * X)⁻¹) ℓ * CFC.sqrt (hatS X ℓ)

/-! ### The design event, block by block -/

section design

variable {X : Matrix s (Σ ℓ, d ℓ) ℝ} {S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}

lemma quad_hatS (ℓ : ι) (u : d ℓ → ℝ) :
    u ⬝ᵥ (hatS X ℓ *ᵥ u) = extB ℓ u ⬝ᵥ (empCov X *ᵥ extB ℓ u) := quad_submatrix _ ℓ u

lemma quad_S_blk (ℓ : ι) (u : d ℓ → ℝ) :
    u ⬝ᵥ (S ℓ *ᵥ u) = extB ℓ u ⬝ᵥ (blockDiagonal' S *ᵥ extB ℓ u) := by
  rw [← quad_submatrix, blockDiagonal'_submatrix_mk]

/-- On `ℰ₀`, block by block: `½ uᵀΣ_ℓu ≤ uᵀΣ̂_ℓu ≤ (3/2) uᵀΣ_ℓu`. -/
lemma hatS_bounds (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef) (ℓ : ι) (u : d ℓ → ℝ) :
    1 / 2 * (u ⬝ᵥ (S ℓ *ᵥ u)) ≤ u ⬝ᵥ (hatS X ℓ *ᵥ u) ∧
      u ⬝ᵥ (hatS X ℓ *ᵥ u) ≤ 3 / 2 * (u ⬝ᵥ (S ℓ *ᵥ u)) := by
  have h1 := (posSemidef_iff_dotProduct_mulVec.1 hS₁).2 (extB ℓ u)
  have h2 := (posSemidef_iff_dotProduct_mulVec.1 hS₂).2 (extB ℓ u)
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h1 h2
  rw [quad_hatS, quad_S_blk]
  exact ⟨h1, h2⟩

lemma quad_RRt {n : Type} [Fintype n] (R : Matrix n n ℝ) (u : n → ℝ) :
    u ⬝ᵥ ((R * Rᵀ) *ᵥ u) = (Rᵀ *ᵥ u) ⬝ᵥ (Rᵀ *ᵥ u) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

lemma dotProduct_self_nonneg' {n : Type} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg _

/-- On `ℰ₀`, `Σ̂_ℓ ⪰ 0`. -/
lemma hatS_posSemidef {R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ} (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef) (ℓ : ι) :
    (hatS X ℓ).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun u => ?_⟩
  · have : (empCov X).IsHermitian := by
      simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, empCov, transpose_mul]
    exact this.submatrix _
  · have h := (hatS_bounds hS₁ hS₂ ℓ u).1
    have h0 : 0 ≤ u ⬝ᵥ (S ℓ *ᵥ u) := by rw [← hR, quad_RRt]; exact dotProduct_self_nonneg' _
    simp only [star_trivial]
    linarith

lemma hatS_isHermitian (ℓ : ι) : (hatS X ℓ).IsHermitian := by
  have : (empCov X).IsHermitian := by
    simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, empCov, transpose_mul]
  exact this.submatrix _

/-- On `ℰ₀`, `Σ̂_ℓ ≻ 0`. -/
lemma hatS_posDef {R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ} (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ)
    (hdet : ∀ ℓ, IsUnit (R ℓ).det)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef) (ℓ : ι) :
    (hatS X ℓ).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨hatS_isHermitian ℓ, fun u hu => ?_⟩
  have hpd := posDef_iff_dotProduct_mulVec.1 (posDef_mul_transpose_self (hdet ℓ))
  have h := hpd.2 hu
  rw [hR] at h
  have := (hatS_bounds hS₁ hS₂ ℓ u).1
  simp only [star_trivial] at h ⊢
  linarith

end design

/-! ### OLS error -/

/-- `Δ̂^OLS − Δ* = EᵀX(XᵀX)⁻¹` when `XᵀX` is invertible. -/
lemma ols_sub (X : Matrix s (Σ ℓ, d ℓ) ℝ) (hX : IsUnit (Xᵀ * X).det)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) (E : Matrix s κ ℝ) :
    ols X (X * Δsᵀ + E) - Δs = Eᵀ * X * (Xᵀ * X)⁻¹ := by
  rw [ols, transpose_add, transpose_mul, transpose_transpose, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_assoc Δs, Matrix.mul_assoc Δs, mul_nonsing_inv _ hX, Matrix.mul_one]
  abel

lemma blk_mul {m p : Type} [Fintype p] (A : Matrix m p ℝ) (B : Matrix p (Σ ℓ, d ℓ) ℝ)
    (ℓ : ι) : blk (A * B) ℓ = A * blk B ℓ := by
  ext i j; rfl

/-- The per-block pilot error is `N_ℓ = Eᵀ Y_ℓ`. -/
lemma pilotN_eq (X : Matrix s (Σ ℓ, d ℓ) ℝ) (hX : IsUnit (Xᵀ * X).det)
    (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ) (E : Matrix s κ ℝ) (ℓ : ι) :
    blk (ols X (X * Δsᵀ + E) - Δs) ℓ * CFC.sqrt (hatS X ℓ) = Eᵀ * pilotY X ℓ := by
  rw [ols_sub X hX, Matrix.mul_assoc Eᵀ, blk_mul, pilotY, Matrix.mul_assoc]

/-! ### `‖Y_ℓ‖² ≤ 3/n` -/

/-- `2 a·v ≤ c a·a + c⁻¹ v·v`. -/
lemma two_dot_le {n : Type} [Fintype n] (a v : n → ℝ) {c : ℝ} (hc : 0 < c) :
    2 * (a ⬝ᵥ v) ≤ c * (a ⬝ᵥ a) + c⁻¹ * (v ⬝ᵥ v) := by
  simp only [dotProduct, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have h := sq_nonneg (c * a k - v k)
  have hc' : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have : 0 ≤ c⁻¹ * (c * a k - v k) ^ 2 := mul_nonneg (inv_nonneg.2 hc.le) h
  nlinarith

/-- **`‖Y_ℓ v‖² ≤ (3/n)‖v‖²` on `ℰ₀`.** -/
theorem pilotY_quad_le {X : Matrix s (Σ ℓ, d ℓ) ℝ} {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hn : 0 < Fintype.card s)
    (hX : IsUnit (Xᵀ * X).det)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef) (ℓ : ι) (v : d ℓ → ℝ) :
    (pilotY X ℓ *ᵥ v) ⬝ᵥ (pilotY X ℓ *ᵥ v) ≤ 3 / Fintype.card s * (v ⬝ᵥ v) := by
  set n : ℝ := (Fintype.card s : ℝ)
  have hn' : 0 < n := by simp only [n]; exact_mod_cast hn
  set H := (Xᵀ * X)⁻¹
  set Q := CFC.sqrt (hatS X ℓ)
  have hQt : Qᵀ = Q := transpose_sqrt _
  have hQQ : Qᵀ * Q = hatS X ℓ := by
    rw [hQt]; exact CFC.sqrt_mul_sqrt_self _ (hatS_posSemidef hR hS₁ hS₂ ℓ).nonneg
  set u := Q *ᵥ v
  set z := extB ℓ u
  set y := H *ᵥ z
  have hXH : Xᵀ * X * H = 1 := mul_nonsing_inv _ hX
  have hHt : Hᵀ = H := by
    rw [show H = (Xᵀ * X)⁻¹ from rfl, transpose_nonsing_inv, transpose_mul, transpose_transpose]
  have hz : (Xᵀ * X) *ᵥ y = z := by rw [mulVec_mulVec, hXH, one_mulVec]
  -- `‖Y v‖² = zᵀ H z = z·y`, and `y·z = yᵀXᵀXy = n yᵀΣ̂y`
  have hHH : (X * H)ᵀ * (X * H) = H := by
    rw [transpose_mul, hHt, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hXH, Matrix.mul_one]
  have h2 : (pilotY X ℓ *ᵥ v) ⬝ᵥ (pilotY X ℓ *ᵥ v) = y ⬝ᵥ z := by
    rw [pilotY, ← mulVec_mulVec, blk_mulVec, ← dot_transpose_mul_mulVec, hHH, dotProduct_comm]
  have h3 : y ⬝ᵥ z = Fintype.card s * (y ⬝ᵥ (empCov X *ᵥ y)) := by
    rw [← hz, empCov, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hn'.ne', one_mul]
  set yl : d ℓ → ℝ := fun j => y ⟨ℓ, j⟩
  have hS1y : 1 / 2 * (y ⬝ᵥ (blockDiagonal' S *ᵥ y)) ≤ y ⬝ᵥ (empCov X *ᵥ y) := by
    have := (posSemidef_iff_dotProduct_mulVec.1 hS₁).2 y
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at this
    exact this
  have hSpsd : ∀ m (x : d m → ℝ), 0 ≤ x ⬝ᵥ (S m *ᵥ x) := fun m x => by
    rw [← hR, quad_RRt]; exact dotProduct_self_nonneg' _
  have hblk := quad_blk_le_blockDiagonal' S hSpsd y ℓ
  have hS2l := (hatS_bounds hS₁ hS₂ ℓ yl).2
  -- `y·z = a·v` and `y_ℓᵀΣ̂_ℓy_ℓ = a·a`, with `a = Q y_ℓ`
  set a := Q *ᵥ yl
  have hQs : ∀ j k, Q k j = Q j k := fun j k => by
    have := congr_fun (congr_fun hQt j) k; simpa using this
  have hyz : y ⬝ᵥ z = a ⬝ᵥ v := by
    rw [dotProduct_comm, extB_dot]
    simp only [u, a, yl, dotProduct, mulVec, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [hQs]; ring
  have haa : yl ⬝ᵥ (hatS X ℓ *ᵥ yl) = a ⬝ᵥ a := by
    rw [← hQQ, dot_transpose_mul_mulVec]
  have key := two_dot_le a v (c := n / 3) (by positivity)
  rw [inv_div] at key
  rw [h2]
  have e1 := mul_le_mul_of_nonneg_left hS1y hn'.le
  have e2 := mul_le_mul_of_nonneg_left hblk hn'.le
  have e3 := mul_le_mul_of_nonneg_left hS2l hn'.le
  rw [haa] at e3
  have : y ⬝ᵥ z = 2 * (a ⬝ᵥ v) - n * (y ⬝ᵥ (empCov X *ᵥ y)) := by
    rw [← h3, ← hyz]; ring
  rw [this]
  nlinarith

/-- `σ₀(A) ≤ c` when `‖Ax‖² ≤ c² ‖x‖²` for all `x`. -/
lemma msv_zero_le_of_quad {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) :
    msv A 0 ≤ c := by
  refine sv_le_of_forall _ ⊤ (by simp) hc fun x _ => ?_
  have h1 := h x.ofLp
  have e1 : (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) = ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, Matrix.toLpLin_apply]
  have e2 : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [e1, e2, ← mul_pow] at h1
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1

/-- **`‖Y_ℓ‖_op ≤ √(3/n)` on `ℰ₀`.** -/
theorem msv_pilotY_le {X : Matrix s (Σ ℓ, d ℓ) ℝ} {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hn : 0 < Fintype.card s)
    (hX : IsUnit (Xᵀ * X).det)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef) (ℓ : ι) :
    msv (pilotY X ℓ) 0 ≤ √(3 / Fintype.card s) := by
  refine msv_zero_le_of_quad _ (Real.sqrt_nonneg _) fun v => ?_
  rw [Real.sq_sqrt (by positivity)]
  exact pilotY_quad_le hR hn hX hS₁ hS₂ ℓ v

/-- On `ℰ₀`, `Y_ℓ` is injective, so `Y_ℓᵀY_ℓ ≻ 0`. -/
theorem pilotY_posDef {X : Matrix s (Σ ℓ, d ℓ) ℝ} {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det)
    (hX : IsUnit (Xᵀ * X).det)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef) (ℓ : ι) :
    ((pilotY X ℓ)ᵀ * pilotY X ℓ).PosDef := by
  have h := PosDef.conjTranspose_mul_self (pilotY X ℓ) ?_
  · simpa [conjTranspose_eq_transpose_of_trivial] using h
  have hQ : IsUnit (CFC.sqrt (hatS X ℓ)).det := isUnit_det_sqrt (hatS_posDef hR hdet hS₁ hS₂ ℓ)
  have key : ∀ v, pilotY X ℓ *ᵥ v = 0 → v = 0 := fun v hv => by
    have hXH : Xᵀ * X * (Xᵀ * X)⁻¹ = 1 := mul_nonsing_inv _ hX
    rw [pilotY, ← mulVec_mulVec, blk_mulVec] at hv
    set z := extB ℓ (CFC.sqrt (hatS X ℓ) *ᵥ v)
    have hz : z = 0 := by
      calc z = (Xᵀ * X * (Xᵀ * X)⁻¹) *ᵥ z := by rw [hXH, one_mulVec]
        _ = Xᵀ *ᵥ ((X * (Xᵀ * X)⁻¹) *ᵥ z) := by
            rw [mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hv, mulVec_zero]
    have hu := extB_eq_zero hz
    exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hQ)) (by
      rw [hu, mulVec_zero])
  intro v w hvw
  exact sub_eq_zero.1 (key (v - w) (by rw [mulVec_sub, hvw, sub_self]))

/-- **The pilot's decomposition** (Step 2): with `G_ℓ = R_ℓ⁻¹Σ̂_ℓ^{1/2}` and the pilot error
`N_ℓ = (Δ̂^OLS_ℓ − Δ*_ℓ)Σ̂_ℓ^{1/2}`, `M̂_ℓ = (Δ*_ℓR_ℓ)G_ℓ + N_ℓ`. -/
lemma pilotM_eq (X : Matrix s (Σ ℓ, d ℓ) ℝ) (Z : Matrix s κ ℝ) (Δs : Matrix κ (Σ ℓ, d ℓ) ℝ)
    {R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ} (hdet : ∀ ℓ, IsUnit (R ℓ).det) (ℓ : ι) :
    pilotM X Z ℓ = blk Δs ℓ * R ℓ * ((R ℓ)⁻¹ * CFC.sqrt (hatS X ℓ)) +
      blk (ols X Z - Δs) ℓ * CFC.sqrt (hatS X ℓ) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R ℓ), mul_nonsing_inv _ (hdet ℓ), Matrix.one_mul,
    blk_sub, Matrix.sub_mul, add_sub_cancel, pilotM]

/-- **`G_ℓ G_ℓᵀ` has eigenvalues in `[1/2, 3/2]`** (quadratic-form form), on `ℰ₀`. -/
theorem pilotG_quad {X : Matrix s (Σ ℓ, d ℓ) ℝ} {S R : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ}
    (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) (hdet : ∀ ℓ, IsUnit (R ℓ).det)
    (hS₁ : (empCov X - (1 / 2 : ℝ) • blockDiagonal' S).PosSemidef)
    (hS₂ : ((3 / 2 : ℝ) • blockDiagonal' S - empCov X).PosSemidef) (ℓ : ι) (x : d ℓ → ℝ) :
    1 / 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((((R ℓ)⁻¹ * CFC.sqrt (hatS X ℓ)) *
        ((R ℓ)⁻¹ * CFC.sqrt (hatS X ℓ))ᵀ) *ᵥ x) ∧
      x ⬝ᵥ ((((R ℓ)⁻¹ * CFC.sqrt (hatS X ℓ)) * ((R ℓ)⁻¹ * CFC.sqrt (hatS X ℓ))ᵀ) *ᵥ x) ≤
        3 / 2 * (x ⬝ᵥ x) := by
  set Q := CFC.sqrt (hatS X ℓ)
  have hQQ : Q * Qᵀ = hatS X ℓ := sqrt_mul_transpose_sqrt (hatS_posSemidef hR hS₁ hS₂ ℓ)
  set y := ((R ℓ)⁻¹)ᵀ *ᵥ x
  have hGG : x ⬝ᵥ ((((R ℓ)⁻¹ * Q) * ((R ℓ)⁻¹ * Q)ᵀ) *ᵥ x) = y ⬝ᵥ (hatS X ℓ *ᵥ y) := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec]
  have hSy : y ⬝ᵥ (S ℓ *ᵥ y) = x ⬝ᵥ x := by
    rw [← hR, quad_RRt, mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ (hdet ℓ),
      transpose_one, one_mulVec]
  rw [hGG, ← hSy]
  exact hatS_bounds hS₁ hS₂ ℓ y

end LoraRank
