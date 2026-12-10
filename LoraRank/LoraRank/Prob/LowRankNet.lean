import LoraRank.Prob.BallNet
import LoraRank.Prob.GaussianMatrix
import LoraRank.LinAlg.EckartYoung

/-!
# Discharging `LowRankNet` (Candès–Plan, Lemma 3.1)

For `ε ∈ (0, 1]` the set `S_r = {X ∈ ℝ^{m×n} : rank X ≤ r, ‖X‖_F = 1}` has an `ε`-net **inside
`S_r`** with at most `(9/ε)^{(m+n+1)r}` points.

The proof factors `X = W Vᵀ` with two factors instead of Candès–Plan's three (`UΣVᵀ`):
* `V ∈ ℝ^{n×r'}` (`r' ≤ r`) has orthonormal columns spanning the row space of `X`: the top `r`
  right singular vectors (`exists_stiefel_factor`, from the truncated SVD `trunc`, which equals
  `X` when `rank X ≤ r`);
* `W = XV` has `‖W‖_F = ‖X‖_F = 1`.

Take an `ε/2`-net of the Frobenius unit sphere of `ℝ^{m×r'}` and an `ε/2`-net, in operator norm,
of the matrices with orthonormal columns (`VᵀV = I`, all in the operator-norm unit ball), both
inside their sets (`exists_net_of_subset_ball`). Then `W̄V̄ᵀ ∈ S_r`, and

  `‖WVᵀ − W̄V̄ᵀ‖_F ≤ ‖(W − W̄)Vᵀ‖_F + ‖W̄(V − V̄)ᵀ‖_F ≤ ‖W − W̄‖_F + ‖W̄‖_F ‖V − V̄‖_op ≤ ε`.

The count is `(1 + 4/ε)^{(m+n)r'} ≤ (9/ε)^{(m+n+1)r}`.

* `norm_toEuclideanLin_of_orthonormal`, `frobSq_mul_transpose_le_opNorm`: the two norm facts.
* `exists_stiefel_factor`: `X = X V Vᵀ` with `VᵀV = I`.
* `lowRankNet_holds : Hyp.LowRankNet`.
-/

open Module Matrix Metric
open scoped Matrix RealInnerProductSpace

namespace LoraRank

section NormFacts

variable {m n ι : Type} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq ι]

/-- `‖M x‖² = ∑_b (∑_k M_{bk} x_k)²`. -/
lemma norm_sq_toEuclideanLin (M : Matrix n ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanLin M x‖ ^ 2 = ∑ b, (∑ k, M b k * x k) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]

lemma norm_sq_euclidean (x : EuclideanSpace ℝ ι) : ‖x‖ ^ 2 = ∑ k, x k ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- A matrix with orthonormal columns is an isometry: `VᵀV = I ⇒ ‖Vx‖ = ‖x‖`. -/
lemma norm_toEuclideanLin_of_orthonormal [DecidableEq n] {V : Matrix n ι ℝ} (hV : Vᵀ * V = 1)
    (x : EuclideanSpace ℝ ι) : ‖Matrix.toEuclideanLin V x‖ = ‖x‖ := by
  have h := frobSq_mul_left_of_orthonormal (k := Unit) hV (fun k _ => x k)
  have h1 : ‖Matrix.toEuclideanLin V x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_toEuclideanLin, norm_sq_euclidean]
    convert h using 1
    · unfold frobSq
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rfl
    · simp [frobSq]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- `‖W Mᵀ‖_F² ≤ ‖M‖_op² ‖W‖_F²`. -/
lemma frobSq_mul_transpose_le_opNorm (W : Matrix m ι ℝ) (M : Matrix n ι ℝ) :
    frobSq (W * Mᵀ) ≤
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ ^ 2 * frobSq W := by
  set c := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖
  have hrow : ∀ a, ∑ b, (W * Mᵀ) a b ^ 2 ≤ c ^ 2 * ∑ k, W a k ^ 2 := fun a => by
    set x : EuclideanSpace ℝ ι := WithLp.toLp 2 (W a)
    have h1 : ‖Matrix.toEuclideanLin M x‖ ≤ c * ‖x‖ :=
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)).le_opNorm x
    have h2 : ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_sq_toEuclideanLin, norm_sq_euclidean] at h2
    convert h2 using 3 with b
    simp [Matrix.mul_apply, x, mul_comm]
  unfold frobSq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hrow a

end NormFacts

section Stiefel

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

variable (n) in
/-- Column index set of the Stiefel factor: the first `r` right singular directions
(at most `r` of them). -/
abbrev topIdx (r : ℕ) : Type := {k : Fin (finrank ℝ (EuclideanSpace ℝ n)) // k.val < r}

lemma card_topIdx_le (r : ℕ) : Fintype.card (topIdx n r) ≤ r := by
  have := Fintype.card_le_of_injective (fun k : topIdx n r => (⟨k.1.val, k.2⟩ : Fin r))
    (fun a b h => by apply Subtype.ext; apply Fin.ext; simpa using congrArg Fin.val h)
  simpa using this

lemma eq_zero_of_hsSq_eq_zero' {A : Matrix m n ℝ} (h : frobSq A = 0) : A = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    fun j _ => sq_nonneg (A i j))).1 h i (Finset.mem_univ _)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j))).1 h1 j
    (Finset.mem_univ _)
  simpa using this

/-- **Stiefel factor.** If `rank X ≤ r`, there is `V` with at most `r` orthonormal columns and
`X V Vᵀ = X` (the columns are the top right singular vectors of `X`). -/
theorem exists_stiefel_factor (X : Matrix m n ℝ) {r : ℕ} (hX : X.rank ≤ r) :
    ∃ V : Matrix n (topIdx n r) ℝ, Vᵀ * V = 1 ∧ X * V * Vᵀ = X := by
  classical
  set T := Matrix.toEuclideanLin X
  set e := rsv T
  set V : Matrix n (topIdx n r) ℝ := fun i k => e k.1 i
  have hinner : ∀ k k', ∑ i, e k i * e k' i = if k = k' then 1 else 0 := fun k k' => by
    have := orthonormal_iff_ite.1 e.orthonormal k k'
    rw [← this]
    simp [PiLp.inner_apply, mul_comm]
  refine ⟨V, ?_, ?_⟩
  · ext k k'
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simp only [Matrix.one_apply, V]
    rw [hinner]
    simp [Subtype.ext_iff]
  · -- `toEuclideanLin (V Vᵀ)` is the projection onto the top-`r` right singular vectors
    have hP : Matrix.toEuclideanLin (V * Vᵀ) = topProj T r := by
      ext x b
      rw [topProj_apply]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, PiLp.toLp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp only [V]
      rw [Finset.sum_subtype (p := fun k : Fin (finrank ℝ (EuclideanSpace ℝ n)) => k.val < r)
        (F := inferInstance) _ (fun k => by simp)]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring
    -- `T = trunc T r` since the tail vanishes
    have htail : tailSq T r = 0 := Finset.sum_eq_zero fun i hi => by
      have h0 : sv T i = 0 := le_antisymm
        ((sv_antitone T (Finset.mem_Ico.1 hi).1).trans
          (sv_eq_zero_of_rank_le T (by rw [← rank_eq_finrank_range]; exact hX)).le)
        (sv_nonneg T i)
      simp [h0]
    have hdiff : Matrix.toEuclideanLin (X - X * V * Vᵀ) = T - trunc T r := by
      rw [map_sub, Matrix.mul_assoc, Matrix.toLpLin_mul (q := 2), hP]
      rfl
    have h0 : frobSq (X - X * V * Vᵀ) = 0 := by
      rw [← hsSq_toEuclideanLin, hdiff, hsSq_sub_trunc, htail]
    exact (sub_eq_zero.1 (eq_zero_of_hsSq_eq_zero' h0)).symm

/-- `‖XV‖_F = ‖X‖_F` when `X V Vᵀ = X`. -/
lemma frobSq_mul_of_proj {k : Type} [Fintype k] {X : Matrix m n ℝ} {V : Matrix n k ℝ}
    (h : X * V * Vᵀ = X) : frobSq (X * V) = frobSq X := by
  classical
  rw [frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose, Matrix.transpose_mul,
    ← Matrix.mul_assoc, h]

end Stiefel

/-- **`LowRankNet` holds** (Candès–Plan 2011, Lemma 3.1, with the net inside `S_r`). -/
theorem lowRankNet_holds : Hyp.LowRankNet := by
  refine ⟨fun {m n} _ _ r ε hε hε1 => ?_⟩
  classical
  set ι := topIdx n r
  set G := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ n
  set φ : Matrix n ι ℝ ≃ₗ[ℝ] G := Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have hφ : ∀ V x, φ V x = Matrix.toEuclideanLin V x := fun _ _ => rfl
  -- the two nets
  set SW : Set (MatL2 m ι) := {w | ‖w‖ = 1}
  set SV : Set G := φ '' {V | Vᵀ * V = 1}
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨NW, hNWsub, hNWcov, hNWcard⟩ :=
    exists_net_of_subset_ball (A := SW) (fun x hx => le_of_eq hx) hε2
  have hSV : ∀ g ∈ SV, ‖g‖ ≤ 1 := by
    rintro _ ⟨V, hV, rfl⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [hφ, norm_toEuclideanLin_of_orthonormal hV, one_mul]
  obtain ⟨NV, hNVsub, hNVcov, hNVcard⟩ := exists_net_of_subset_ball (A := SV) hSV hε2
  let net : Finset (Matrix m n ℝ) := (NW ×ˢ NV).image fun p => ofMatL2 p.1 * (φ.symm p.2)ᵀ
  have hW1 : ∀ w ∈ SW, frobSq (ofMatL2 w) = 1 := fun w hw => by
    rw [← norm_sq_toMatL2, toMatL2_ofMatL2, show ‖w‖ = 1 from hw, one_pow]
  have hV1 : ∀ g ∈ SV, (φ.symm g)ᵀ * φ.symm g = 1 := by
    rintro _ ⟨V, hV, rfl⟩; simpa using hV
  have hfrob : ∀ A : Matrix m ι ℝ, frob A = ‖toMatL2 A‖ := fun A => by
    rw [frob, ← norm_sq_toMatL2, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨net, ?_, ?_, ?_⟩
  · -- the net lies in `S_r`
    intro Y hY
    obtain ⟨⟨w, g⟩, hp, rfl⟩ := Finset.mem_image.1 hY
    obtain ⟨hw, hg⟩ := Finset.mem_product.1 hp
    refine ⟨?_, ?_⟩
    · exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_le_card_width _).trans (card_topIdx_le r))
    · change frobSq _ = 1
      rw [frobSq_mul_transpose_of_orthonormal (hV1 g (hNVsub g hg)), hW1 w (hNWsub w hw)]
  · -- covering
    intro X hX hX1
    obtain ⟨V, hV, hXV⟩ := exists_stiefel_factor X hX
    set W := X * V
    have hW : ‖toMatL2 W‖ = 1 := by
      have : ‖toMatL2 W‖ ^ 2 = 1 := by rw [norm_sq_toMatL2, frobSq_mul_of_proj hXV]; exact hX1
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [this, one_pow])
    obtain ⟨w, hwN, hwd⟩ := hNWcov (toMatL2 W) hW
    obtain ⟨g, hgN, hgd⟩ := hNVcov (φ V) ⟨V, hV, rfl⟩
    refine ⟨ofMatL2 w * (φ.symm g)ᵀ, Finset.mem_image.2 ⟨(w, g),
      Finset.mem_product.2 ⟨hwN, hgN⟩, rfl⟩, ?_⟩
    set W' := ofMatL2 w
    set V' := φ.symm g
    have hdec : X - W' * V'ᵀ = (W - W') * Vᵀ + W' * (V - V')ᵀ := by
      rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, show W * Vᵀ = X from hXV]
      abel
    have h1 : frob ((W - W') * Vᵀ) ≤ ε / 2 := by
      rw [frob, frobSq_mul_transpose_of_orthonormal hV, ← frob, hfrob]
      convert hwd using 2
      ext i j
      simp [toMatL2, W']
      rfl
    have h2 : frob (W' * (V - V')ᵀ) ≤ ε / 2 := by
      have hW'1 : frobSq W' = 1 := hW1 w (hNWsub w hwN)
      have hop : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V - V'))‖ ≤ ε / 2 := by
        have : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V - V')) = φ V - g := by
          rw [show LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V - V')) = φ (V - V')
            from rfl, map_sub, LinearEquiv.apply_symm_apply]
        rw [this]; exact hgd
      have h := frobSq_mul_transpose_le_opNorm W' (V - V')
      rw [hW'1, mul_one] at h
      rw [frob]
      calc √(frobSq (W' * (V - V')ᵀ))
          ≤ √(‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V - V'))‖ ^ 2) :=
            Real.sqrt_le_sqrt h
        _ = _ := Real.sqrt_sq (norm_nonneg _)
        _ ≤ ε / 2 := hop
    have h3 : frob (X - W' * V'ᵀ) ≤ ε := by
      rw [hdec]; linarith [frob_add_le ((W - W') * Vᵀ) (W' * (V - V')ᵀ)]
    change frobSq _ ≤ ε ^ 2
    rw [← frob_sq]
    exact pow_le_pow_left₀ (frob_nonneg _) h3 2
  · -- cardinality
    have hdW : finrank ℝ (MatL2 m ι) = Fintype.card m * Fintype.card ι := by
      rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (m → EuclideanSpace ℝ ι)),
        Module.finrank_pi_fintype]
      simp
    have hdV : finrank ℝ G = Fintype.card n * Fintype.card ι := by
      rw [← φ.finrank_eq, Module.finrank_matrix]; simp
    set b : ℝ := 1 + 2 / (ε / 2)
    have hb1 : 1 ≤ b := by simp only [b]; linarith [show 0 < 2 / (ε / 2) by positivity]
    have hb9 : b ≤ 9 / ε := by
      simp only [b]
      rw [show (2 : ℝ) / (ε / 2) = 4 / ε by field_simp; ring, show (9 : ℝ) / ε = 5 / ε + 4 / ε by
        ring]
      have : 1 ≤ 5 / ε := by rw [le_div_iff₀ hε]; linarith
      linarith
    have hι := card_topIdx_le (n := n) r
    calc (net.card : ℝ) ≤ ((NW ×ˢ NV).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = (NW.card : ℝ) * NV.card := by rw [Finset.card_product]; push_cast; ring
      _ ≤ b ^ (Fintype.card m * Fintype.card ι) * b ^ (Fintype.card n * Fintype.card ι) := by
          rw [← hdW, ← hdV]
          exact mul_le_mul hNWcard hNVcard (by positivity) (by positivity)
      _ = b ^ ((Fintype.card m + Fintype.card n) * Fintype.card ι) := by rw [← pow_add]; ring_nf
      _ ≤ b ^ ((Fintype.card m + Fintype.card n + 1) * r) :=
          pow_le_pow_right₀ hb1 (Nat.mul_le_mul (by omega) hι)
      _ ≤ (9 / ε) ^ ((Fintype.card m + Fintype.card n + 1) * r) :=
          pow_le_pow_left₀ (by positivity) hb9 _

end LoraRank
