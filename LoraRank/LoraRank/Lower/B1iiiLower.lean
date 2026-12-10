import LoraRank.Lower.TheoremAii
import LoraRank.Lower.DiagSV
import LoraRank.Prob.B1Risk
import LoraRank.Prob.B4Joint

/-!
# Theorem B1(iii): the lower bound

Multi-layer Gaussian design `x_ℓ = R_ℓ w_ℓ` (block-diagonal `Σ = diag(R_ℓR_ℓᵀ)`), data law
`designLaw s (diag R) σ Δ`, risk `‖Δ̂ − Δ*‖_Σ²`, class `𝒜`: `σᵢ(Δ*_ℓ R_ℓ) ≤ C_ℓ(i+1)^{−α_ℓ}`.

* `B1iii_approx_floor` (approximation floor): the envelope target `Δ̄*` (whitened blocks with
  singular values exactly `C_ℓ i^{−α_ℓ}`, `i ≤ m_ℓ`) is in `𝒜`, and every `Δ̂ ∈ 𝓜(r)` with
  `r ∈ ℛ_P` has `R(Δ̂) ≥ A_P = min_{ℛ_P} ∑_ℓ T̄_ℓ(r_ℓ)`, surely (Lemma B.1).
* `B1iii_est_floor` (estimation floor, any measurable estimator): product prior over the layers'
  Part A packings; for each layer, Fano on the family obtained by varying that layer's index
  (`aii_family`), then averaging over the other layers' indices. Some `Δ* ∈ 𝒜` has
  `E R(Δ̂) ≥ (c/2) U₀`.
* `B1iii_lower`: for estimators whose output always lies in some `𝓜(r)`, `r ∈ ℛ_P`, some
  `Δ* ∈ 𝒜` has `E R(Δ̂) ≥ max(A_P, (c/2) U₀)`.

`A_P` enters as any `A` with `A ≤ ∑_ℓ T̄_ℓ(r_ℓ)` for all `r ∈ ℛ_P` (so `A = A_P` is allowed).
-/

open MeasureTheory ProbabilityTheory Finset Matrix InformationTheory
open scoped ENNReal MatrixOrder

namespace LoraRank

variable {ι : Type} [Fintype ι] [LinearOrder ι] {κ : Type} [Fintype κ] [DecidableEq κ]
  {d : ι → Type} [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)]

/-! ### The approximation floor -/

/-- The envelope values `C_ℓ(i+1)^{−α_ℓ}`. -/
noncomputable def envVal (E : Envelope ι) (ℓ : ι) (i : ℕ) : ℝ := E.C ℓ * ((i : ℝ) + 1) ^ (-E.α ℓ)

lemma envVal_nonneg (E : Envelope ι) (ℓ : ι) (i : ℕ) : 0 ≤ envVal E ℓ i := by
  have := E.C_pos ℓ; unfold envVal; positivity

lemma envVal_anti (E : Envelope ι) (ℓ : ι) : Antitone (envVal E ℓ) := fun i j hij => by
  unfold envVal
  have hα : 0 < E.α ℓ := by linarith [E.α_gt ℓ]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1) (by linarith)) (E.C_pos ℓ).le

lemma envVal_sq (E : Envelope ι) (ℓ : ι) (i : ℕ) : envVal E ℓ i ^ 2 = E.energy ℓ i := by
  unfold envVal Envelope.energy
  rw [mul_pow, ← Real.rpow_natCast (((i : ℝ) + 1) ^ (-E.α ℓ)), ← Real.rpow_mul (by positivity)]
  congr 2; push_cast; ring

variable (κ d) in
/-- Block `ℓ` of the whitened envelope target: `σᵢ = C_ℓ(i+1)^{−α_ℓ}` for `i < min(d_ℓ, k)`. -/
noncomputable def envBlock (E : Envelope ι) (ℓ : ι) : Matrix κ (d ℓ) ℝ :=
  diagMat ((Fin.castLEEmb (min_le_right (Fintype.card (d ℓ)) (Fintype.card κ))).trans
      (Fintype.equivFin κ).symm.toEmbedding)
    ((Fin.castLEEmb (min_le_left (Fintype.card (d ℓ)) (Fintype.card κ))).trans
      (Fintype.equivFin (d ℓ)).symm.toEmbedding) (envVal E ℓ)

lemma msv_envBlock_le (E : Envelope ι) (ℓ : ι) (i : ℕ) :
    msv (envBlock κ d E ℓ) i ≤ envVal E ℓ i :=
  msv_diagMat_le _ _ (envVal_anti E ℓ) (envVal_nonneg E ℓ) i

/-- `T̄_ℓ(r) ≤ T_ℓ(r)` for the envelope block (in fact equal). -/
lemma tail_le_mtailSq_envBlock (E : Envelope ι)
    (hEm : ∀ ℓ, E.m ℓ = min (Fintype.card (d ℓ)) (Fintype.card κ)) (ℓ : ι) (r : ℕ) :
    E.toProblem.tail ℓ r ≤ mtailSq (envBlock κ d E ℓ) r := by
  change ∑ i ∈ Ico r (E.m ℓ), E.energy ℓ i ≤
    ∑ i ∈ Ico r (Module.finrank ℝ (EuclideanSpace ℝ (d ℓ))), msv (envBlock κ d E ℓ) i ^ 2
  rw [finrank_euclideanSpace, hEm]
  refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico_right (min_le_left _ _)) fun _ _ _ => sq_nonneg _)
  rw [← envVal_sq]
  exact pow_le_pow_left₀ (envVal_nonneg E ℓ i)
    (le_msv_diagMat _ _ (envVal_anti E ℓ) (envVal_nonneg E ℓ) (mem_Ico.1 hi).2) 2

variable [DecidableEq ι]

/-- **Theorem B1(iii), approximation floor.** The envelope target `Δ̄*` is in `𝒜`, and every
`Δ̂ ∈ 𝓜(r)` with `r ∈ ℛ_P` has `‖Δ̂ − Δ̄*‖_Σ² ≥ A_P`. -/
theorem B1iii_approx_floor (E : Envelope ι)
    (hEm : ∀ ℓ, E.m ℓ = min (Fintype.card (d ℓ)) (Fintype.card κ))
    {R S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ} (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ)
    (hdet : ∀ ℓ, IsUnit (R ℓ).det) (P : ℝ) :
    ∃ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ,
      (∀ ℓ (i : ℕ), msv (blk Δ ℓ * R ℓ) i ≤ E.C ℓ * ((i : ℝ) + 1) ^ (-E.α ℓ)) ∧
      ∀ A : ℝ, (∀ r, E.toProblem.Feasible r → E.toProblem.cost r ≤ P →
          A ≤ ∑ ℓ, E.toProblem.tail ℓ (r ℓ)) →
        ∀ (Δh : Matrix κ (Σ ℓ, d ℓ) ℝ) (r : ι → ℕ), E.toProblem.Feasible r →
          E.toProblem.cost r ≤ P → (∀ ℓ, (blk Δh ℓ).rank ≤ r ℓ) →
          A ≤ wSq (Δh - Δ) (blockDiagonal' S) := by
  have hblk : ∀ ℓ, blk (stack fun ℓ => envBlock κ d E ℓ * (R ℓ)⁻¹) ℓ * R ℓ = envBlock κ d E ℓ :=
    fun ℓ => by rw [blk_stack, Matrix.mul_assoc, nonsing_inv_mul _ (hdet ℓ), Matrix.mul_one]
  refine ⟨stack fun ℓ => envBlock κ d E ℓ * (R ℓ)⁻¹, fun ℓ i => ?_,
    fun A hA Δh r hr hc hrank => ?_⟩
  · rw [hblk]; exact msv_envBlock_le E ℓ i
  · refine (hA r hr hc).trans ?_
    refine le_trans ?_ ((lemmaB1 _ hR hdet r).2 ⟨Δh, hrank, rfl⟩)
    exact sum_le_sum fun ℓ _ => by rw [hblk]; exact tail_le_mtailSq_envBlock E hEm ℓ (r ℓ)

/-! ### The estimation floor -/

section split

variable {N : ι → ℕ}

/-- The prior index with layer `ℓ` set to `b` and the others to `rest`. -/
def splitIdx (ℓ : ι) (b : Fin (N ℓ)) (rest : ∀ m : {m // m ≠ ℓ}, Fin (N m)) : ∀ m, Fin (N m) :=
  (Equiv.piSplitAt ℓ (fun m => Fin (N m))).symm (b, rest)

lemma splitIdx_self (ℓ : ι) (b : Fin (N ℓ)) (rest : ∀ m : {m // m ≠ ℓ}, Fin (N m)) :
    splitIdx ℓ b rest ℓ = b := by
  simp [splitIdx, Equiv.piSplitAt]

lemma splitIdx_ne (ℓ : ι) (b b' : Fin (N ℓ)) (rest : ∀ m : {m // m ≠ ℓ}, Fin (N m)) {m : ι}
    (hm : m ≠ ℓ) : splitIdx ℓ b rest m = splitIdx ℓ b' rest m := by
  simp [splitIdx, Equiv.piSplitAt, hm]

/-- `∑_j g(j) = ∑_rest ∑_b g(split(b, rest))`. -/
lemma sum_splitIdx (ℓ : ι) (g : (∀ m, Fin (N m)) → ℝ≥0∞) :
    ∑ j, g j = ∑ rest : (∀ m : {m // m ≠ ℓ}, Fin (N m)), ∑ b, g (splitIdx ℓ b rest) := by
  rw [← Equiv.sum_comp (Equiv.piSplitAt ℓ (fun m => Fin (N m))).symm, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

end split

/-- **Theorem B1(iii), estimation floor** (from `GrassmannianPacking` and `Fano`). With `c` the
constant of Theorem A(ii) (`aii_family`), if every layer satisfies A(ii)'s conditions for
dimensions `(d_ℓ, k)`, then every measurable estimator has some `Δ* ∈ 𝒜` with
`E R(Δ̂) ≥ (c/2) U₀`, `U₀ = ∑_ℓ C_ℓ^{1/α_ℓ}(σ²w_ℓ/n)^{1−γ_ℓ}`. -/
theorem B1iii_est_floor (hPack : Hyp.GrassmannianPacking) (hFano : Hyp.Fano) :
    ∃ c c' d₀ : ℝ, 0 < c ∧ 1 ≤ c' ∧ 0 < d₀ ∧
      ∀ (s : Type) [Fintype s] [DecidableEq s] {R S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ},
        (∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) → (∀ ℓ, IsUnit (R ℓ).det) → ∀ σ : ℝ, 0 < σ →
        ∀ E : Envelope ι, (∀ ℓ, E.w ℓ = Fintype.card (d ℓ) + Fintype.card κ) →
        E.β = 256 * σ ^ 2 / Fintype.card s →
        (∀ ℓ, d₀ ≤ (max (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ) ∧
          2 ≤ (c' * E.C ℓ ^ 2 * Fintype.card s /
            (σ ^ 2 * (max (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ))) ^ (1 / (2 * E.α ℓ)) ∧
          (c' * E.C ℓ ^ 2 * Fintype.card s /
            (σ ^ 2 * (max (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ))) ^ (1 / (2 * E.α ℓ)) ≤
            (min (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ) / 2) →
        ∀ f : Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ → Matrix κ (Σ ℓ, d ℓ) ℝ, Measurable f →
          ∃ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ,
            (∀ ℓ (i : ℕ), msv (blk Δ ℓ * R ℓ) i ≤ E.C ℓ * ((i : ℝ) + 1) ^ (-E.α ℓ)) ∧
            ENNReal.ofReal (c / 2 * E.U0) ≤
              ∫⁻ x, ENNReal.ofReal (wSq (f x - Δ) (blockDiagonal' S))
                ∂(designLaw s (blockDiagonal' R) σ Δ) := by
  obtain ⟨c, c', d₀, hc, hc', hd₀, hfam⟩ := aii_family hPack
  refine ⟨c, c', d₀, hc, hc', hd₀, ?_⟩
  intro s _ _ R S hR hdet σ hσ E hEw hEβ hcond f hf
  set n : ℝ := (Fintype.card s : ℝ)
  -- per-layer packings
  choose N M b sp hN hb hsp hsv hKL hsep hratio hrate using fun ℓ =>
    hfam (d ℓ) κ n σ (E.α ℓ) (E.C ℓ) (Nat.cast_nonneg _) hσ (E.α_gt ℓ) (E.C_pos ℓ)
      (hcond ℓ).1 (hcond ℓ).2.1 (hcond ℓ).2.2
  -- the prior: `Mst j = [M_{1,j₁} | ⋯ | M_{L,j_L}]`, target `Δ j = Mst j · diag(R)⁻¹`
  set BR := blockDiagonal' R
  set Mst : (∀ ℓ, Fin (N ℓ)) → Matrix κ (Σ ℓ, d ℓ) ℝ := fun j => stack fun ℓ => M ℓ (j ℓ)
  set Δ : (∀ ℓ, Fin (N ℓ)) → Matrix κ (Σ ℓ, d ℓ) ℝ := fun j => stack fun ℓ => M ℓ (j ℓ) * (R ℓ)⁻¹
  have hΔblk : ∀ j ℓ, blk (Δ j) ℓ * R ℓ = M ℓ (j ℓ) := fun j ℓ => by
    simp only [Δ]; rw [blk_stack, Matrix.mul_assoc, nonsing_inv_mul _ (hdet ℓ), Matrix.mul_one]
  have hΔR : ∀ j, Δ j * BR = Mst j := fun j => by
    rw [← stack_blk (Δ j * BR)]
    simp only [Mst, BR, blk_mul_blockDiagonal', hΔblk]
  have hBD : BR * BRᵀ = blockDiagonal' S := by
    rw [blockDiagonal'_transpose, ← blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext hR)
  -- the whitened estimator and the per-layer risks
  set Mh : Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ → Matrix κ (Σ ℓ, d ℓ) ℝ :=
    fun x => f (x.1 * BRᵀ, x.2) * BR
  have hMh : Measurable Mh :=
    (Continuous.measurable (continuous_id.matrix_mul continuous_const :
      Continuous fun A : Matrix κ (Σ ℓ, d ℓ) ℝ => A * BR)).comp
      (hf.comp ((continuous_fst.matrix_mul continuous_const).prodMk continuous_snd).measurable)
  have hmeas : ∀ ℓ (θ : Matrix κ (d ℓ) ℝ),
      Measurable fun x => ENNReal.ofReal (frobSq (blk (Mh x) ℓ - θ)) := fun ℓ θ =>
    ENNReal.measurable_ofReal.comp ((show Continuous fun A : Matrix κ (Σ ℓ, d ℓ) ℝ =>
      frobSq (blk A ℓ - θ) by
        unfold frobSq
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (((continuous_blk ℓ).matrix_elem i j).sub continuous_const).pow 2).measurable.comp hMh)
  set G : ι → (∀ ℓ, Fin (N ℓ)) → ℝ≥0∞ := fun ℓ j =>
    ∫⁻ x, ENNReal.ofReal (frobSq (blk (Mh x) ℓ - M ℓ (j ℓ))) ∂(dataLaw s (Σ ℓ, d ℓ) κ σ (Mst j))
  have hrisk : ∀ j, ∫⁻ x, ENNReal.ofReal (wSq (f x - Δ j) (blockDiagonal' S))
      ∂(designLaw s BR σ (Δ j)) = ∑ ℓ, G ℓ j := fun j => by
    rw [← hBD, risk_eq_whitened BR σ (Δ j) f hf, hΔR, ← lintegral_finsetSum _
      fun ℓ _ => hmeas ℓ _]
    refine lintegral_congr fun x => ?_
    rw [frobSq_eq_sum_blk, ENNReal.ofReal_sum_of_nonneg fun ℓ _ => frobSq_nonneg _]
    rfl
  -- Fano for layer `ℓ`, the other indices fixed
  have hlayer : ∀ ℓ, ∑ j, ENNReal.ofReal (sp ℓ ^ 2 / 2) ≤ ∑ j, G ℓ j := fun ℓ => by
    rw [sum_splitIdx ℓ (fun _ => _), sum_splitIdx ℓ (G ℓ)]
    refine sum_le_sum fun rest _ => ?_
    have hKLb : ∀ u u' : Fin (N ℓ), klDiv (dataLaw s (Σ ℓ, d ℓ) κ σ (Mst (splitIdx ℓ u rest)))
        (dataLaw s (Σ ℓ, d ℓ) κ σ (Mst (splitIdx ℓ u' rest))) ≤ ENNReal.ofReal (b ℓ) :=
      fun b₁ b₂ => by
        refine (klDiv_dataLaw_le hσ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
        have : frobSq (Mst (splitIdx ℓ b₁ rest) - Mst (splitIdx ℓ b₂ rest)) =
            frobSq (M ℓ b₁ - M ℓ b₂) := by
          rw [frobSq_eq_sum_blk, sum_eq_single ℓ]
          · simp only [Mst, blk_sub, blk_stack, splitIdx_self]
          · intro m _ hm
            simp only [Mst, blk_sub, blk_stack, splitIdx_ne ℓ b₁ b₂ rest hm, sub_self]
            simp [frobSq]
          · simp
        rw [this]; exact hKL ℓ b₁ b₂
    have hF := fano_estimation hFano (hN ℓ)
      (fun b => dataLaw s (Σ ℓ, d ℓ) κ σ (Mst (splitIdx ℓ b rest))) (hb ℓ) hKLb (M ℓ) (hsp ℓ)
      (hsep ℓ) (fun x => blk (Mh x) ℓ) ((continuous_blk ℓ).measurable.comp hMh)
    have hF' := (ENNReal.ofReal_le_ofReal (hratio ℓ)).trans hF
    have hNne : (N ℓ : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ℓ ≠ 0 by have := hN ℓ; omega)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (N ℓ : ℝ≥0∞) * ENNReal.ofReal (sp ℓ ^ 2 / 2)
        ≤ N ℓ * ((N ℓ : ℝ≥0∞)⁻¹ * ∑ b, ∫⁻ x, ENNReal.ofReal (frobSq (blk (Mh x) ℓ - M ℓ b))
            ∂(dataLaw s (Σ ℓ, d ℓ) κ σ (Mst (splitIdx ℓ b rest)))) := by gcongr
      _ = ∑ b, G ℓ (splitIdx ℓ b rest) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hNne (ENNReal.natCast_ne_top _), one_mul]
        refine sum_congr rfl fun b _ => ?_
        simp only [G, splitIdx_self]
  -- some prior index has total risk at least the sum of the layer floors
  have hJ : (univ : Finset (∀ ℓ, Fin (N ℓ))).Nonempty :=
    univ_nonempty_iff.2 ⟨fun ℓ => ⟨0, by have := hN ℓ; omega⟩⟩
  obtain ⟨j, -, hj⟩ := ENNReal.exists_le_of_sum_le hJ (f := fun _ => ∑ ℓ, ENNReal.ofReal
    (sp ℓ ^ 2 / 2)) (g := fun j => ∑ ℓ, G ℓ j) (by
      rw [Finset.sum_comm, Finset.sum_comm (f := fun j ℓ => G ℓ j)]
      exact sum_le_sum fun ℓ _ => hlayer ℓ)
  refine ⟨Δ j, fun ℓ i => by rw [hΔblk]; exact hsv ℓ (j ℓ) i, ?_⟩
  rw [hrisk j]
  refine le_trans ?_ hj
  -- `(c/2) U₀ ≤ ∑_ℓ c C_ℓ^{1/α_ℓ}(σ² d′_ℓ/n)^{1−γ_ℓ} ≤ ∑_ℓ s_ℓ²/2`
  have hU : c / 2 * E.U0 = ∑ ℓ, c / 2 * (E.C ℓ ^ (1 / E.α ℓ) *
      (σ ^ 2 * E.w ℓ / n) ^ (1 - 1 / (2 * E.α ℓ))) := by
    rw [Envelope.U0, Finset.mul_sum]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [hEβ, Envelope.γ]; congr 3; ring
  rw [hU, ENNReal.ofReal_sum_of_nonneg fun ℓ _ => by
    have := E.C_pos ℓ; have := E.w_pos ℓ; positivity]
  refine sum_le_sum fun ℓ _ => ENNReal.ofReal_le_ofReal ((le_trans ?_ (hrate ℓ)))
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    have h2 := (hcond ℓ).2.1
    rw [hn0, mul_zero, zero_div, Real.zero_rpow (by have := E.two_α_pos ℓ; positivity)] at h2
    linarith
  -- `(σ²w/n)^{1−γ}/2 ≤ (σ²d′/n)^{1−γ}` since `w ≤ 2d′` and `0 < 1 − γ ≤ 1`
  set γ := 1 / (2 * E.α ℓ)
  have hγ0 : 0 < γ := by have := E.two_α_pos ℓ; positivity
  have hγ1 : γ < 1 := by
    simp only [γ]; rw [div_lt_one (E.two_α_pos ℓ)]; linarith [E.α_gt ℓ]
  set dm : ℝ := ((max (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ) : ℝ)
  have hw2 : E.w ℓ ≤ 2 * dm := by
    rw [hEw ℓ]; simp only [dm]; push_cast
    linarith [le_max_left (Fintype.card (d ℓ) : ℝ) (Fintype.card κ),
      le_max_right (Fintype.card (d ℓ) : ℝ) (Fintype.card κ)]
  have hw0 := E.w_pos ℓ
  have hC := Real.rpow_pos_of_pos (E.C_pos ℓ) (1 / E.α ℓ)
  have hhalf : (1 / 2 : ℝ) ≤ (1 / 2) ^ (1 - γ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (by linarith : 1 - γ ≤ 1)
  have hmono : (1 / 2 : ℝ) ^ (1 - γ) * (σ ^ 2 * E.w ℓ / n) ^ (1 - γ) ≤
      (σ ^ 2 * dm / n) ^ (1 - γ) := by
    rw [show (1 / 2 : ℝ) ^ (1 - γ) * (σ ^ 2 * E.w ℓ / n) ^ (1 - γ) =
        (1 / 2 * (σ ^ 2 * E.w ℓ / n)) ^ (1 - γ) from
          (Real.mul_rpow (by norm_num) (by positivity)).symm]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    rw [show 1 / 2 * (σ ^ 2 * E.w ℓ / n) = σ ^ 2 * (E.w ℓ / 2) / n by ring]
    gcongr; linarith
  have hpos : 0 ≤ (σ ^ 2 * E.w ℓ / n) ^ (1 - γ) := by positivity
  calc c / 2 * (E.C ℓ ^ (1 / E.α ℓ) * (σ ^ 2 * E.w ℓ / n) ^ (1 - γ))
      = c * E.C ℓ ^ (1 / E.α ℓ) * (1 / 2 * (σ ^ 2 * E.w ℓ / n) ^ (1 - γ)) := by ring
    _ ≤ c * E.C ℓ ^ (1 / E.α ℓ) * (σ ^ 2 * dm / n) ^ (1 - γ) := by
        gcongr; nlinarith

lemma isProbabilityMeasure_designLaw (s : Type) [Fintype s] {p q : Type} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (R : Matrix p p ℝ) (σ : ℝ) (Δ : Matrix q p ℝ) :
    IsProbabilityMeasure (designLaw s R σ Δ) :=
  (Measure.isProbabilityMeasure_map_iff (show Continuous fun x : Matrix s p ℝ × Matrix s q ℝ =>
    (x.1 * Rᵀ, x.1 * Rᵀ * Δᵀ + σ • x.2) by fun_prop).measurable.aemeasurable).2 inferInstance

/-- **Theorem B1(iii), lower bound** (from `GrassmannianPacking` and `Fano`). For every
measurable estimator in `𝔈_P` (output in some `𝓜(r)`, `r ∈ ℛ_P`, chosen from the data) and every
`A ≤ A_P`, some `Δ* ∈ 𝒜` has `E R(Δ̂) ≥ max(A, (c/2) U₀)`, with `c` from Theorem A(ii). -/
theorem B1iii_lower (hPack : Hyp.GrassmannianPacking) (hFano : Hyp.Fano) :
    ∃ c c' d₀ : ℝ, 0 < c ∧ 1 ≤ c' ∧ 0 < d₀ ∧
      ∀ (s : Type) [Fintype s] [DecidableEq s] {R S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ},
        (∀ ℓ, R ℓ * (R ℓ)ᵀ = S ℓ) → (∀ ℓ, IsUnit (R ℓ).det) → ∀ σ : ℝ, 0 < σ →
        ∀ E : Envelope ι, (∀ ℓ, E.m ℓ = min (Fintype.card (d ℓ)) (Fintype.card κ)) →
        (∀ ℓ, E.w ℓ = Fintype.card (d ℓ) + Fintype.card κ) →
        E.β = 256 * σ ^ 2 / Fintype.card s →
        (∀ ℓ, d₀ ≤ (max (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ) ∧
          2 ≤ (c' * E.C ℓ ^ 2 * Fintype.card s /
            (σ ^ 2 * (max (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ))) ^ (1 / (2 * E.α ℓ)) ∧
          (c' * E.C ℓ ^ 2 * Fintype.card s /
            (σ ^ 2 * (max (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ))) ^ (1 / (2 * E.α ℓ)) ≤
            (min (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ) / 2) →
        ∀ (P A : ℝ), (∀ r, E.toProblem.Feasible r → E.toProblem.cost r ≤ P →
            A ≤ ∑ ℓ, E.toProblem.tail ℓ (r ℓ)) →
        ∀ f : Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ → Matrix κ (Σ ℓ, d ℓ) ℝ, Measurable f →
          (∀ x, ∃ r, E.toProblem.Feasible r ∧ E.toProblem.cost r ≤ P ∧
            ∀ ℓ, (blk (f x) ℓ).rank ≤ r ℓ) →
          ∃ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ,
            (∀ ℓ (i : ℕ), msv (blk Δ ℓ * R ℓ) i ≤ E.C ℓ * ((i : ℝ) + 1) ^ (-E.α ℓ)) ∧
            ENNReal.ofReal (max A (c / 2 * E.U0)) ≤
              ∫⁻ x, ENNReal.ofReal (wSq (f x - Δ) (blockDiagonal' S))
                ∂(designLaw s (blockDiagonal' R) σ Δ) := by
  obtain ⟨c, c', d₀, hc, hc', hd₀, hest⟩ := B1iii_est_floor (κ := κ) (d := d) hPack hFano
  refine ⟨c, c', d₀, hc, hc', hd₀, ?_⟩
  intro s _ _ R S hR hdet σ hσ E hEm hEw hEβ hcond P A hA f hf hfP
  rcases le_total A (c / 2 * E.U0) with hle | hle
  · rw [max_eq_right hle]
    exact hest s hR hdet σ hσ E hEw hEβ hcond f hf
  · rw [max_eq_left hle]
    obtain ⟨Δ, hΔ, hfloor⟩ := B1iii_approx_floor (κ := κ) E hEm hR hdet P
    refine ⟨Δ, hΔ, ?_⟩
    haveI := isProbabilityMeasure_designLaw s (blockDiagonal' R) σ Δ
    calc ENNReal.ofReal A = ∫⁻ _, ENNReal.ofReal A ∂(designLaw s (blockDiagonal' R) σ Δ) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono fun x => by
          obtain ⟨r, hr, hcost, hrank⟩ := hfP x
          exact ENNReal.ofReal_le_ofReal (hfloor A hA (f x) r hr hcost hrank)

/-- **Theorem B1(iii), lower bound, `Σ_ℓ^{1/2}` form** (the paper's statement): design
`x_ℓ = Σ_ℓ^{1/2}w_ℓ`, class `σᵢ(Δ*_ℓΣ_ℓ^{1/2}) ≤ C_ℓ(i+1)^{−α_ℓ}`. -/
theorem B1iii_lower_sqrt (hPack : Hyp.GrassmannianPacking) (hFano : Hyp.Fano) :
    ∃ c c' d₀ : ℝ, 0 < c ∧ 1 ≤ c' ∧ 0 < d₀ ∧
      ∀ (s : Type) [Fintype s] [DecidableEq s] {S : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ},
        (∀ ℓ, (S ℓ).PosDef) → ∀ σ : ℝ, 0 < σ →
        ∀ E : Envelope ι, (∀ ℓ, E.m ℓ = min (Fintype.card (d ℓ)) (Fintype.card κ)) →
        (∀ ℓ, E.w ℓ = Fintype.card (d ℓ) + Fintype.card κ) →
        E.β = 256 * σ ^ 2 / Fintype.card s →
        (∀ ℓ, d₀ ≤ (max (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ) ∧
          2 ≤ (c' * E.C ℓ ^ 2 * Fintype.card s /
            (σ ^ 2 * (max (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ))) ^ (1 / (2 * E.α ℓ)) ∧
          (c' * E.C ℓ ^ 2 * Fintype.card s /
            (σ ^ 2 * (max (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ))) ^ (1 / (2 * E.α ℓ)) ≤
            (min (Fintype.card (d ℓ)) (Fintype.card κ) : ℕ) / 2) →
        ∀ (P A : ℝ), (∀ r, E.toProblem.Feasible r → E.toProblem.cost r ≤ P →
            A ≤ ∑ ℓ, E.toProblem.tail ℓ (r ℓ)) →
        ∀ f : Matrix s (Σ ℓ, d ℓ) ℝ × Matrix s κ ℝ → Matrix κ (Σ ℓ, d ℓ) ℝ, Measurable f →
          (∀ x, ∃ r, E.toProblem.Feasible r ∧ E.toProblem.cost r ≤ P ∧
            ∀ ℓ, (blk (f x) ℓ).rank ≤ r ℓ) →
          ∃ Δ : Matrix κ (Σ ℓ, d ℓ) ℝ,
            (∀ ℓ (i : ℕ), msv (blk Δ ℓ * CFC.sqrt (S ℓ)) i ≤ E.C ℓ * ((i : ℝ) + 1) ^ (-E.α ℓ)) ∧
            ENNReal.ofReal (max A (c / 2 * E.U0)) ≤
              ∫⁻ x, ENNReal.ofReal (wSq (f x - Δ) (blockDiagonal' S))
                ∂(designLaw s (blockDiagonal' fun ℓ => CFC.sqrt (S ℓ)) σ Δ) := by
  obtain ⟨c, c', d₀, hc, hc', hd₀, h⟩ := B1iii_lower (κ := κ) (d := d) hPack hFano
  exact ⟨c, c', d₀, hc, hc', hd₀, fun s _ _ S hS => h s (R := fun ℓ => CFC.sqrt (S ℓ))
    (fun ℓ => sqrt_mul_transpose_sqrt (hS ℓ).posSemidef) (fun ℓ => isUnit_det_sqrt (hS ℓ))⟩

end LoraRank
