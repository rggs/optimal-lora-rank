import LoraRank.Hypotheses
import LoraRank.LinAlg.Nuclear
import LoraRank.Prob.BallNet

/-!
# Lemma B.N (block-rank net), from `LowRankNet`

Blocks `ℓ ∈ ι`, `V = (V_ℓ)` with `V_ℓ ∈ ℝ^{k×d_ℓ}`, and
`𝒯(s) = {V : rank V_ℓ ≤ s_ℓ, ∑_ℓ ‖V_ℓ‖_F² ≤ 1}` (`blockSet s`). For `ε ∈ (0, 1]` there is an
`ε`-net `𝒩 ⊂ 𝒯(s)` in Frobenius norm with

  `log |𝒩| ≤ ∑_ℓ s_ℓ (w_ℓ + 1) log(18/ε) + L₊(s) log(6/ε)`,   `w_ℓ = d_ℓ + k`.

* `lemmaBN_card`: the net, with `|𝒩| ≤ (6/ε)^{|A|} ∏_{ℓ∈A} (18/ε)^{(k+d_ℓ+1)s_ℓ}` over the active
  blocks `A = {ℓ : s_ℓ ≥ 1, k ≥ 1, d_ℓ ≥ 1}` (blocks outside `A` are zero on `𝒯(s)`).
* `lemmaBN`: the paper's logarithmic form.

The per-block nets are `LowRankNet` (Candès–Plan Lemma 3.1) at `ε/2`; the scale net is
`exists_ball_net` (proved here, volumetric) at `ε/2`.
-/

open Finset
open scoped Matrix

namespace LoraRank

section Aux

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

lemma frobSq_smul (c : ℝ) (M : Matrix m n ℝ) : frobSq (c • M) = c ^ 2 * frobSq M := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma frob_smul (c : ℝ) (M : Matrix m n ℝ) : frob (c • M) = |c| * frob M := by
  rw [frob, frob, frobSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma rank_smul_le (c : ℝ) (M : Matrix m n ℝ) : (c • M).rank ≤ M.rank := by
  by_cases hc : c = 0
  · simp [hc, Matrix.rank_zero]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero hc)]

lemma eq_zero_of_rank_eq_zero {M : Matrix m n ℝ} (h : M.rank = 0) : M = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  have := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

lemma exists_unit_rank_one (hm : 0 < Fintype.card m) (hn : 0 < Fintype.card n) :
    ∃ M : Matrix m n ℝ, M.rank ≤ 1 ∧ frobSq M = 1 := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.1 hm
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.1 hn
  refine ⟨Matrix.vecMulVec (Pi.single i₀ 1) (Pi.single j₀ 1), Matrix.rank_vecMulVec_le _ _, ?_⟩
  simp [frobSq, Matrix.vecMulVec_apply, Pi.single_apply, ite_pow]

end Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
  {d : ι → Type} [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)]

variable (κ d) in
/-- `𝒯(s) = {V : rank V_ℓ ≤ s_ℓ, ∑_ℓ ‖V_ℓ‖_F² ≤ 1}`. -/
def blockSet (s : ι → ℕ) : Set (∀ ℓ, Matrix κ (d ℓ) ℝ) :=
  {V | (∀ ℓ, (V ℓ).rank ≤ s ℓ) ∧ ∑ ℓ, frobSq (V ℓ) ≤ 1}

variable (κ d) in
/-- The active blocks: `s_ℓ ≥ 1` and both dimensions nonzero. -/
def activeSet (s : ι → ℕ) : Finset ι :=
  univ.filter fun ℓ => 1 ≤ s ℓ ∧ 0 < Fintype.card κ ∧ 0 < Fintype.card (d ℓ)

lemma eq_zero_of_not_active {s : ι → ℕ} {V : ∀ ℓ, Matrix κ (d ℓ) ℝ} (hV : V ∈ blockSet κ d s)
    {ℓ : ι} (hℓ : ℓ ∉ activeSet κ d s) : V ℓ = 0 := by
  simp only [activeSet, mem_filter, mem_univ, true_and, not_and_or, not_le, not_lt,
    Nat.lt_one_iff, Nat.le_zero] at hℓ
  rcases hℓ with h | h | h
  · exact eq_zero_of_rank_eq_zero (by have := hV.1 ℓ; omega)
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 h
    ext i; exact isEmptyElim i
  · have : IsEmpty (d ℓ) := Fintype.card_eq_zero_iff.1 h
    ext i j; exact isEmptyElim j

/-- `∑_ℓ (if ℓ ∈ A then f ℓ else 0) = ∑_{a : A} f a`. -/
lemma sum_dite_mem (A : Finset ι) (f : ∀ ℓ, ℓ ∈ A → ℝ) :
    ∑ ℓ, (if h : ℓ ∈ A then f ℓ h else 0) = ∑ a : A, f a a.2 := by
  calc ∑ ℓ, (if h : ℓ ∈ A then f ℓ h else 0)
        = ∑ ℓ ∈ A, (if h : ℓ ∈ A then f ℓ h else 0) :=
          (Finset.sum_subset (subset_univ A) fun ℓ _ hℓ => by simp [hℓ]).symm
    _ = ∑ a ∈ A.attach, (if h : (a : ι) ∈ A then f a h else 0) :=
          (Finset.sum_attach A _).symm
    _ = ∑ a : A, f a a.2 := by
          rw [← Finset.univ_eq_attach]
          exact Finset.sum_congr rfl fun a _ => by simp [a.2]

lemma euclidean_norm_sq {A : Type} [Fintype A] (t : EuclideanSpace ℝ A) :
    ‖t‖ ^ 2 = ∑ a, t a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- *Superseded by `lemmaBN_card_uncond`, which drops `Hyp.LowRankNet`
(discharged by `lowRankNet_holds`); kept unchanged, as the form proved from the hypothesis.*

**Lemma B.N (block-rank net), cardinality form.** -/
theorem lemmaBN_card (hNet : Hyp.LowRankNet) (s : ι → ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (∀ ℓ, Matrix κ (d ℓ) ℝ), (∀ V ∈ N, V ∈ blockSet κ d s) ∧
      (∀ V ∈ blockSet κ d s, ∃ V' ∈ N, ∑ ℓ, frobSq (V ℓ - V' ℓ) ≤ ε ^ 2) ∧
      (N.card : ℝ) ≤ (6 / ε) ^ (activeSet κ d s).card *
        ∏ ℓ ∈ activeSet κ d s, (18 / ε) ^ ((Fintype.card κ + Fintype.card (d ℓ) + 1) * s ℓ) := by
  classical
  set A := activeSet κ d s with hA_def
  set ε' := ε / 2 with hε'_def
  have hε' : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 := by linarith
  -- per-block nets (Candès–Plan) and the scale net
  have hblk : ∀ a : A, ∃ Nb : Finset (Matrix κ (d a) ℝ),
      (∀ Y ∈ Nb, Y.rank ≤ s a ∧ frobSq Y = 1) ∧
      (∀ X : Matrix κ (d a) ℝ, X.rank ≤ s a → frobSq X = 1 → ∃ Y ∈ Nb, frobSq (X - Y) ≤ ε' ^ 2) ∧
      (Nb.card : ℝ) ≤ (9 / ε') ^ ((Fintype.card κ + Fintype.card (d a) + 1) * s a) :=
    fun a => hNet.net (s a) ε' hε' hε'1
  choose Nb hNb1 hNb2 hNb3 using hblk
  obtain ⟨Nt, hNt1, hNt2, hNt3⟩ := exists_ball_net (E := EuclideanSpace ℝ A) hε' hε'1
  let build : EuclideanSpace ℝ A × (∀ a : A, Matrix κ (d a) ℝ) → ∀ ℓ, Matrix κ (d ℓ) ℝ :=
    fun p ℓ => if h : ℓ ∈ A then p.1 ⟨ℓ, h⟩ • p.2 ⟨ℓ, h⟩ else 0
  have hbuild_norm : ∀ p : EuclideanSpace ℝ A × (∀ a : A, Matrix κ (d a) ℝ),
      ∑ ℓ, frobSq (build p ℓ) = ∑ a : A, frobSq (p.1 a • p.2 a) := fun p => by
    rw [← sum_dite_mem A fun ℓ h => frobSq (p.1 ⟨ℓ, h⟩ • p.2 ⟨ℓ, h⟩)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases h : ℓ ∈ A
    · simp only [build, h, ↓reduceDIte]
    · simp only [build, h, ↓reduceDIte, frobSq, Matrix.zero_apply]; simp
  refine ⟨(Nt ×ˢ Fintype.piFinset Nb).image build, ?_, ?_, ?_⟩
  · -- the net lies in `𝒯(s)`
    intro V hV
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hV
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    rw [Fintype.mem_piFinset] at hp2
    refine ⟨fun ℓ => ?_, ?_⟩
    · by_cases h : ℓ ∈ A
      · simp only [build, h, ↓reduceDIte]
        exact (rank_smul_le _ _).trans (hNb1 _ _ (hp2 _)).1
      · simp [build, h, Matrix.rank_zero]
    · rw [hbuild_norm]
      simp_rw [frobSq_smul]
      have : ∀ a : A, p.1 a ^ 2 * frobSq (p.2 a) = p.1 a ^ 2 := fun a => by
        rw [(hNb1 a _ (hp2 a)).2, mul_one]
      simp_rw [this, ← euclidean_norm_sq]
      have := hNt1 p.1 hp1
      nlinarith [norm_nonneg p.1]
  · -- approximation
    intro V hV
    have hunit : ∀ a : A, ∃ U : Matrix κ (d a) ℝ, U.rank ≤ s a ∧ frobSq U = 1 := fun a => by
      have ha := a.2
      simp only [hA_def, activeSet, mem_filter, mem_univ, true_and] at ha
      obtain ⟨U, hU1, hU2⟩ := exists_unit_rank_one (m := κ) (n := d a) ha.2.1 ha.2.2
      exact ⟨U, hU1.trans ha.1, hU2⟩
    choose U hU1 hU2 using hunit
    set tv : A → ℝ := fun a => frob (V a)
    let Vb : ∀ a : A, Matrix κ (d a) ℝ := fun a => if tv a = 0 then U a else (tv a)⁻¹ • V a
    have hVb : ∀ a : A, (Vb a).rank ≤ s a ∧ frobSq (Vb a) = 1 := fun a => by
      by_cases h0 : tv a = 0
      · simp only [Vb, h0, ↓reduceIte]; exact ⟨hU1 a, hU2 a⟩
      · simp only [Vb, h0, ↓reduceIte]
        refine ⟨(rank_smul_le _ _).trans (hV.1 a), ?_⟩
        rw [frobSq_smul, ← frob_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0)]
    have hVeq : ∀ a : A, V a = tv a • Vb a := fun a => by
      by_cases h0 : tv a = 0
      · have : frobSq (V a) = 0 := by rw [← frob_sq]; simp [tv] at h0; rw [h0]; norm_num
        have hz : V a = 0 := by
          ext i j
          have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
            fun j _ => sq_nonneg (V a i j))).1 this i (mem_univ _)
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (V a i j))).1 h j
            (mem_univ _)
          simpa using this
        rw [hz, h0, zero_smul]
      · simp only [Vb, h0, ↓reduceIte, smul_smul, mul_inv_cancel₀ h0, one_smul]
    have hW : ∀ a : A, ∃ W ∈ Nb a, frobSq (Vb a - W) ≤ ε' ^ 2 := fun a =>
      hNb2 a (Vb a) (hVb a).1 (hVb a).2
    choose W hWmem hWerr using hW
    set t : EuclideanSpace ℝ A := WithLp.toLp 2 tv
    have ht_sq : ‖t‖ ^ 2 = ∑ a : A, frobSq (V a) := by
      rw [euclidean_norm_sq]
      exact Finset.sum_congr rfl fun a _ => frob_sq _
    have hsumA : ∑ a : A, frobSq (V a) ≤ 1 := by
      calc ∑ a : A, frobSq (V a) = ∑ ℓ ∈ A, frobSq (V ℓ) := Finset.sum_coe_sort A (fun ℓ => frobSq (V ℓ))
        _ ≤ ∑ ℓ, frobSq (V ℓ) :=
          Finset.sum_le_univ_sum_of_nonneg fun ℓ => frobSq_nonneg _
        _ ≤ 1 := hV.2
    have ht1 : ‖t‖ ≤ 1 := by
      have : ‖t‖ ^ 2 ≤ 1 := ht_sq ▸ hsumA
      nlinarith [norm_nonneg t]
    obtain ⟨t', ht'mem, ht'err⟩ := hNt2 t ht1
    refine ⟨build (t', W), Finset.mem_image_of_mem _ (Finset.mem_product.2
      ⟨ht'mem, Fintype.mem_piFinset.2 hWmem⟩), ?_⟩
    -- blockwise error
    have hblkerr : ∀ a : A, frobSq (V a - t' a • W a) ≤
        2 * tv a ^ 2 * ε' ^ 2 + 2 * (tv a - t' a) ^ 2 := fun a => by
      have hdecomp : V a - t' a • W a = tv a • (Vb a - W a) + (tv a - t' a) • W a := by
        rw [hVeq a, smul_sub, sub_smul]; abel
      have htv : 0 ≤ tv a := frob_nonneg _
      have hWn : frob (W a) = 1 := by rw [frob, (hNb1 a _ (hWmem a)).2, Real.sqrt_one]
      have hVbW : frob (Vb a - W a) ≤ ε' := by
        rw [frob]; exact Real.sqrt_le_iff.2 ⟨hε'.le, hWerr a⟩
      have hf : frob (V a - t' a • W a) ≤ tv a * ε' + |tv a - t' a| := by
        rw [hdecomp]
        calc frob (tv a • (Vb a - W a) + (tv a - t' a) • W a)
            ≤ frob (tv a • (Vb a - W a)) + frob ((tv a - t' a) • W a) := frob_add_le _ _
          _ = tv a * frob (Vb a - W a) + |tv a - t' a| := by
              rw [frob_smul, frob_smul, abs_of_nonneg htv, hWn, mul_one]
          _ ≤ tv a * ε' + |tv a - t' a| := by gcongr
      rw [← frob_sq]
      have h0 : 0 ≤ frob (V a - t' a • W a) := frob_nonneg _
      calc frob (V a - t' a • W a) ^ 2 ≤ (tv a * ε' + |tv a - t' a|) ^ 2 := by gcongr
        _ ≤ 2 * tv a ^ 2 * ε' ^ 2 + 2 * (tv a - t' a) ^ 2 := by
          nlinarith [sq_nonneg (tv a * ε' - |tv a - t' a|), sq_abs (tv a - t' a)]
    have hsplit : ∑ ℓ, frobSq (V ℓ - build (t', W) ℓ) = ∑ a : A, frobSq (V a - t' a • W a) := by
      rw [← sum_dite_mem A fun ℓ h => frobSq (V ℓ - t' ⟨ℓ, h⟩ • W ⟨ℓ, h⟩)]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases h : ℓ ∈ A
      · simp only [build, h, ↓reduceDIte]
      · simp only [build, h, ↓reduceDIte, eq_zero_of_not_active hV h, sub_zero]
        simp [frobSq]
    rw [hsplit]
    have hdiff : ∑ a : A, (tv a - t' a) ^ 2 ≤ ε' ^ 2 := by
      have : ‖t - t'‖ ^ 2 = ∑ a : A, (tv a - t' a) ^ 2 := by
        rw [euclidean_norm_sq]; rfl
      rw [← this]; gcongr
    calc ∑ a : A, frobSq (V a - t' a • W a)
        ≤ ∑ a : A, (2 * tv a ^ 2 * ε' ^ 2 + 2 * (tv a - t' a) ^ 2) :=
          Finset.sum_le_sum fun a _ => hblkerr a
      _ = 2 * ε' ^ 2 * ∑ a : A, frobSq (V a) + 2 * ∑ a : A, (tv a - t' a) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun a _ => by rw [← frob_sq]; ring
      _ ≤ 2 * ε' ^ 2 * 1 + 2 * ε' ^ 2 := by gcongr
      _ = ε ^ 2 := by rw [hε'_def]; ring
  · -- cardinality
    have h1 : (Nt.card : ℝ) ≤ (6 / ε) ^ A.card := by
      have h := hNt3
      rw [finrank_euclideanSpace, Fintype.card_coe] at h
      rwa [show (3 : ℝ) / ε' = 6 / ε by rw [hε'_def]; field_simp; norm_num] at h
    have h2 : ∀ a : A, ((Nb a).card : ℝ) ≤
        (18 / ε) ^ ((Fintype.card κ + Fintype.card (d a) + 1) * s a) := fun a => by
      have h := hNb3 a
      rwa [show (9 : ℝ) / ε' = 18 / ε by rw [hε'_def]; field_simp; norm_num] at h
    have hprod : ∏ a : A, ((Nb a).card : ℝ) ≤
        ∏ ℓ ∈ A, (18 / ε) ^ ((Fintype.card κ + Fintype.card (d ℓ) + 1) * s ℓ) := by
      rw [← Finset.prod_coe_sort A
        (fun ℓ => (18 / ε) ^ ((Fintype.card κ + Fintype.card (d ℓ) + 1) * s ℓ))]
      exact Finset.prod_le_prod₀ (fun a _ => Nat.cast_nonneg _) (fun a _ => h2 a)
    have hcard : (((Nt ×ˢ Fintype.piFinset Nb).image build).card : ℝ) ≤
        (Nt.card : ℝ) * ∏ a : A, ((Nb a).card : ℝ) := by
      have := Finset.card_image_le (s := Nt ×ˢ Fintype.piFinset Nb) (f := build)
      rw [Finset.card_product, Fintype.card_piFinset] at this
      exact_mod_cast this
    refine hcard.trans (mul_le_mul h1 hprod
      (Finset.prod_nonneg fun a _ => Nat.cast_nonneg _) (by positivity))

/-- `L₊(s) = #{ℓ : s_ℓ ≥ 1}`. -/
def activeCount (s : ι → ℕ) : ℕ := (univ.filter fun ℓ => 1 ≤ s ℓ).card

/-- *Superseded by `lemmaBN_uncond`, which drops `Hyp.LowRankNet`
(discharged by `lowRankNet_holds`); kept unchanged, as the form proved from the hypothesis.*

**Lemma B.N (block-rank net), the paper's form.** For `ε ∈ (0, 1]` there is an `ε`-net
`𝒩 ⊂ 𝒯(s)` in Frobenius norm with
`log |𝒩| ≤ ∑_ℓ s_ℓ (w_ℓ + 1) log(18/ε) + L₊(s) log(6/ε)`, `w_ℓ = d_ℓ + k`. -/
theorem lemmaBN (hNet : Hyp.LowRankNet) (s : ι → ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (∀ ℓ, Matrix κ (d ℓ) ℝ), (∀ V ∈ N, V ∈ blockSet κ d s) ∧
      (∀ V ∈ blockSet κ d s, ∃ V' ∈ N, ∑ ℓ, frobSq (V ℓ - V' ℓ) ≤ ε ^ 2) ∧
      Real.log N.card ≤ ∑ ℓ, (s ℓ : ℝ) * ((Fintype.card (d ℓ) + Fintype.card κ : ℝ) + 1) *
        Real.log (18 / ε) + (activeCount s : ℝ) * Real.log (6 / ε) := by
  classical
  obtain ⟨N, hN1, hN2, hN3⟩ := lemmaBN_card (κ := κ) (d := d) hNet s hε hε1
  refine ⟨N, hN1, hN2, ?_⟩
  set A := activeSet κ d s
  have h6 : 0 ≤ Real.log (6 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h18 : 0 ≤ Real.log (18 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hAsub : A ⊆ univ.filter fun ℓ => 1 ≤ s ℓ := fun ℓ hℓ => by
    simp only [A, activeSet, mem_filter, mem_univ, true_and] at hℓ ⊢; exact hℓ.1
  have hRHS : (A.card : ℝ) * Real.log (6 / ε) + ∑ ℓ ∈ A,
      (((Fintype.card κ + Fintype.card (d ℓ) + 1) * s ℓ : ℕ) : ℝ) * Real.log (18 / ε) ≤
      ∑ ℓ, (s ℓ : ℝ) * ((Fintype.card (d ℓ) + Fintype.card κ : ℝ) + 1) * Real.log (18 / ε) +
        (activeCount s : ℝ) * Real.log (6 / ε) := by
    rw [add_comm]
    gcongr
    · calc ∑ ℓ ∈ A, (((Fintype.card κ + Fintype.card (d ℓ) + 1) * s ℓ : ℕ) : ℝ) *
            Real.log (18 / ε)
          = ∑ ℓ ∈ A, (s ℓ : ℝ) * ((Fintype.card (d ℓ) + Fintype.card κ : ℝ) + 1) *
              Real.log (18 / ε) :=
            Finset.sum_congr rfl fun ℓ _ => by push_cast; ring
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun ℓ => by positivity
    · exact_mod_cast Finset.card_le_card hAsub
  rcases Nat.eq_zero_or_pos N.card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    refine le_trans ?_ hRHS
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) h6)
      (Finset.sum_nonneg fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) h18)
  · refine le_trans ?_ hRHS
    have hc : (0 : ℝ) < N.card := by exact_mod_cast hpos
    have h := Real.log_le_log hc hN3
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun _ _ => by positivity),
      Real.log_pow, Real.log_prod (fun _ _ => by positivity)] at h
    simp only [Real.log_pow] at h
    exact h

end LoraRank
