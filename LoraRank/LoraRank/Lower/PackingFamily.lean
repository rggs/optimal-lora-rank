import LoraRank.Hypotheses
import LoraRank.LinAlg.ProjectionDiff
import LoraRank.Prob.B4Pilot

/-!
# The packing family of Theorem A(ii), Steps 2–3

From `Hyp.GrassmannianPacking` (Lemma 3) with `m = d = max(d₁, d₂)`: matrices
`M_j = εU_jVᵀ` (or its transpose when `d₁ > d₂`), `j = 1, …, N`, with
* `log N ≥ c₁ r d`;
* every singular value at most `ε`, and `σᵢ(M_j) = 0` for `i ≥ r` (so `M_j ∈ 𝒜(α, C)` once
  `ε ≤ C r^{−α}`);
* `ε c₀√r/2 ≤ ‖M_j − M_k‖_F ≤ 2ε√r` for `j ≠ k` (Step 3, via `‖PPᵀ − QQᵀ‖_F ≤ 2‖P − Q‖_F`).
-/

open Matrix Finset

namespace LoraRank

/-- The first `r` coordinate vectors of `ℝ^a` as an `a × r` matrix (orthonormal columns). -/
def firstCols (a r : ℕ) : Matrix (Fin a) (Fin r) ℝ := Matrix.of fun i j => if (i : ℕ) = j then 1 else 0

lemma firstCols_orthonormal {a r : ℕ} (h : r ≤ a) : (firstCols a r)ᵀ * firstCols a r = 1 := by
  ext j j'
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j, lt_of_lt_of_le j.2 h⟩]
  · rw [Matrix.one_apply]
    simp only [firstCols, transpose_apply, of_apply, mul_ite, mul_one, mul_zero]
    by_cases hj : j = j'
    · subst hj; simp
    · have : (j : ℕ) ≠ j' := fun e => hj (Fin.ext e)
      simp [hj, this]
  · intro i _ hi
    have : (i : ℕ) ≠ j := fun e => hi (Fin.ext e)
    simp [firstCols, this]
  · simp

section family

variable {a b r : ℕ}

lemma frob_smul_mul_transpose_sub {U U' : Matrix (Fin a) (Fin r) ℝ} {V : Matrix (Fin b) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    frob (ε • (U * Vᵀ) - ε • (U' * Vᵀ)) = ε * frob (U - U') := by
  rw [← smul_sub, ← Matrix.sub_mul, frob, frobSq_smul, frobSq_mul_transpose_of_orthonormal hV,
    Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε, frob]

lemma msv_smul_mul_transpose_le {U : Matrix (Fin a) (Fin r) ℝ} {V : Matrix (Fin b) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {ε : ℝ} (hε : 0 ≤ ε) (i : ℕ) :
    msv (ε • (U * Vᵀ)) i ≤ ε := by
  refine (sv_antitone _ (Nat.zero_le i)).trans ?_
  change msv (ε • (U * Vᵀ)) 0 ≤ ε
  rw [msv_smul_zero _ hε]
  have h1 := msv_mul_le U Vᵀ
  rw [msv_transpose] at h1
  have h2 : msv U 0 * msv V 0 ≤ 1 := by
    have hu := msv_le_one_of_orthonormal hU
    have hv := msv_le_one_of_orthonormal hV
    nlinarith [sv_nonneg (Matrix.toEuclideanLin U) 0, sv_nonneg (Matrix.toEuclideanLin V) 0]
  nlinarith [sv_nonneg (Matrix.toEuclideanLin (U * Vᵀ)) 0]

lemma msv_eq_zero_of_rank_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {i : ℕ} (h : A.rank ≤ i) : msv A i = 0 := by
  rw [rank_eq_finrank_range] at h
  exact (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).2 h

lemma msv_smul_mul_transpose_eq_zero (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ)
    (ε : ℝ) {i : ℕ} (hi : r ≤ i) : msv (ε • (U * Vᵀ)) i = 0 := by
  refine msv_eq_zero_of_rank_le _ ?_
  calc (ε • (U * Vᵀ)).rank ≤ (U * Vᵀ).rank := rank_smul_le _ _
    _ ≤ U.rank := rank_mul_le_left _ _
    _ ≤ r := by simpa using rank_le_width U
    _ ≤ i := hi

end family

/-- **The packing family** (Steps 2–3 of Theorem A(ii)), from Lemma 3. -/
theorem exists_packing_family (hPack : Hyp.GrassmannianPacking) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ c₁ ≤ 8 ∧ ∀ (d₁ d₂ r : ℕ) (ε : ℝ), 0 ≤ ε → 1 ≤ r →
      2 * r ≤ min d₁ d₂ → ∃ (N : ℕ) (M : Fin N → Matrix (Fin d₂) (Fin d₁) ℝ),
        c₁ * r * (max d₁ d₂ : ℕ) ≤ Real.log N ∧
        (∀ j i, msv (M j) i ≤ ε) ∧ (∀ j i, r ≤ i → msv (M j) i = 0) ∧
        (∀ j k, j ≠ k → ε * (c₀ * √(r : ℝ) / 2) ≤ frob (M j - M k)) ∧
        (∀ j k, frob (M j - M k) ≤ 2 * ε * √(r : ℝ)) := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hc₁8, hP⟩ := hPack.bound
  refine ⟨c₀, c₁, hc₀, hc₁, hc₁8, fun d₁ d₂ r ε hε hr hmin => ?_⟩
  have hr1 : r ≤ d₁ := by have := min_le_left d₁ d₂; omega
  have hr2 : r ≤ d₂ := by have := min_le_right d₁ d₂; omega
  -- separation and diameter of the `U`'s
  have hUsep : ∀ {m : ℕ} {U U' : Matrix (Fin m) (Fin r) ℝ}, Uᵀ * U = 1 → U'ᵀ * U' = 1 →
      c₀ * √(r : ℝ) ≤ frob (U * Uᵀ - U' * U'ᵀ) → c₀ * √(r : ℝ) / 2 ≤ frob (U - U') :=
    fun {m U U'} hU hU' h => by have := frob_proj_sub_le hU hU'; linarith
  have hUdiam : ∀ {m : ℕ} {U U' : Matrix (Fin m) (Fin r) ℝ}, Uᵀ * U = 1 → U'ᵀ * U' = 1 →
      frob (U - U') ≤ 2 * √(r : ℝ) := fun {m U U'} hU hU' => by
    have h := frob_add_le U (-U')
    have hn : frob (-U') = frob U' := by simp [frob, frobSq]
    rw [← sub_eq_add_neg, hn] at h
    have e1 : frob U = √(r : ℝ) := by rw [frob, frobSq_of_orthonormal hU, Fintype.card_fin]
    have e2 : frob U' = √(r : ℝ) := by rw [frob, frobSq_of_orthonormal hU', Fintype.card_fin]
    rw [e1, e2] at h
    linarith
  rcases le_total d₁ d₂ with h12 | h21
  · -- `d = d₂`: `M_j = ε U_j Vᵀ` with `U_j ∈ ℝ^{d₂×r}`
    obtain ⟨N, U, hU, hlog, hsep⟩ := hP d₂ r hr (by have := min_le_left d₁ d₂; omega)
    have hV := firstCols_orthonormal hr1
    refine ⟨N, fun j => ε • (U j * (firstCols d₁ r)ᵀ), ?_, fun j i => ?_, fun j i hi => ?_,
      fun j k hjk => ?_, fun j k => ?_⟩
    · rwa [max_eq_right h12]
    · exact msv_smul_mul_transpose_le (hU j) hV hε i
    · exact msv_smul_mul_transpose_eq_zero _ _ _ hi
    · rw [frob_smul_mul_transpose_sub hV hε]
      exact mul_le_mul_of_nonneg_left (hUsep (hU j) (hU k) (hsep j k hjk)) hε
    · rw [frob_smul_mul_transpose_sub hV hε]
      nlinarith [hUdiam (hU j) (hU k)]
  · -- `d = d₁`: `M_j = (ε U_j Vᵀ)ᵀ` with `U_j ∈ ℝ^{d₁×r}`
    obtain ⟨N, U, hU, hlog, hsep⟩ := hP d₁ r hr (by have := min_le_right d₁ d₂; omega)
    have hV := firstCols_orthonormal hr2
    have hT : ∀ A B : Matrix (Fin d₁) (Fin d₂) ℝ, frob (Aᵀ - Bᵀ) = frob (A - B) := fun A B => by
      rw [← transpose_sub, frob, frobSq_transpose, frob]
    refine ⟨N, fun j => (ε • (U j * (firstCols d₂ r)ᵀ))ᵀ, ?_, fun j i => ?_, fun j i hi => ?_,
      fun j k hjk => ?_, fun j k => ?_⟩
    · rwa [max_eq_left h21]
    · rw [msv_transpose]; exact msv_smul_mul_transpose_le (hU j) hV hε i
    · rw [msv_transpose]; exact msv_smul_mul_transpose_eq_zero _ _ _ hi
    · simp only
      rw [hT, frob_smul_mul_transpose_sub hV hε]
      exact mul_le_mul_of_nonneg_left (hUsep (hU j) (hU k) (hsep j k hjk)) hε
    · simp only
      rw [hT, frob_smul_mul_transpose_sub hV hε]
      nlinarith [hUdiam (hU j) (hU k)]

end LoraRank
