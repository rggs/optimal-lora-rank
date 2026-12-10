import LoraRank.LinAlg.MinMax
import LoraRank.LinAlg.EckartYoung
import LoraRank.LinAlg.HilbertSchmidt

/-!
# Singular values of a rectangular diagonal matrix

`diagMat a b v` has `v_i` at position `(a i, b i)` (`a, b` injective, `i < k`) and zeros
elsewhere. For `v` nonnegative and antitone,
* `msv_diagMat_le`: `σᵢ(D) ≤ vᵢ` for every `i`;
* `le_msv_diagMat`: `vᵢ ≤ σᵢ(D)` for `i < k`.

Used for the target `Δ̄*` of Theorem B1(iii)'s approximation floor, whose whitened blocks
have singular values exactly `C_ℓ i^{−α_ℓ}`.
-/

open Matrix Finset Module
open scoped InnerProductSpace

namespace LoraRank

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {k : ℕ}

/-- The `m × n` matrix with `v i` at `(a i, b i)` for `i < k`, zero elsewhere. -/
def diagMat (a : Fin k ↪ m) (b : Fin k ↪ n) (v : ℕ → ℝ) : Matrix m n ℝ :=
  Matrix.of fun p q => ∑ i, if p = a i ∧ q = b i then v i else 0

lemma diagMat_mulVec (a : Fin k ↪ m) (b : Fin k ↪ n) (v : ℕ → ℝ) (x : n → ℝ) (p : m) :
    (diagMat a b v *ᵥ x) p = ∑ i, if a i = p then v i * x (b i) else 0 := by
  simp only [mulVec, dotProduct, diagMat, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : a i = p
  · subst h; simp
  · have h' : ¬ (p = a i) := fun e => h e.symm
    simp [h', h]

lemma sum_sq_sum_ite (a : Fin k ↪ m) (c : Fin k → ℝ) :
    ∑ p, (∑ i, if a i = p then c i else 0) ^ 2 = ∑ i, c i ^ 2 := by
  have hg : ∀ j, (∑ i, if a i = a j then c i else 0) = c j := fun j => by
    simp only [a.injective.eq_iff]; simp
  rw [← sum_subset (subset_univ (univ.map a)) fun p _ hp => ?_, sum_map]
  · exact sum_congr rfl fun j _ => by rw [hg j]
  · have : ∀ i, a i ≠ p := fun i h => hp (h ▸ mem_map_of_mem _ (mem_univ i))
    simp [this]

lemma norm_sq_diagMat (a : Fin k ↪ m) (b : Fin k ↪ n) (v : ℕ → ℝ) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin (diagMat a b v) x‖ ^ 2 = ∑ i : Fin k, (v i * x.ofLp (b i)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, diagMat_mulVec]
  exact sum_sq_sum_ite a _

lemma sum_sq_comp_le (b : Fin k ↪ n) (x : EuclideanSpace ℝ n) (S : Finset (Fin k)) :
    ∑ i ∈ S, x.ofLp (b i) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← sum_map S b (fun q => x.ofLp q ^ 2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

lemma basisFun_inner (q : n) (x : EuclideanSpace ℝ n) :
    ⟪EuclideanSpace.basisFun n ℝ q, x⟫_ℝ = x.ofLp q := by
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- `σᵢ(D) ≤ vᵢ` for `v` antitone and nonnegative. -/
theorem msv_diagMat_le (a : Fin k ↪ m) (b : Fin k ↪ n) {v : ℕ → ℝ} (hv : Antitone v)
    (hv0 : ∀ i, 0 ≤ v i) (i : ℕ) : msv (diagMat a b v) i ≤ v i := by
  classical
  let p : n → Prop := fun q => ∀ j : Fin k, (j : ℕ) < i → q ≠ b j
  refine sv_le_of_forall _ (bspan (EuclideanSpace.basisFun n ℝ) p) ?_ (hv0 i) fun x hx => ?_
  · rw [finrank_bspan, finrank_euclideanSpace]
    -- the complement of `p` is the image of `{j < i}`, of size at most `i`
    have hc : (univ.filter fun q => ¬ p q) ⊆ (univ.filter fun j : Fin k => (j : ℕ) < i).map b := by
      intro q hq
      simp only [p, mem_filter, mem_univ, true_and, not_forall, not_not] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      exact mem_map_of_mem _ (by simp [hj])
    have h1 : ((univ.filter fun j : Fin k => (j : ℕ) < i).map b).card ≤ i := by
      rw [card_map]
      refine le_trans ?_ (card_range i).le
      exact card_le_card_of_injOn (fun j : Fin k => (j : ℕ))
        (fun j hj => mem_range.2 (mem_filter.1 hj).2) (fun _ _ _ _ h => Fin.ext h)
    have h2 := card_le_card hc
    have h3 : Fintype.card {q // p q} + (univ.filter fun q => ¬ p q).card = Fintype.card n := by
      rw [Fintype.card_subtype, card_filter_add_card_filter_not, card_univ]
    omega
  · have hz : ∀ j : Fin k, (j : ℕ) < i → x.ofLp (b j) = 0 := fun j hj => by
      have := inner_eq_zero_of_mem_bspan _ hx (k := b j) (fun h => h j hj rfl)
      rwa [basisFun_inner] at this
    have key : ‖Matrix.toEuclideanLin (diagMat a b v) x‖ ^ 2 ≤ (v i * ‖x‖) ^ 2 := by
      rw [norm_sq_diagMat, mul_pow]
      calc ∑ j : Fin k, (v j * x.ofLp (b j)) ^ 2
          ≤ ∑ j : Fin k, v i ^ 2 * x.ofLp (b j) ^ 2 := sum_le_sum fun j _ => by
            rw [mul_pow]
            by_cases hj : (j : ℕ) < i
            · rw [hz j hj]; simp
            · exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (hv0 _) (hv (not_lt.1 hj)) 2) (sq_nonneg _)
        _ = v i ^ 2 * ∑ j ∈ univ, x.ofLp (b j) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ v i ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left (sum_sq_comp_le b x _) (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (hv0 i) (norm_nonneg _))
      two_ne_zero).1 key

/-- `vᵢ ≤ σᵢ(D)` for `i < k`, `v` antitone and nonnegative. -/
theorem le_msv_diagMat (a : Fin k ↪ m) (b : Fin k ↪ n) {v : ℕ → ℝ} (hv : Antitone v)
    (hv0 : ∀ i, 0 ≤ v i) {i : ℕ} (hi : i < k) : v i ≤ msv (diagMat a b v) i := by
  classical
  let p : n → Prop := fun q => ∃ j : Fin k, (j : ℕ) ≤ i ∧ q = b j
  refine le_sv_of_forall _ (bspan (EuclideanSpace.basisFun n ℝ) p) ?_ fun x hx => ?_
  · rw [finrank_bspan, Fintype.card_subtype]
    have : (univ.filter p) = (univ.filter fun j : Fin k => (j : ℕ) ≤ i).map b := by
      ext q; simp only [p, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    rw [this, card_map]
    have : (univ.filter fun j : Fin k => (j : ℕ) ≤ i) =
        (range (i + 1)).attachFin (fun t ht => by have := mem_range.1 ht; omega) := by
      ext j; simp
    rw [this, card_attachFin, card_range]
  · -- coordinates off `b({j ≤ i})` vanish
    have hz : ∀ q, ¬ p q → x.ofLp q = 0 := fun q hq => by
      have := inner_eq_zero_of_mem_bspan _ hx hq
      rwa [basisFun_inner] at this
    have hx2 : ‖x‖ ^ 2 = ∑ j ∈ univ.filter (fun j : Fin k => (j : ℕ) ≤ i), x.ofLp (b j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← sum_map _ b (fun q => x.ofLp q ^ 2)]
      symm
      refine sum_subset (subset_univ _) fun q _ hq => ?_
      have : ¬ p q := by
        rintro ⟨j, hj, rfl⟩
        exact hq (mem_map_of_mem _ (by simp [hj]))
      simp [hz q this]
    have key : (v i * ‖x‖) ^ 2 ≤ ‖Matrix.toEuclideanLin (diagMat a b v) x‖ ^ 2 := by
      rw [norm_sq_diagMat, mul_pow, hx2, Finset.mul_sum]
      calc ∑ j ∈ univ.filter (fun j : Fin k => (j : ℕ) ≤ i), v i ^ 2 * x.ofLp (b j) ^ 2
          ≤ ∑ j ∈ univ.filter (fun j : Fin k => (j : ℕ) ≤ i), (v j * x.ofLp (b j)) ^ 2 :=
            sum_le_sum fun j hj => by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (hv0 _) (hv (mem_filter.1 hj).2) 2) (sq_nonneg _)
        _ ≤ ∑ j : Fin k, (v j * x.ofLp (b j)) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    exact (pow_le_pow_iff_left₀ (mul_nonneg (hv0 i) (norm_nonneg _)) (norm_nonneg _)
      two_ne_zero).1 key

end LoraRank
