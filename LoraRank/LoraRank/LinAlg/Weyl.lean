import LoraRank.LinAlg.MinMax

/-!
# Weyl's inequalities for singular values

* `sv_add_le` (Weyl): `σ_{i+j}(S + T) ≤ σᵢ(S) + σⱼ(T)` (0-indexed).
* `abs_sv_add_sub_le` (Weyl perturbation bound): `|σᵢ(S + T) − σᵢ(S)| ≤ ‖T‖_op = σ₀(T)`.
* `sv_zero_eq_opNorm`: `σ₀(T)` is the operator norm.
-/

open Module InnerProductSpace LinearMap
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace LoraRank

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Weyl's inequality** for singular values: `σ_{i+j}(S + T) ≤ σᵢ(S) + σⱼ(T)`. -/
theorem sv_add_le (S T : E →ₗ[ℝ] F) (i j : ℕ) :
    sv (S + T) (i + j) ≤ sv S i + sv T j := by
  obtain ⟨V, hV, hS⟩ := exists_tail S i
  obtain ⟨W, hW, hT⟩ := exists_tail T j
  refine sv_le_of_forall (S + T) (V ⊓ W) (finrank_inf_add_ge V W hV hW)
    (add_nonneg (sv_nonneg S i) (sv_nonneg T j)) fun x hx => ?_
  calc ‖(S + T) x‖ = ‖S x + T x‖ := rfl
    _ ≤ ‖S x‖ + ‖T x‖ := norm_add_le _ _
    _ ≤ sv S i * ‖x‖ + sv T j * ‖x‖ := add_le_add (hS x hx.1) (hT x hx.2)
    _ = (sv S i + sv T j) * ‖x‖ := by ring

/-- `σᵢ(−T) = σᵢ(T)`. -/
theorem sv_neg (T : E →ₗ[ℝ] F) (i : ℕ) : sv (-T) i = sv T i :=
  sv_eq_of_norm_eq (-T) T (fun x => by simp) i

/-- **Weyl's perturbation bound**: `|σᵢ(S + T) − σᵢ(S)| ≤ σ₀(T) = ‖T‖_op`. -/
theorem abs_sv_add_sub_le (S T : E →ₗ[ℝ] F) (i : ℕ) :
    |sv (S + T) i - sv S i| ≤ sv T 0 := by
  have h1 : sv (S + T) i ≤ sv S i + sv T 0 := by simpa using sv_add_le S T i 0
  have h2 : sv S i ≤ sv (S + T) i + sv T 0 := by
    have := sv_add_le (S + T) (-T) i 0
    rw [sv_neg] at this
    simpa using this
  rw [abs_le]
  constructor <;> linarith

/-- `σ₀(T)` is the operator norm of `T`. -/
theorem sv_zero_eq_opNorm (T : E →ₗ[ℝ] F) : sv T 0 = ‖LinearMap.toContinuousLinearMap T‖ := by
  apply le_antisymm
  · by_cases h : 0 < finrank ℝ E
    · obtain ⟨V, hV, hT⟩ := exists_head T h
      obtain ⟨x, hxV, hx0⟩ := (Submodule.ne_bot_iff V).1 (fun hb => by
        rw [hb, finrank_bot] at hV; omega)
      have h1 := hT x hxV
      have h2 : ‖T x‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ * ‖x‖ :=
        (LinearMap.toContinuousLinearMap T).le_opNorm x
      exact le_of_mul_le_mul_right (h1.trans h2) (norm_pos_iff.2 hx0)
    · rw [sv_of_le T (by omega)]; exact norm_nonneg _
  · exact ContinuousLinearMap.opNorm_le_bound _ (sv_nonneg T 0) fun x =>
      norm_apply_le_sv_zero T x

end LoraRank
