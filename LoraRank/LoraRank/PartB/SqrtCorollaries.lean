import LoraRank.LinAlg.Sqrt
import LoraRank.PartB.LemmaB1
import LoraRank.PartB.PilotRule

/-!
# Corollaries with `R = Σ^{1/2}` (C2)

The main statements take any `R` with `R Rᵀ = Σ`. These corollaries specialize them to the
paper's `R = Σ^{1/2}` (`CFC.sqrt`), so the statements visibly match `proofs.md`:

* `lemma1_sqrt`: `min_{rank Δ ≤ r} ‖Δ − Δ*‖_Σ² = ∑_{i>r} σᵢ(Δ* Σ^{1/2})²`;
* `lemmaB1_sqrt`: the same blockwise, with `M*_ℓ = Δ*_ℓ Σ_ℓ^{1/2}`;
* `pilot_spectrum_sandwich_sqrt` (B4, Step 2) with `M*_ℓ = Δ*_ℓ Σ_ℓ^{1/2}`,
  `M̂_ℓ = Δ̂_ℓ Σ̂_ℓ^{1/2}`, `G_ℓ = Σ_ℓ^{-1/2} Σ̂_ℓ^{1/2}` and `η_ℓ = ‖(Δ̂_ℓ − Δ*_ℓ) Σ̂_ℓ^{1/2}‖_op`;
* `B4_item1_sqrt`: Proposition B4, item 1, in the paper's notation.
-/

open scoped MatrixOrder Matrix
open Finset

namespace LoraRank

section Single

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Lemma 1 with `Σ^{1/2}`.** For `Σ ≻ 0`,
`min_{rank Δ ≤ r} ‖Δ − Δ*‖_Σ² = ∑_{i>r} σᵢ(Δ* Σ^{1/2})²`. -/
theorem lemma1_sqrt (Δs : Matrix m n ℝ) {S : Matrix n n ℝ} (hS : S.PosDef) (r : ℕ) :
    IsLeast {x | ∃ Δ : Matrix m n ℝ, Δ.rank ≤ r ∧ x = wSq (Δ - Δs) S}
      (mtailSq (Δs * CFC.sqrt S) r) :=
  lemma1 Δs (sqrt_mul_transpose_sqrt hS.posSemidef) (isUnit_det_sqrt hS) r

/-- **Proposition B4, Step 2, with `Σ^{1/2}`.** If `Σ, Σ̂ ≻ 0` and
`Σ^{-1/2} Σ̂ Σ^{-1/2}` has eigenvalues in `[1/2, 3/2]` (as quadratic-form bounds), then with
`s_i = σᵢ(Δ* Σ^{1/2})`, `ŝ_i = σᵢ(Δ̂ Σ̂^{1/2})` and `η = ‖(Δ̂ − Δ*) Σ̂^{1/2}‖_op`:
`s_i/√2 − η ≤ ŝ_i ≤ √(3/2) s_i + η`. -/
theorem pilot_spectrum_sandwich_sqrt (Δs Δh : Matrix m n ℝ) {S Sh : Matrix n n ℝ}
    (hS : S.PosDef) (hSh : Sh.PosDef)
    (hW : ∀ x : n → ℝ, 1 / 2 * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (((CFC.sqrt S)⁻¹ * Sh * (CFC.sqrt S)⁻¹) *ᵥ x) ∧
      x ⬝ᵥ (((CFC.sqrt S)⁻¹ * Sh * (CFC.sqrt S)⁻¹) *ᵥ x) ≤ 3 / 2 * (x ⬝ᵥ x)) (i : ℕ) :
    1 / √2 * msv (Δs * CFC.sqrt S) i - msv ((Δh - Δs) * CFC.sqrt Sh) 0 ≤
        msv (Δh * CFC.sqrt Sh) i ∧
      msv (Δh * CFC.sqrt Sh) i ≤
        √(3 / 2) * msv (Δs * CFC.sqrt S) i + msv ((Δh - Δs) * CFC.sqrt Sh) 0 := by
  set R := CFC.sqrt S
  set Rh := CFC.sqrt Sh
  have hR := isUnit_det_sqrt hS
  set G := R⁻¹ * Rh
  have hdecomp : Δs * R * G + (Δh - Δs) * Rh = Δh * Rh := by
    simp only [G, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R, Matrix.mul_nonsing_inv R hR, Matrix.one_mul, Matrix.sub_mul]
    abel
  have hRt : Rᵀ = R := transpose_sqrt S
  have hRht : Rhᵀ = Rh := transpose_sqrt Sh
  have hRR : Rh * Rh = Sh := by
    have := sqrt_mul_transpose_sqrt hSh.posSemidef
    change Rh * Rhᵀ = Sh at this
    rwa [hRht] at this
  have hGG : G * Gᵀ = R⁻¹ * Sh * R⁻¹ := by
    simp only [G, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hRt, hRht]
    rw [← hRR]
    simp only [Matrix.mul_assoc]
  have h := pilot_spectrum_sandwich (Δs * R) G ((Δh - Δs) * Rh) (by rw [hGG]; exact hW) i
  rwa [hdecomp] at h

end Single

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : Type*} [Fintype m] [DecidableEq m]
  {n : ι → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]

/-- **Lemma B.1 with `Σ_ℓ^{1/2}`.** For `Σ = diag(Σ_ℓ)` with every `Σ_ℓ ≻ 0`,
`min_{Δ ∈ 𝓜(r)} ‖Δ − Δ*‖_Σ² = ∑_ℓ ∑_{i>r_ℓ} σᵢ(Δ*_ℓ Σ_ℓ^{1/2})²`. -/
theorem lemmaB1_sqrt (Δs : Matrix m (Σ ℓ, n ℓ) ℝ) {S : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hS : ∀ ℓ, (S ℓ).PosDef) (r : ι → ℕ) :
    IsLeast {x | ∃ Δ : Matrix m (Σ ℓ, n ℓ) ℝ, (∀ ℓ, (blk Δ ℓ).rank ≤ r ℓ) ∧
        x = wSq (Δ - Δs) (Matrix.blockDiagonal' S)}
      (∑ ℓ, mtailSq (blk Δs ℓ * CFC.sqrt (S ℓ)) (r ℓ)) :=
  lemmaB1 Δs (fun ℓ => sqrt_mul_transpose_sqrt (hS ℓ).posSemidef)
    (fun ℓ => isUnit_det_sqrt (hS ℓ)) r

end Blocks

section Pilot

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Fintype k] [DecidableEq k]
  {n : ι → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]

/-- **Proposition B4, item 1, in the paper's notation.** Energies `e_{ℓ,i} = σᵢ(Δ*_ℓ Σ_ℓ^{1/2})²`;
pilot values `ŝ_{ℓ,i} = σᵢ(Δ̂_ℓ Σ̂_ℓ^{1/2})`. If `Σ_ℓ^{-1/2} Σ̂_ℓ Σ_ℓ^{-1/2} ∈ [1/2, 3/2]` and
`η_ℓ² ≤ (27/256) βw_ℓ` with `η_ℓ = ‖(Δ̂_ℓ − Δ*_ℓ) Σ̂_ℓ^{1/2}‖_op`, then
`r̂_ℓ = #{i : ŝ_{ℓ,i}² ≥ βw_ℓ}` satisfies `F(r̂) ≤ 4 F(r)` for every admissible `r`. -/
theorem B4_item1_sqrt (A : AllocProblem ι) (hβ : 0 < A.β) (Δs Δh : ∀ ℓ, Matrix k (n ℓ) ℝ)
    {S Sh : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hS : ∀ ℓ, (S ℓ).PosDef) (hSh : ∀ ℓ, (Sh ℓ).PosDef)
    (he : ∀ ℓ i, A.e ℓ i = msv (Δs ℓ * CFC.sqrt (S ℓ)) i ^ 2)
    (hW : ∀ ℓ, ∀ x : n ℓ → ℝ, 1 / 2 * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (((CFC.sqrt (S ℓ))⁻¹ * Sh ℓ * (CFC.sqrt (S ℓ))⁻¹) *ᵥ x) ∧
      x ⬝ᵥ (((CFC.sqrt (S ℓ))⁻¹ * Sh ℓ * (CFC.sqrt (S ℓ))⁻¹) *ᵥ x) ≤ 3 / 2 * (x ⬝ᵥ x))
    (hη : ∀ ℓ, msv ((Δh ℓ - Δs ℓ) * CFC.sqrt (Sh ℓ)) 0 ^ 2 ≤ 27 / 256 * (A.β * A.w ℓ)) :
    let rhat := fun ℓ => ((range (A.m ℓ)).filter fun i =>
      A.β * A.w ℓ ≤ msv (Δh ℓ * CFC.sqrt (Sh ℓ)) i ^ 2).card
    A.Feasible rhat ∧ ∀ r, A.Feasible r → A.F rhat ≤ 4 * A.F r :=
  B4_item1 A (fun ℓ i => msv (Δs ℓ * CFC.sqrt (S ℓ)) i)
    (fun ℓ i => msv (Δh ℓ * CFC.sqrt (Sh ℓ)) i)
    (fun ℓ => msv ((Δh ℓ - Δs ℓ) * CFC.sqrt (Sh ℓ)) 0) hβ he (fun _ i => sv_nonneg _ i)
    (fun _ i => sv_nonneg _ i) (fun _ => sv_antitone _) (fun _ => sv_nonneg _ 0) hη
    (fun ℓ i => pilot_spectrum_sandwich_sqrt (Δs ℓ) (Δh ℓ) (hS ℓ) (hSh ℓ) (hW ℓ) i)

end Pilot

end LoraRank
