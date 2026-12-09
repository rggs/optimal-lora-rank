# Discrepancies between `proofs.md` and the formalization

Each entry gives where it is in the paper, the problem, the evidence, the proposed fix, and its status.
"Statement change" entries need the user's sign-off before the corrected version replaces the paper's.

---

## D1. Theorem B1(ii) closed form is not an exact statement *(statement change; needs sign-off)*

**Location.** `proofs.md`, Part B, "Theorem B1 (ii) (closed form)", the display
`r^E_ℓ = min(m_ℓ, ⌊(C_ℓ²/(τ w_ℓ))^{γ_ℓ}⌋)`, τ = max(β, τ_P).

**Problem.** The text says "up to ties and integer rounding", so as written the statement has no precise content to formalize. Read literally (as an equality with the greedy output), it is false for two reasons:

1. *Rounding.* The greedy threshold level is `τ* = β + μ`, where μ is the density of the rejected item. It is not `τ_P`, the root of the *continuous* budget equation `∑_ℓ w_ℓ (C_ℓ²/(τw_ℓ))^{γ_ℓ} = P`.
2. *Caps.* The budget equation ignores the caps `m_ℓ`. When a cap binds, `τ_P` is not the level at which the capped allocation spends `P`.

**Counterexample to (1).** L = 2, w₁ = w₂ = 1, α₁ = α₂ = 1, C₁² = 1, C₂² = 1.01, β = 0.01, P = 3, m_ℓ ≥ 3. The envelope densities are
(2,1): 1.00, (1,1): 0.99, (2,2): 0.2425, (1,2): 0.24, …
Greedy takes (2,1), (1,1), (2,2) (weight 3) and rejects (1,2), so **r^E = (1, 2)**.
The root τ_P solves τ^{-1/2}(1 + √1.01) = 3, so τ^{-1/2} ≈ 1.4963 and the formula gives ⌊1.4963⌋ = 1, ⌊1.5037⌋ = 1, i.e. **(1, 1)**, which leaves budget 1 unspent.

**Proposed precise statement (to formalize instead).**
- (ii-a) *Threshold count, exact.* For τ > 0, `#{1 ≤ i ≤ m_ℓ : C_ℓ² i^{-2α_ℓ} ≥ τ w_ℓ} = min(m_ℓ, ⌊(C_ℓ²/(τ w_ℓ))^{γ_ℓ}⌋)`.
- (ii-b) *Greedy is a threshold, exact.* r^E_ℓ is sandwiched as in Theorem B1(i).1, with level τ* = β + μ̄ (μ̄ = the envelope greedy's rejected density, 0 if none). With (ii-a), this gives `min(m_ℓ, ⌊(C_ℓ²/(τ'w_ℓ))^{γ_ℓ}⌋) ≤ r^E_ℓ ≤ min(m_ℓ, ⌊(C_ℓ²/(τ* w_ℓ))^{γ_ℓ}⌋)` for every τ' > τ*. With no ties it is the right-hand side.
- (ii-c) *Budget root.* `τ ↦ ∑_ℓ w_ℓ (C_ℓ²/(τw_ℓ))^{γ_ℓ}` is continuous and strictly decreasing on (0, ∞), with limits ∞ at 0⁺ and 0 at ∞, so `τ_P` exists and is unique.
- (ii-d) *Common-α closed form, exact for the continuous relaxation.* At τ = τ_P, `(C_ℓ²/(τ_P w_ℓ))^γ = P·(C_ℓ²/w_ℓ)^γ / ∑_m w_m^{1-γ} C_m^{2γ}`.
- (ii-e) *Rounding error, quantified.* If no cap binds and the budget binds, then `τ* ≤ τ_P`, and `∑_ℓ w_ℓ r^E_ℓ ≥ P − max_ℓ w_ℓ`.

  *Status of (ii-e):* the second inequality is immediate from the stop rule. The first is to be checked: if some layer's count exceeded its continuous allocation at τ_P, the greedy would have overspent.

This keeps all of the paper's content and makes "up to rounding" precise. **Awaiting sign-off before Phase 2's B1(ii).**

---

## D2. Proposition B4, Step 3: intermediate rounding is slightly off *(no statement change)*

**Location.** "Kept directions (i ≤ r̂_ℓ)": "s_{ℓ,i}² ≥ 0.30φ. The term contributes φ ≤ 3.3·min(s_{ℓ,i}², φ)."

**Problem.** From `s² ≥ 0.30φ` one only gets `φ ≤ (1/0.30)·min = 3.33…·min`, not `3.3·min`.

**Fix.** Use the unrounded constant. With η ≤ √(27/256)·√φ (√(27/256) = 0.32476…), `s² ≥ (2/3)(1 − √(27/256))² φ = 0.30397…φ`, so `φ ≤ 3.2898…·min(s², φ) ≤ 3.3·min`. The paper's conclusion (`≤ 4·min`) is unaffected. The Lean proof uses exact algebraic bounds, not decimals.

---

## D3. Theorem A(ii), Step 5: Fano citation *(citation only)*

**Location.** "Fano's inequality (Tsybakov 2009, Thm. 2.5) gives inf max P_j(‖M̂ − M_j‖_F ≥ s) ≥ 1 − (max KL + log 2)/log N."

**Problem.** Tsybakov's Thm 2.5 has a different form: it assumes the average KL is at most α·log M with α < 1/8, and concludes a bound of √M/(1+√M)·(1 − 2α − √(2α/log M)). The displayed bound is the classical Fano inequality combined with `I(J; data) ≤ max_{j,k} KL(P_j‖P_k)`. It holds for the *average* error under the uniform prior, and hence for the max. A standard source is Wainwright, *High-Dimensional Statistics* (2019), §15.3 (Fano's method); that reference is to be verified.

**Fix.** The `FanoInequality` hypothesis (Phase 4) is stated in the average-error form and cited accordingly. The average form is also exactly what Theorem B1(iii)'s product-prior argument needs.

---

## D4. Theorem A(ii), Step 6: `c′ = 8/c₁ ≥ 1` silently assumes `c₁ ≤ 8` *(no statement change)*

**Location.** "...using σ²dρ′/n = (c′)^{1/(2α)}C^{1/α}(σ²d/n)^{1−1/(2α)} and c′ ≥ 1."

**Problem.** Lemma 3 does not bound c₁ above.

**Fix.** This is a WLOG: Lemma 3 stays true when c₁ is replaced by min(c₁, 8), because N ≥ exp(c₁rm) ≥ exp(min(c₁, 8)·rm). The formal proof performs this replacement. The constants c, c′, d₀ in Theorem A(ii) are existential, so the statement is unchanged.

---

## D5. Location of the source document *(housekeeping)*

The task refers to `paper/proofs.md`. The file is `proofs.md` at the repository root (`optimal_lora_rank/proofs.md`). The blueprint cites it by section name.

---

## Clarifications (not errors; they affect how statements are written in Lean)

- **C1. Uniformity in Δ\* (Lemma B.2, B1(iii) upper bound).** B1(iii)'s upper bound puts `sup_{Δ*∈𝒜}` *inside* the probability. This needs the good event of Lemma B.2 to depend only on (X, E), not on Δ\*. The proof does give that (the event bounds `φ = sup_{V∈𝒯(2r)} ⟨H, V⟩` and Lemma 0's event), but the paper's statement of Lemma B.2 ("with probability at least 1 − δ") doesn't say it. The Lean statement will name the event explicitly as a function of (X, E).
- **C2. Square roots.** Wherever the paper writes Σ^{1/2}, the Lean statements take any R with R Rᵀ = Σ (R invertible when needed). The singular values of Δ R don't depend on that choice, because (ΔR)(ΔR)ᵀ = ΔΣΔᵀ. The paper's Σ^{1/2} is the special case R = `CFC.sqrt Σ`.
- **C3. Indexing.** The paper indexes singular values from 1. Mathlib's `singularValues` is 0-indexed, so the paper's σᵢ is Lean's `σ (i-1)`, and T(r) = ∑_{i>r} σᵢ² becomes ∑_{i ≥ r} σ i ^ 2 in Lean.
