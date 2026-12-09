# Discrepancies between `proofs.md` and the formalization

Each entry gives where it is in the paper, the problem, the evidence, the proposed fix, and its status.
"Statement change" entries need the user's sign-off before the corrected version replaces the paper's.

---

## D1. Theorem B1(ii) closed form is not an exact statement *(resolved: paper corrected)*

**Location.** `proofs.md`, Part B, "Theorem B1 (ii) (closed form)".

**Problem (original).** The old statement `r^E_ℓ = min(m_ℓ, ⌊(C_ℓ²/(τ w_ℓ))^{γ_ℓ}⌋)` with
τ = max(β, τ_P), "up to ties and integer rounding", is false when read literally. Counterexample:
L = 2, w = 1, α = 1, C₁² = 1, C₂² = 1.01, β = 0.01, P = 3. Greedy gives (1, 2); the formula gives (1, 1).

**Resolution (user, 2026-12-09).** `proofs.md` now states B1(ii) as items 1–4, with the capped
g(τ) = ∑_ℓ w_ℓ min(m_ℓ, (C_ℓ²/(τw_ℓ))^{γ_ℓ}), τ_P = inf{τ > 0 : g(τ) ≤ P}, τ̄ = max(β, τ_P):
1. r^E_ℓ = ρ_ℓ(τ\*) up to ties at τ\*;
2. β ≤ τ\* ≤ τ̄;
3. r^E_ℓ ≥ ρ_ℓ(τ̄) for every ℓ;
4. ∑_ℓ w_ℓ(r^E_ℓ − ρ_ℓ(τ̄)) < ∑_ℓ w_ℓ, and the gap is 0 when τ_P ≤ β.
This version is the one to formalize. The user's (a)/(b)/(c) are items 1/3/4.

**Reconciliation with the earlier proposal (ii-a … ii-e).**
- ii-a (exact count identity) is the counting step of the proof of item 1. Formalized as a lemma.
- ii-b is item 1.
- ii-c used the *uncapped* g. That is wrong when a cap binds, so the capped g with an infimum
  replaces it. The capped g is not strictly decreasing (it is constant at full capacity for
  small τ), which is why τ_P is defined by inf.
- ii-d is the common-α display after item 4. It is unchanged.
- ii-e's "τ\* ≤ τ_P" becomes item 2, now with τ̄ and caps. Its other half, |r^E|_w > P − w_rej
  when an item is rejected, is not in the paper. It is proved anyway as
  `AllocProblem.lt_cost_rG_add_w_rej`, a complement to item 4.

See D6 for a remaining tie issue in items 3–4.

---

## D2. Proposition B4, Step 3: intermediate rounding is slightly off *(accepted; paper now says 3.29)*

**Location.** "Kept directions (i ≤ r̂_ℓ)": "s_{ℓ,i}² ≥ 0.30φ. The term contributes φ ≤ 3.3·min(s_{ℓ,i}², φ)."

**Problem.** From `s² ≥ 0.30φ` one only gets `φ ≤ (1/0.30)·min = 3.33…·min`, not `3.3·min`.

**Fix.** Use the unrounded constant. With η ≤ √(27/256)·√φ (√(27/256) = 0.32476…), `s² ≥ (2/3)(1 − √(27/256))² φ = 0.30397…φ`, so `φ ≤ 3.2898…·min(s², φ) ≤ 3.3·min`. The paper's conclusion (`≤ 4·min`) is unaffected. The Lean proof uses exact algebraic bounds, not decimals.

---

## D3. Theorem A(ii), Step 5: Fano citation *(accepted: cite Wainwright 2019 Ch. 15 / Yu 1997; formalize the standard form)*

**Location.** "Fano's inequality (Tsybakov 2009, Thm. 2.5) gives inf max P_j(‖M̂ − M_j‖_F ≥ s) ≥ 1 − (max KL + log 2)/log N."

**Problem.** Tsybakov's Thm 2.5 has a different form: it assumes the average KL is at most α·log M with α < 1/8, and concludes a bound of √M/(1+√M)·(1 − 2α − √(2α/log M)). The displayed bound is the classical Fano inequality combined with `I(J; data) ≤ max_{j,k} KL(P_j‖P_k)`. It holds for the *average* error under the uniform prior, and hence for the max. A standard source is Wainwright, *High-Dimensional Statistics* (2019), §15.3 (Fano's method); that reference is to be verified.

**Fix.** The `FanoInequality` hypothesis (Phase 4) is stated in the average-error form and cited accordingly. The average form is also exactly what Theorem B1(iii)'s product-prior argument needs.

---

## D4. Theorem A(ii), Step 6: `c′ = 8/c₁ ≥ 1` silently assumes `c₁ ≤ 8` *(accepted: "WLOG c₁ ≤ 8" goes in the packing hypothesis)*

**Location.** "...using σ²dρ′/n = (c′)^{1/(2α)}C^{1/α}(σ²d/n)^{1−1/(2α)} and c′ ≥ 1."

**Problem.** Lemma 3 does not bound c₁ above.

**Fix.** This is a WLOG: Lemma 3 stays true when c₁ is replaced by min(c₁, 8), because N ≥ exp(c₁rm) ≥ exp(min(c₁, 8)·rm). The formal proof performs this replacement. The constants c, c′, d₀ in Theorem A(ii) are existential, so the statement is unchanged.

---

## D5. Location of the source document *(housekeeping)*

The task refers to `paper/proofs.md`. The file is `proofs.md` at the repository root (`optimal_lora_rank/proofs.md`). The blueprint cites it by section name.

---

## D6. Theorem B1(ii), items 3–4: a tie at the noise floor *(statement change; needs sign-off)*

**Location.** `proofs.md`, Theorem B1(ii), items 3 and 4 and the proof of item 3 ("Every item
with density at least τ̄ is taken, by the argument for item 2").

**Problem.** Greedy lists only items with ρ > 0, i.e. C_ℓ²i^{−2α_ℓ} > βw_ℓ (strict). ρ_ℓ(τ)
counts C_ℓ²i^{−2α_ℓ} ≥ τw_ℓ (non-strict, via ⌊·⌋). When τ̄ = β, an envelope direction that sits
*exactly* at the noise floor is counted by ρ_ℓ(β), but greedy never lists it. If τ̄ > β there is
no issue, since every counted item then has positive value.

**Counterexample.** L = 1, w = 1, m = 2, α = 1, C² = β = 1, P = 10. Then g ≤ 2 ≤ P, so τ_P = 0
and τ̄ = β = 1. Envelope densities are 1 − 1 = 0 and 1/4 − 1 < 0, so greedy takes nothing:
r^E = 0. But ρ(τ̄) = min(2, ⌊1^{1/2}⌋) = 1. Item 3 (r^E ≥ ρ(τ̄)) fails, and item 4's "gap is 0"
fails (the gap is −1). Items 1 and 2 are unaffected:
item 1 is already "up to ties at τ\*", and τ\* = β here.

**Proposed fix (recommended: option a).**
- (a) Add to items 3–4 the genericity condition "no envelope direction sits exactly at the
  noise floor": C_ℓ²i^{−2α_ℓ} ≠ βw_ℓ for all ℓ and 1 ≤ i ≤ m_ℓ. This excludes only a
  measure-zero set of (C, β).
- (b) Keep items 3–4 unconditional when τ_P > β. When τ_P ≤ β, state them with the strict count
  #{i : C_ℓ²i^{−2α_ℓ} > βw_ℓ} in place of ρ_ℓ(β).
- (c) Let greedy also list zero-value items (ρ ≥ 0). This changes B1(i)'s algorithm, so it is
  not recommended.

**Minor (same items, no sign-off needed unless you object).** Item 4's strict inequality needs
L ≥ 1, since with no layers both sides are 0. "g(τ_P) = P whenever τ_P > 0" needs P > 0, since
for P ≤ 0 the set {g ≤ P} can be empty. The Lean statements assume L ≥ 1 and P > 0.

---

## Clarifications (not errors; they affect how statements are written in Lean)

- **C1. Uniformity in Δ\* (Lemma B.2, B1(iii) upper bound).** B1(iii)'s upper bound puts `sup_{Δ*∈𝒜}` *inside* the probability. This needs the good event of Lemma B.2 to depend only on (X, E), not on Δ\*. The proof does give that (the event bounds `φ = sup_{V∈𝒯(2r)} ⟨H, V⟩` and Lemma 0's event), but the paper's statement of Lemma B.2 ("with probability at least 1 − δ") doesn't say it. The Lean statement will name the event explicitly as a function of (X, E).
- **C2. Square roots** *(accepted; each affected theorem also gets a corollary for R = Σ^{1/2}, i.e. `CFC.sqrt Σ`)*. Wherever the paper writes Σ^{1/2}, the Lean statements take any R with R Rᵀ = Σ (R invertible when needed). The singular values of Δ R don't depend on that choice, because (ΔR)(ΔR)ᵀ = ΔΣΔᵀ. The paper's Σ^{1/2} is the special case R = `CFC.sqrt Σ`.
- **C3. Indexing.** The paper indexes singular values from 1. Mathlib's `singularValues` is 0-indexed, so the paper's σᵢ is Lean's `σ (i-1)`, and T(r) = ∑_{i>r} σᵢ² becomes ∑_{i ≥ r} σ i ^ 2 in Lean.
