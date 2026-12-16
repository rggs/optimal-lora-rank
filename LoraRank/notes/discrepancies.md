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

## D6. Theorem B1(ii), items 3–4: a tie at the noise floor *(resolved: count ρ̃)*

**Problem.** Greedy lists only items with C_ℓ²i^{−2α_ℓ} > βw_ℓ (strict). ρ_ℓ(τ) counts
C_ℓ²i^{−2α_ℓ} ≥ τw_ℓ. So when τ̄ = β, a direction exactly at the floor is counted but never taken.
Counterexample: L = 1, w = 1, m = 2, α = 1, C² = β = 1, P = 10. Then r^E = 0 but ρ(τ̄) = 1.

**First resolution (user, 2026-12-09), superseded.** Use the strict count ρ⁺(τ̄) in items 3–4.
That fixes the tie but breaks the strict "<" of item 4 (D7).

**Final resolution (user, 2026-12-09; proofs.md updated).** Items 3–4 use
ρ̃_ℓ = min(m_ℓ, #{i : C_ℓ²i^{−2α_ℓ} ≥ τ_P w_ℓ and C_ℓ²i^{−2α_ℓ} > βw_ℓ}) (`Envelope.rhoTilde`).
- ρ̃ = ρ(τ_P) when τ_P > β (`rhoTilde_of_lt`) and ρ̃ = ρ⁺(β) when τ_P ≤ β (`rhoTilde_of_le`).
- Item 3: r^E_ℓ ≥ ρ̃_ℓ (`B1ii_item3`).
- Item 4: ∑_ℓ w_ℓ(r^E_ℓ − ρ̃_ℓ) < ∑_ℓ w_ℓ, and r^E = ρ̃ when τ_P ≤ β (`B1ii_item4`, assuming
  L ≥ 1 and P > 0).
- The D6 counterexample: τ_P = 0, energies 1, 1/4; none is > β = 1, so ρ̃ = 0 = r^E.
- The D7 counterexample: τ_P = 1/4 > β = 0.1, energies 1, 1/4, 1/9, …; two are ≥ 1/4 and > 0.1,
  so ρ̃ = 2 = r^E and the gap is 0 < 1.

---

## D7. Theorem B1(ii), item 4 with ρ⁺: the strict "<" fails *(resolved by ρ̃, see D6)*

**Problem.** With ρ⁺(τ̄), item 4's "∑_ℓ w_ℓ(r^E_ℓ − ρ⁺_ℓ(τ̄)) < ∑_ℓ w_ℓ" can hold with equality.
The step "⌈x⌉ − 1 ≥ x − 1" is tight when x is an integer.

**Counterexample.** L = 1, w = 1, m = 10, α = 1, C² = 1, β = 0.1, P = 2. Then g(τ) = τ^{−1/2},
τ_P = 1/4 > β and x(τ_P) = 2. Greedy takes directions 1 and 2, so r^E = 2, but
ρ⁺(τ̄) = ⌈2⌉ − 1 = 1: the gap is 1 = ∑w.

**Resolution.** ρ̃ uses the floor count ρ(τ_P) when τ_P > β, which keeps "<" (⌊x⌋ > x − 1). The
ρ⁺ forms stay in Lean as helpers (`B1ii_item3_rhoPlus`, `B1ii_item4_rhoPlus`, with "≤").

---

## D8. Theorem B1(ii), item 1: "r^E_ℓ = ρ_ℓ(τ\*) up to ties" is off by one in the rejected layer *(resolved: user rewording, 2026-12-09)*

**Problem.** The rejected item's density *defines* τ\*, so it always sits exactly at τ\*.
ρ_ℓ(τ\*) counts it, but greedy does not take it. So even with no other ties, r^E_ℓ = ρ_ℓ(τ\*) − 1
in the rejected layer. Example (the D1 instance): r^E = (1, 2), ρ(τ\*) = (2, 2), ρ⁺(τ\*) = (1, 2).

**What is proved.** `B1ii_item1` proves the sandwich ρ⁺_ℓ(τ\*) ≤ r^E_ℓ ≤ ρ_ℓ(τ\*), which is
B1(i) item 1 restated. `B1ii_item1_noTies` proves r^E_ℓ = ρ⁺_ℓ(τ\*) when no *taken* item sits at
τ\*.

**Proposed wording.** "ρ⁺_ℓ(τ\*) ≤ r^E_ℓ ≤ ρ_ℓ(τ\*). With no taken direction exactly at τ\*,
r^E_ℓ = ρ⁺_ℓ(τ\*)." No change to the theorem's content.

**Resolution.** Item 1 is now ρ⁺_ℓ(τ\*) ≤ r^E_ℓ ≤ ρ_ℓ(τ\*), with equality when no envelope direction sits at τ\* (`B1ii_item1_eq`). Note: when greedy rejects an item, that item sits at τ\*, so in the rejected layer the equality condition never holds; `B1ii_item1_noTies` (no *taken* direction at τ\*) is the sharper exact form.

---

## H1–H4. Deviations of the hypotheses from their sources *(Phase 3; recorded as requested)*

Each hypothesis in `LoraRank/Hypotheses.lean` quotes its source verbatim. Deviations:

**H1 `SampleCovBound` (Vershynin, *HDP* 1st ed., Thm 4.6.1).** Stated in the source's generality,
with the absolute constant `C` quantified existentially. Formalization choices, each equivalent
to the source's notion: rows are `fun j => A ω i j`, and `⟨Aᵢ, x⟩ = (A *ᵥ x) i`; "isotropic" is
`E⟨Aᵢ,x⟩² = ‖x‖²` for all `x` (⟺ `E AᵢAᵢᵀ = I`); "`‖Aᵢ‖_ψ₂ ≤ K`" is `E exp(⟨Aᵢ,x⟩²/K²) ≤ 2` for
unit `x` (⟺ (2.13), whose infimum is attained by monotone convergence); the conclusion is asked
for every `K > 0` bounding all `‖Aᵢ‖_ψ₂` (⟺ the source's `K = maxᵢ ‖Aᵢ‖_ψ₂`, by monotonicity in
`K`); independence is `iIndepFun` of the rows. *Note for later:* the paper's proof of Lemma 0
quotes the theorem in the form `‖(1/n)∑wᵢwᵢᵀ − I‖ ≤ C′K²(√((d₁+t)/n) + (d₁+t)/n)` w.p.
`1 − 2e^{−t}`, which is (4.22) of the same theorem with `t ↦ √t` and a changed constant; that
step will be checked when Lemma 0 is derived (not started, per the Phase 3 scope).
*Update (Lemma 0 derived, `Prob/Lemma0.lean`).* Lemma 0 is proved from H1 in its singular-value
form (4.22 of the source is not needed): with `t = √log(2/δ)` the source gives
`√n − CK²(√d₁ + t) ≤ s_min(W) ≤ s_max(W) ≤ √n + CK²(√d₁ + t)` w.p. `1 − δ`, and
`n ≥ 100C²K⁴(d₁ + log(1/δ))` makes `CK²(√d₁ + t) ≤ √n/5`, hence `s²/n ∈ [16/25, 36/25] ⊂ [1/2, 3/2]`.
So `c_K = lemma0Const · K⁴` with the absolute `lemma0Const = 100C²`, as the paper says ("depending
only on K"). Two trivial extra assumptions: `d₁ ≥ 1` and `δ ≤ 1`.
*Correction (final review).* As first stated, H1 allowed an empty column index (`n = 0`). There
`sₙ(A)` is `sv0 A (0 − 1) = sv0 A 0 = 0` by natural subtraction, so the lower bound demands
`√m − CK²t ≤ 0`, which fails for `m ≥ 1` and small `K`: the hypothesis was refutable
(`final_review/SampleCovBound_is_false.lean`), and every theorem assuming it was vacuous. H1 now
requires `[Nonempty n]`, as the source does implicitly (sub-gaussian vectors in `ℝⁿ`, `S^{n−1}`,
`sₙ(A)`). The only use, `lemma0`, already assumes `d₁ ≥ 1` and supplies the instance from it, so no
other statement changes.

**H2 `GaussianOpNormBound` (Gordon + Gaussian concentration).** The paper needs
`P{‖G‖ > √d₁ + √d₂ + t} ≤ e^{−t²/2}` (Lemma 2 Step 2 with `t = √(2 log(1/δ))`). Vershynin 2010
Cor. 5.35 states the *two-sided* bound with probability `1 − 2e^{−t²/2}`; using it verbatim would
turn `log(1/δ)` into `log(2/δ)` in `D_δ`. HDP Cor. 7.3.3 has an unspecified constant `c`. The
hypothesis therefore states the **upper tail only**, which is what Cor. 5.35's own proof gives
(Thm 5.32 for `E s_max` + Prop 5.34 for the 1-Lipschitz `s_max`) and what Davidson–Szarek
(2001, Thm II.13) state; all three are quoted. No change to the paper's statement.

**H3 `LowRankNet` (Candès–Plan 2011, Lemma 3.1).** Two strengthenings, as requested:
(a) the net lies **inside** `S_r` (rank `≤ r`, unit Frobenius norm); the source asserts only an
`ε`-net. It holds with the same size: in the source's proof take the nets of `O_{n,r}` and of the
diagonal factor as *maximal separated subsets* of those sets; the volumetric bound
`(1 + 6/ε)^{dim} ≤ (9/ε)^{dim}` (for `ε ≤ 3`) applies to them, and `ŪΣ̄V̄ᵀ` with orthonormal
`Ū, V̄` and unit `Σ̄` is in `S_r`. (b) `ε ∈ (0, 1]` (implicit in the source). Snapping an arbitrary
net into `S_r` would double `ε` and break Lemma B.2's count `log|𝒩| ≤ 24|r|_w` (hence `c₂ = 3072`),
so (a) is used as stated.

*Update (discharged).* `lowRankNet_holds` proves H3's statement (net inside `S_r`, `ε ∈ (0,1]`,
size `(9/ε)^{(m+n+1)r}`). The proof uses two factors instead of the source's three: `X = WVᵀ` with
`V` the top-`r` right singular vectors (`VᵀV = I`, `XVVᵀ = X`) and `W = XV`, `‖W‖_F = 1`. It
takes an `ε/2`-net of the Frobenius sphere for `W` and an `ε/2`-net **in operator norm** of
`{V : VᵀV = I}` (inside the operator-norm unit ball), giving `(1 + 4/ε)^{(m+n)r} ≤ (9/ε)^{(m+n+1)r}`.
The volumetric count (`card_le_of_separated`) holds for any norm on a finite-dimensional space
(Haar-measure scaling of balls), and the `V`-net lives in `EuclideanSpace ℝ r →L[ℝ] EuclideanSpace ℝ n`
with its operator norm.

**H4 `GaussianMaxBound`.** No single cited statement has this form; it is the union bound plus
the Gaussian Chernoff bound. It is **discharged** (`gaussianMaxBound_holds`, from Mathlib's
`mgf_gaussianReal` and `HasSubgaussianMGF.measure_ge_le`), so no theorem depends on it.

## H5–H6. Phase 4 hypotheses *(recorded as requested)*

**H5 `GrassmannianPacking` (paper's Lemma 3; Pajor 1998, Prop. 8, quoted verbatim in the
docstring).** The source is a covering-number bound for the Grassmannian `G_{n,k}` in the
Schatten-`q` distance between projections. Lemma 3 is its `q = 2` lower bound read through a
maximal separated set, with `d = r(m − r) ≥ rm/2`; the paper states this derivation and cites
it. Deviations, all agreed: subspaces are represented by orthonormal bases `U_j` (so
`P_j = U_jU_jᵀ`); `log N ≥ c₁rm` replaces `N ≥ exp(c₁rm)` (equivalent); `c₁ ≤ 8` is included
without loss of generality (D4). The `0 < c₀` and `0 < c₁` conjuncts are part of the hypothesis.

**H6 `Fano` (standard testing form; Wainwright 2019, Prop. 15.12 with (15.34); Yu 1997,
Lemma 3).** Stated for probability measures `P₁, …, P_N`, `N ≥ 2`, with pairwise
`KL(P_j‖P_k) ≤ b`: every measurable test has average error `≥ 1 − (b + log 2)/log N`. Deviations:
(i) the source is phrased with mutual information `I(Z; J)`; here `I` is replaced by its standard
upper bound, the average pairwise KL, and that by any upper bound `b`, which is what the paper
uses; (ii) the guard `0 ≤ b` is needed for soundness (with `b < 0` and equal `P_j`, the right side
would exceed the true error `1 − 1/N`); (iii) the Wainwright text was read through lecture notes
citing it, not the book itself; Yu's Lemma 3 has the same content. The paper's Step 5 uses the
*maximum* error; the average-error form here is stronger and implies it.

*Discharge assessment (not attempted past it).* Mathlib (v4.36.0) has `klDiv`, data processing
(`klDiv_map_le`, `klDiv_comp_right_le`) and the chain rule in compProd form
(`klDiv_compProd_eq_add`). A proof with `J` uniform and the reference `P₁` (which avoids convexity
of KL) needs three missing pieces: (a) the conditional form
`KL(μ ⊗ₘ κ ‖ μ ⊗ₘ η) = ∑_j μ{j} KL(κ_j ‖ η_j)` for finite `μ`; (b) the closed form of KL between
two Bernoulli laws on `Bool`, after pushing forward by `(J, X) ↦ [ψ(X) = J]`; (c)
`kl(p ‖ 1/N) ≥ p log N − log 2` (from `Real.binEntropy_le_log_two`). Estimated 2–4 days, above the
one-day budget, so `Fano` stays a hypothesis.

## Clarifications (not errors; they affect how statements are written in Lean)

- **C6. End-to-end statements (step 2 of the post-Phase-3 plan).**
  - *Model.* The joint theorems take `DesignModel μ W E₀ K`: the whitened design `W` has independent,
    mean-zero, isotropic rows with `‖wᵢ‖_ψ₂ ≤ K` (MGF form), `E₀` has i.i.d. `N(0,1)` entries, and
    `W ⊥ E₀`; the design is `X = WRᵀ` with `RRᵀ = Σ`. These are (A1)–(A2)/(S1)–(S2) as premises,
    not hypotheses in the `Hyp` sense.
  - *Accounting.* `joint_of_cond` is Fubini on the product law of `(W, E₀)`: if the design event
    has probability `≥ 1 − δ₀` and, for every design in it, the noise event has probability
    `≥ 1 − δ₁`, the joint event has probability `≥ 1 − (δ₀ + δ₁)`. This needs the joint event to
    be measurable; the "every minimizer" events are (σ-compact projection, `measurableSet_forall_min`),
    and so is the B4 event (`measurableSet_B4_event`, via the square-root-free formula
    `σᵢ(M̂_ℓ) = σᵢ(n^{-1/2}X_ℓ(Δ̂^OLS_ℓ)ᵀ)`, `msv_pilotM`). Totals: A(i), B1(i), B1(iii): `1 − 2δ`;
    B4: `1 − 4.1δ` (Lemma 0 `δ`, Step 1 `δ`, Step 4 `2.1δ`), stated also as the paper's `1 − 5δ`.
  - *B1(i)/(iii) risk forms* fix the comparator `r` (resp. `r^P`) outside the probability, i.e.
    "for every r ∈ ℛ_P, w.p. ≥ 1 − 2δ …"; since the bound is then minimized over a deterministic
    set, this is the paper's statement.
  - *Uniformity in Δ\* (follow-up to C1); resolved.* **Official form (your decision, after
    Phase 4): per target**: for every Δ\* ∈ 𝒜, with probability ≥ 1 − 2δ, R(Δ̂_{r^E}) ≤ bound
    (`B1iii_upper_risk`, `B1iii_upper_risk_joint`); `proofs.md` now says so. Optional
    coupled-space corollary, done: Lemma B.2's bad set is built from (X, E₀) and the net only, so
    `lemmaB2_bad_unif` (and `lemmaB2_bad_unif_uncond`) give one noise event of probability ≤ δ on
    which the oracle inequality holds for every Δ\* at once, with observations `XΔ*ᵀ + σE₀`
    sharing the noise. Since `r^E` depends only on the envelope, `B1iii_upper_risk_unif` puts
    `∀ Δ* ∈ 𝒜` inside the probability (conditional on ℰ₀, probability ≥ 1 − δ). `lemmaB2_bad`
    is now a one-line specialization; its statement is unchanged. *Not done:* the joint
    (design-and-noise, 1 − 2δ) form of the uniform corollary. `joint_of_cond` needs the joint event
    to be measurable, and measurability of an event quantified over all Δ\* ∈ 𝒜 hasn't been
    proved (the per-target event's measurability uses `measurableSet_good_blockRank` at a fixed
    Δ\*). The conditional form already shows the statement doesn't depend on Δ\*.
  - *B4 hypotheses.* `B4_cond`/`B4_joint` assume exactly the paper's δ ≤ 1/e and
    log(L/δ) ≤ w_ℓ, plus `k ≥ 1`, `n ≥ 1`, `σ > 0`, `L ≥ 1`. Item 2 is stated with the pilot
    ranks `r̂` computed from the same data as the final fit, as in the paper (no sample splitting);
    the bound holds for every block-rank-`r̂` minimizer.

- **C1. Uniformity in Δ\* (Lemma B.2, B1(iii) upper bound).** B1(iii)'s upper bound puts `sup_{Δ*∈𝒜}` *inside* the probability. This needs the good event of Lemma B.2 to depend only on (X, E), not on Δ\*. The proof does give that (the event bounds `φ = sup_{V∈𝒯(2r)} ⟨H, V⟩` and Lemma 0's event), but the paper's statement of Lemma B.2 ("with probability at least 1 − δ") doesn't say it. The Lean statement will name the event explicitly as a function of (X, E).
- **C2. Square roots** *(accepted; each affected theorem also gets a corollary for R = Σ^{1/2}, i.e. `CFC.sqrt Σ`)*. Wherever the paper writes Σ^{1/2}, the Lean statements take any R with R Rᵀ = Σ (R invertible when needed). The singular values of Δ R don't depend on that choice, because (ΔR)(ΔR)ᵀ = ΔΣΔᵀ. The paper's Σ^{1/2} is the special case R = `CFC.sqrt Σ`.
- **C3. Indexing.** The paper indexes singular values from 1. Mathlib's `singularValues` is 0-indexed, so the paper's σᵢ is Lean's `σ (i-1)`, and T(r) = ∑_{i>r} σᵢ² becomes ∑_{i ≥ r} σ i ^ 2 in Lean.
- **C4. Phase 2 statement forms (no change to the paper's content).**
  - *Quadratic step* (`quadratic_step`): a² ≤ b² + 2λ(a + b) ⇒ a² ≤ 4b² + 6λ² holds for all real a, b, λ (via 2λa ≤ a²/2 + 2λ² and 2λb ≤ b² + λ²); no sign conditions are needed.
  - *Theorem A(i)* (`theoremA_i`) takes Lemma 2's bound at r̄ = ⌈ρ⌉ as a hypothesis, plus ρ ≥ 1 and (A3) on M\*. The paper's ρ ≤ min(d₁, d₂) − 1 only makes r̄ admissible for Lemma 2, so it belongs to that hypothesis.
  - *B1(iii) upper bound* (`Envelope.B1iii_upper`): quantifies over every budget-feasible r^P instead of naming the minimizer of A_P (equivalent). K_α = 256(2 + κ) for any κ ≥ maxₗ 1/(2α_ℓ − 1); `B1iii_upper_max` uses the max itself. U₀ is written with σ²/n = β/256. The interior condition ρ_ℓ ≤ m_ℓ − 1 is not needed for this part.
  - *B4, Step 2* needs "GGᵀ = S_ℓℓ has eigenvalues in [1/2, 3/2] ⇒ σᵢ(G) ∈ [1/√2, √(3/2)]". This uses σᵢ(Gᵀ) = σᵢ(G), which neither Mathlib nor Phase 1 had; it is added as `LinAlg/Adjoint.lean` (`sv_adjoint`, `msv_transpose`).
  - *B4, Step 3*: the Lean proof uses η ≤ 0.33√φ (from η² ≤ (27/256)φ) and gets φ ≤ 3.35 s² for kept directions and s² < 3.54 φ for dropped ones. Both are below 4 (cf. D2).

### C5. Phase 3 statement forms

- **Conditioning on the design.** Lemma 2, Lemma B.2 and B4 Step 4 are stated for a fixed design
  `X` satisfying `ℰ₀` (the hypotheses `½Σ ≼ Σ̂ ≼ (3/2)Σ`), with probability over the noise only:
  the paper's "on ℰ₀, with probability at least 1 − δ over the noise". The noise is `E = σE₀`
  with `E₀` having independent `N(0,1)` entries (`HasLaw E₀ (stdGaussMatrix s k) μ`).
- **Every minimizer.** The good event says that *every* empirical risk minimizer over the rank
  constraint satisfies the bound, so it depends only on the noise and needs no measurable
  selection. Its probability is bounded below as an outer measure (`1 − δ ≤ μ {good}`); the
  union-bound form (`lemmaB2_bad`: a bad set of measure `≤ δ`) is what B4 Step 4 uses.
- **Lemma B.N** is proved as `lemmaBN_card` (`|𝒩| ≤ (6/ε)^{|A|} ∏_{ℓ∈A}(18/ε)^{(k+d_ℓ+1)s_ℓ}` over
  the active blocks `A = {s_ℓ ≥ 1, k ≥ 1, d_ℓ ≥ 1}`) and `lemmaBN` (the paper's log form). Blocks
  with an empty dimension are zero, like blocks with `s_ℓ = 0`; excluding them changes nothing.
  The unit-ball net `(3/ε)^{L₊}` inside the ball is proved (volumetric), not assumed.
- **B4 Step 4** quantifies over the finite set `0 ≤ r_ℓ ≤ m_ℓ`; the paper's bound is
  `∏ 1/(1 − e^{−w_ℓ})` either way. Its restatement as `24F(r) + c₂σ²log(1/δ)/n` is arithmetic
  (`2c₂σ²/n = 24β`) and is left to item 2, which is out of the Phase 3 scope.
- **C2 corollaries**: `lemma2_sqrt`, `lemmaB2_sqrt`, `B4_step4_sqrt` specialize `R` to `Σ^{1/2}`.

### C7. Phase 4 statement forms

- **Estimators.** "inf over Δ̂" is "for every measurable `f : (X, Z) ↦ Δ̂`". The estimator may
  depend on `Σ`, `σ` and the class, so knowing them only strengthens the bound (A(ii), Step 1).
  "sup over 𝒜 ≥ ·" is "some `Δ*` in the class has risk ≥ ·". Risk is `∫⁻ ofReal(‖f(X,Z) − Δ*‖_Σ²)`
  under the data law.
- **Data law.** `designLaw s R σ Δ` is the law of `(X, Z) = (WRᵀ, WRᵀΔᵀ + σE)`, `W, E` independent with
  iid `N(0,1)` entries, so `x = Rw ∼ N(0, RRᵀ)`. For Part B, `R = diag(R_ℓ)` on the stacked
  design. Step 1 (whitening) is the identity `risk_eq_whitened`, exact for invertible `R`.
- **Class.** `σᵢ(Δ*R) ≤ C(i+1)^{−α}` for `i ≥ 0` (the paper's 1-based `Ci^{−α}`).
- **Theorem A(ii) conditions** are the paper's: `d ≥ d₀ = 8 log 2/c₁` and
  `2 ≤ ρ′ ≤ min(d₁, d₂)/2` with `c′ = 8/c₁`. The sample count `n` is `|s|`; `n > 0` follows from
  `ρ′ ≥ 2`.
- **B1(iii) estimation floor.** The paper gives the estimator the other blocks' targets for free.
  The Lean proof instead applies Fano directly to the layer-`ℓ` block of the whitened estimate,
  over the family that varies only index `j_ℓ`. The other indices stay fixed, so the data laws differ
  only in block `ℓ` and the KL bound is the layer's own. It then averages over the other indices
  (`sum_splitIdx`). This is the same argument without the conditioning step. The per-layer
  conditions are A(ii)'s, for `(d₁, d₂) = (d_ℓ, k)`, as the paper says.
- **`A_P`** enters as any `A` with `A ≤ ∑_ℓ T̄_ℓ(r_ℓ)` for all `r ∈ ℛ_P`, so `A = A_P` (the minimum)
  is allowed. Estimators in `𝔈_P` are those whose output lies, for every data value, in some
  `𝓜(r)` with `r ∈ ℛ_P`. The envelope target needs `E.m_ℓ = min(d_ℓ, k)`.
- **Constants.** `theoremA_ii` and `B1iii_*` each assert `∃ c, c′, d₀`. Both come from
  `aii_family`, with `c = c₀²c₁/512`, `c′ = 8/c₁` and `d₀ = 8 log 2/c₁` for the packing constants
  `c₀, c₁`, so the `c` in B1(iii) is Theorem A(ii)'s.
