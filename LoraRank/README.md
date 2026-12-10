# LoraRank: Lean 4 formalization of the optimal-LoRA-rank proofs

This project formalizes `../proofs.md` (that is, `optimal_lora_rank/proofs.md`, committed next to this project; the task's `paper/proofs.md` is the same document, see D5) in Lean 4 + Mathlib: Part A (single-layer optimal LoRA rank), Part B (multi-layer rank allocation), and Proposition B4 (the pilot rule).

## Pinned versions

| Component | Version |
|---|---|
| Lean | `leanprover/lean4:v4.36.0` (`lean-toolchain`) |
| Mathlib | tag **`v4.36.0`** (`lakefile.toml`; exact commit in `lake-manifest.json`) |

## Build and check

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get              # prebuilt Mathlib (first time only)
lake build                      # builds LoraRank
python3 scripts/check_axioms.py # CI gate: build + `#print axioms` + sorry/axiom scan
```

`scripts/check_axioms.py` fails if any declaration listed in `scripts/main_theorems.txt` depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`, or a `LoraRank.Hyp.*` declaration. It also fails if any source file contains `sorry` or `admit`, or declares an `axiom` outside `LoraRank/Hypotheses.lean`. Hypotheses are explicit `Prop`-valued arguments, so they do not appear in `#print axioms`. The script therefore also lists, for each main theorem, the `LoraRank.Hyp.*` structures among its premises, and writes the table to `scripts/hypothesis_report.txt`.

## Layout

- `LoraRank/LinAlg/`: Phase 1 linear algebra: min-max for singular values, Weyl, Eckart–Young–Mirsky, multiplicative bounds, nuclear norm and trace duality, weighted norms, principal submatrices, and projection differences. Each file holds one lemma (plus the helpers it needs). Phase 2 added `Adjoint` (σᵢ(Aᵀ) = σᵢ(A)) and `Sqrt` (Σ^{1/2} via `CFC.sqrt` satisfies RRᵀ = Σ).
- `LoraRank/Alloc/`: Phase 2 rank allocation across layers (Theorem B1). `Defs` holds the problem data and F. `Knapsack` holds the fractional-knapsack (LP) bound. `Greedy` defines the greedy-by-density rule with its stop rule. `TheoremB1i` proves Theorem B1(i), items 1–4. `Envelope`, `BudgetRoot` and `TheoremB1ii` cover the power-law envelope and Theorem B1(ii). `WeightedAMGM` and `TheoremB2` cover Theorem B2. `TheoremB1iiiUpper` is the deterministic part of Theorem B1(iii)'s upper bound.
- `LoraRank/PartA/`: Phase 2, Part A deterministic results: `PowerTail` (∑_{i>r} i^{−2α} ≤ r^{1−2α}/(2α−1)), `QuadraticStep` (Lemma 2, Step 3), `RankChoice` (the rank-at-the-noise-floor calculation), `Lemma1`, and `TheoremAi` (Theorem A(i) from Lemma 2's bound).
- `LoraRank/Prob/`: Phase 3 probabilistic results, proved from the hypotheses in `Hypotheses.lean`. `GaussianMax` discharges `GaussianMaxBound`. `GaussianMatrix` holds the Gaussian-matrix facts: the iid law is the standard Gaussian of the Frobenius space, rotation invariance of QᵀE, and ⟨E, B⟩ ~ N(0, ‖B‖_F²). `BallNet` proves the volumetric (3/ε)^d net of the unit ball. `Lemma2` proves Lemma 2. `LemmaBN` proves Lemma B.N. `LemmaB2Det` and `LemmaB2` prove Lemma B.2. `B4Step4` proves Proposition B4, Step 4. `LowRankNet` discharges `Hyp.LowRankNet`, and `Unconditional` restates Lemma B.N, Lemma B.2 and B4 Step 4 without it (the `_uncond` forms; the `hNet`-parameterized originals are kept but superseded). `Lemma2ViaB2` and `TheoremAiProb` give Part A without `GaussianOpNormBound`. `Lemma0`, `Joint` and `EndToEnd` bring in the design event (1 − 2δ statements). `B1Risk` holds the B1 risk forms, and `B4Pilot` and `B4Joint` hold Proposition B4 end to end. The deterministic core of Lemma 2 is `PartA/Lemma2Det`, and the SVD rank split is `LinAlg/RankSplit`.
- `LoraRank/Lower/`: Phase 4 lower bounds, from `Hyp.GrassmannianPacking` and `Hyp.Fano`. `GaussianShift` and `GaussianKL` compute the KL between Gaussian data laws (Cameron–Martin, no hypotheses). `FanoEstimation` turns Fano's testing form into an estimation bound. `PackingFamily` and `AiiFamily` hold Theorem A(ii), Steps 2–6. `TheoremAii` proves Theorem A(ii). `DiagSV` gives the singular values of a rectangular diagonal matrix. `B1iiiLower` proves Theorem B1(iii)'s lower bound (approximation floor and product prior).
- `LoraRank/PartB/`: Phase 2, Part B deterministic results: `LemmaB1` (risk split, Lemma B.1), `PilotSpectrum` and `PilotRule` (Proposition B4, Steps 2–3 and item 1), and `SqrtCorollaries` (the R = Σ^{1/2} forms, C2).
- `LoraRank/Hypotheses.lean`: the only place unproved ingredients may live, as named, cited `structure`s passed explicitly to theorems.
- `notes/survey.md`: what Mathlib provides.
- `notes/blueprint.md`: the map from `proofs.md` to Lean declarations, with status.
- `notes/discrepancies.md`: problems found in `proofs.md`, with proposed fixes.
