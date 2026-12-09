# LoraRank: Lean 4 formalization of the optimal-LoRA-rank proofs

This project formalizes `../proofs.md` in Lean 4 + Mathlib: Part A (single-layer optimal LoRA rank), Part B (multi-layer rank allocation), and Proposition B4 (the pilot rule).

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

`scripts/check_axioms.py` fails if any declaration listed in `scripts/main_theorems.txt` depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`, or a `LoraRank.Hyp.*` declaration. It also fails if any source file contains `sorry` or `admit`, or declares an `axiom` outside `LoraRank/Hypotheses.lean`.

## Layout

- `LoraRank/LinAlg/`: Phase 1 linear algebra: min-max for singular values, Weyl, Eckart–Young–Mirsky, multiplicative bounds, nuclear norm and trace duality, weighted norms, principal submatrices, and projection differences. Each file holds one lemma (plus the helpers it needs).
- `LoraRank/Alloc/`: Phase 2 rank allocation across layers (Theorem B1). `Defs` holds the problem data and F. `Knapsack` holds the fractional-knapsack (LP) bound. `Greedy` defines the greedy-by-density rule with its stop rule. `TheoremB1i` proves Theorem B1(i), items 1–4.
- `LoraRank/Hypotheses.lean`: the only place unproved ingredients may live, as named, cited `structure`s passed explicitly to theorems.
- `notes/survey.md`: what Mathlib provides.
- `notes/blueprint.md`: the map from `proofs.md` to Lean declarations, with status.
- `notes/discrepancies.md`: problems found in `proofs.md`, with proposed fixes.
