import Mathlib

/-!
# Named, cited hypotheses

This is the **only** file allowed to introduce unproved ingredients. Each one is a `structure`
(or `Prop`-valued `def`) that theorems take as an explicit argument — never an `axiom` and never a
`sorry` — so `#print axioms` on every main theorem shows only Lean's standard axioms, and the
dependence on an unproved ingredient is visible in the theorem's signature.

Planned (added in Phase 3/4, each with a docstring citing its source; **not yet added**, pending
sign-off as required by the project rules):

* `GaussianOpNormBound` — Gordon's inequality + Gaussian Lipschitz concentration
  (Vershynin, *HDP*, Thm 7.3.3 / Cor 7.3.3 and §5.2).
* `SampleCovBound`      — sample-covariance concentration (Vershynin, *HDP*, Thm 4.6.1).
* `LowRankNet`          — ε-nets of low-rank unit-Frobenius matrices (Candès–Plan 2011, Lemma 3.1).
* `FanoInequality`      — Fano's inequality, average-error form (see `notes/discrepancies.md`, D3).
* `GrassmannPacking`    — Grassmannian packing (Szarek 1982; Pajor 1998).
-/

namespace LoraRank.Hyp

end LoraRank.Hyp
