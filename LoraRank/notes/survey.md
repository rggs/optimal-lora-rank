# Mathlib survey for the LoRA-rank formalization

Pinned: **Mathlib `v4.36.0`**, Lean `leanprover/lean4:v4.36.0` (survey done 2026-12-09).
"Have" means it is in the pinned Mathlib. "Build" means we prove it in `LoraRank/`.
"Hyp" means it becomes a named hypothesis in `LoraRank/Hypotheses.lean`.

| Topic | Status in Mathlib v4.36.0 | Plan |
|---|---|---|
| Singular values | `Mathlib/Analysis/InnerProductSpace/SingularValues.lean`. Defines `LinearMap.singularValues : ℕ →₀ ℝ`, 0-indexed: `√` of the sorted eigenvalues of `T† ∘ T`. Has nonnegativity, `singularValues_antitone`, `sq_singularValues_fin`, and `support_singularValues` (support = `range (finrank T.range)`). It has **no** min-max characterization, Weyl, Eckart–Young, or interlacing. | Have the definition. Build everything else on top of it. |
| SVD | **Absent.** PR #31821 (`LinearAlgebra/Matrix`) and PR #31830 (`Analysis`), both titled "Existence of Singular Value Decomposition", are **closed and unmerged**. | Not needed. The truncation `T ∘ (projection onto the top-r right singular vectors)` replaces the truncated SVD, and the eigenvector basis of `T†T` gives the right singular vectors. |
| Spectral theorem | `LinearMap.IsSymmetric.eigenvalues` (sorted, descending, `Fin n`), `eigenvectorBasis` (an orthonormal basis), `apply_eigenvectorBasis`, `eigenvalues_antitone`; `Matrix.IsHermitian.eigenvalues`. | Have. |
| Courant–Fischer / min-max | **Absent.** There is no Courant–Fischer or Weyl eigenvalue inequality. `Analysis/InnerProductSpace/Rayleigh.lean` covers only the extreme eigenvalues (sup/inf of the Rayleigh quotient). | Build the one-sided min-max lemmas for singular values (`LinAlg/MinMax.lean`). They give Weyl, Eckart–Young–Mirsky, and the multiplicative bounds. |
| Trace | `LinearMap.trace_eq_sum_inner` (any orthonormal basis), `IsSymmetric.re_trace_eq_sum_eigenvalues`, `Matrix.trace`. | Have. |
| Frobenius norm | `Matrix.frobeniusNormedAddCommGroup` etc. are **defs, not instances** (no scope). `frobenius_norm_def`, `frobenius_norm_mul`, `frobenius_norm_transpose`. | We use our own named `frobSq` / Hilbert–Schmidt `hsSq`, so statements don't depend on which norm instance is active. |
| Operator norm | `scoped[Matrix.Norms.L2Operator]` instances (`l2_opNorm_def`, C*-algebra structure), `Matrix.toEuclideanCLM`. | We use `σ₀(T) = singularValues 0`, prove that it is the operator norm, and bridge to `toEuclideanCLM` where needed. |
| Nuclear / Schatten norms | **Absent.** | Build: `nuc T = ∑ σᵢ`, `nuc ≤ √rank·‖·‖_F`, and trace duality `⟨G,V⟩ ≤ σ₀(G)·nuc V`. |
| PSD order | `Matrix.PosSemidef`, `Matrix.PosDef`, the Loewner order on matrices (`Analysis/Matrix/Order.lean`, `A ≤ B ↔ (B-A).PosSemidef`), `LinearMap.IsPositive`, `ContinuousLinearMap` star-order. | Have. |
| PSD square roots | `CFC.sqrt` via the matrix C*-algebra structure (`Analysis/Matrix/Order.lean`; the older `PosSemidef.sqrt` is deprecated). | Most statements take any factor `R` with `R * Rᵀ = Σ`, so the square root is an instance of the hypothesis, not a dependency. `CFC.sqrt` is used only to show such an `R` exists. |
| Rank under invertible multiplication | `Matrix.rank_mul_eq_left_of_isUnit_det`, `rank_mul_eq_right_of_isUnit_det`. | Have; re-exported with a docstring. |
| Dimension counting | `Submodule.finrank_sup_add_finrank_inf_eq`, `finrank_range_add_finrank_ker`, `finrank_add_finrank_orthogonal`. | Have. |
| Hölder for finite sums | `Real.inner_le_Lp_mul_Lq_of_nonneg`, `NNReal.inner_le_Lp_mul_Lq` (`Analysis/MeanInequalities.lean`). Equality case: only **Young's** (`Real.young_inequality_eq_iff_of_nonneg`), not Hölder's. | Build the equality case of Hölder from Young's equality case (Theorem B2). |
| Sub-Gaussian / Hoeffding | `ProbabilityTheory.HasSubgaussianMGF` (`Probability/Moments/SubGaussian.lean`): `measure_ge_le`, sums of independent variables (`measure_sum_ge_le_of_iIndepFun`), the conditional version. | Have; used for Phase 3 union bounds. |
| Gaussian measures | `gaussianReal`, `IsGaussian`, `Probability/Distributions/Gaussian/*`. No Gaussian matrix operator-norm bound, no Gaussian Lipschitz concentration. | Gordon + Gaussian concentration → Hyp (`GaussianOpNormBound`). |
| Sample covariance (Vershynin Thm 4.6.1) | **Absent.** | Hyp (`SampleCovBound`). |
| Nets / covering numbers | Metric `TotallyBounded`; no explicit `(3/ε)^d` volumetric bound and no Candès–Plan low-rank net. | Hyp (`LowRankNet`), then try to discharge in Phase 3. |
| KL divergence | `InformationTheory.klDiv` (`KullbackLeibler/Basic.lean`), chain rule `klDiv_compProd_eq_add`, data processing. No closed form for Gaussians. | Have the definition. The Gaussian KL identity of Step 4 of A(ii) becomes a lemma or Hyp in Phase 4. |
| Fano's inequality | **Absent** (the "Fano" grep hits are category theory). | Hyp (`FanoInequality`), Phase 4. |
| Grassmannian packing (Szarek, Pajor) | **Absent.** | Hyp (`GrassmannPacking`), Phase 4. |

## AI4SLT (Zhang–Lee–Liu 2026)

- Repository: `github.com/YuanheZ/lean-stat-learning-theory` (arXiv:2602.02285, ICML 2026). About 30k lines. Contents: Gaussian Lipschitz concentration, Dudley's entropy integral for sub-Gaussian processes, and least-squares rates.
- **It pins Mathlib `v4.32.0` / Lean `v4.32.0`**; we pin `v4.36.0`. Lake cannot hold two Mathlib versions, so using it as a dependency means either
  (a) downgrading our pin to v4.32.0 (Mathlib's `SingularValues.lean` already exists there, so Phase 1 would survive), or
  (b) porting AI4SLT forward four Mathlib releases, or vendoring only the files we need (Gaussian Lipschitz concentration → `GaussianOpNormBound`).
- **Recommendation:** no dependency for Phases 1–2, which are pure linear algebra and need nothing from it. Revisit at the start of Phase 3, when discharging `GaussianOpNormBound`; vendoring the Gaussian-concentration files is likely cheaper than a pin change. That decision goes to the user.

## Phase 3 source texts (fetched 2026-12-09, for verbatim quotes in Hypotheses.lean)

- Vershynin, *HDP* 1st ed.: https://www.math.uci.edu/~rvershyn/papers/HDP-book/HDP-1.pdf
  (Thm 4.6.1; Def 2.5.6 eq. (2.13); Def 3.2.1; Def 3.4.1; Thm 7.3.1; Cor 7.3.3 has an unspecified c).
- Vershynin, *Introduction to the non-asymptotic analysis of random matrices*, arXiv:1011.3027
  (Thm 5.32 Gordon; Prop 5.34 one-sided Gaussian concentration; Cor 5.35 two-sided, 1 − 2e^{−t²/2}).
  The paper's ‖G‖ ≤ σ(√d₁+√d₂+√(2 log(1/δ))) at probability 1 − δ is the one-sided bound from
  Thm 5.32 + Prop 5.34 (Cor 5.35's proof), not Cor 5.35's statement.
- Candès–Plan, arXiv:1001.0339, Lemma 3.1: the net is not asserted to lie in S_r. Containment holds
  by taking the U, V nets as maximal separated subsets of O_{n,r} (size ≤ (1+6/ε)^{nr} ≤ (9/ε)^{nr} for ε ≤ 1).
- Mathlib (v4.36) has `stdGaussian`, `Measure.ext_of_charFunDual`, `IsGaussian.map_eq_gaussianReal`,
  `mgf_gaussianReal`, `HasSubgaussianMGF.measure_ge_le`, `HasLaw`, and covering/packing numbers,
  but no volumetric bound on packing numbers (the ball net for Lemma B.N must be proved).
