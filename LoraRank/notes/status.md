# Verification status (v1.0-verified)

Lean `leanprover/lean4:v4.36.0`, Mathlib tag `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
To reproduce: `lake exe cache get && python3 scripts/check_axioms.py`. That runs `lake build`, scans the
sources for `sorry`/`admit`/`axiom`, runs `#print axioms` on the 190 declarations in
`scripts/main_theorems.txt`, and writes `scripts/hypothesis_report.txt`. Result: **OK**. The axioms
used are only `propext`, `Classical.choice` and `Quot.sound`. 168 of the 190 declarations use no
hypothesis; the other 22 take one or more of the four `LoraRank.Hyp.*` structures below as an
explicit argument.

Source document: `optimal_lora_rank/proofs.md`. Line-by-line mapping: `notes/blueprint.md`. Corrections
to the paper and deviations from cited sources: `notes/discrepancies.md`.

## Results

"Sharp" means the paper's constant (after the corrections listed in `discrepancies.md`, which never
weakened a constant). "Weakened" means a hypothesis-free variant with a larger constant, kept
alongside the sharp form.

| Paper result | Lean declaration(s) | Hypotheses still used | Constant |
|---|---|---|---|
| Lemma 0 (½Σ ⪯ Σ̂ ⪯ (3/2)Σ w.p. ≥ 1 − δ) | `lemma0` | SampleCovBound | sharp (absolute C₀ existential, as in Vershynin) |
| Lemma 1 (Eckart–Young with covariance) | `lemma1`, `lemma1_attained`, `lemma1_tail`, `lemma1_sqrt` | none | exact |
| Lemma 2 (oracle inequality, 72) | `lemma2`, `lemma2_sqrt` | GaussianOpNormBound | sharp (72) |
| Lemma 2 via Lemma B.2 (L = 1) | `lemma2_viaB2`, `lemma2_viaB2_Ddelta` | none | weakened (3072 in place of 72) |
| Lemma 2, Step 3 (quadratic step) | `quadratic_step` | none | sharp (4, 6) |
| Power-law tail Σ_{i>r} i^{−2α} ≤ r^{1−2α}/(2α−1) | `sum_rpow_tail_le`, `tailSq_le_of_powerLaw` | none | sharp |
| Theorem A(i), deterministic implication | `theoremA_i`, `theoremA_i_gen` | none | sharp (12/(2α−1) + 144) |
| Theorem A(i), on ℰ₀, w.p. ≥ 1 − δ | `theoremA_i_cond`, `theoremA_i_cond_sqrt` | GaussianOpNormBound | sharp (12/(2α−1) + 144) |
| Theorem A(i), on ℰ₀, w.p. ≥ 1 − δ | `theoremA_i_uncond`, `theoremA_i_uncond_sqrt` | none | weakened (12/(2α−1) + 6144) |
| Theorem A(i), end to end (design + noise, 1 − 2δ) | `theoremA_i_joint` / `theoremA_i_joint_uncond` | SampleCovBound (+ GaussianOpNormBound / none) | sharp / weakened |
| Theorem A(ii) (minimax lower bound) | `theoremA_ii`, `theoremA_ii_sqrt`; steps `risk_eq_whitened`, `exists_packing_family`, `klDiv_dataLaw_le`, `fano_estimation`, `aii_family` | GrassmannianPacking, Fano | sharp (c = c₀²c₁/512, c′ = 8/c₁, d₀ = 8 log 2/c₁) |
| Lemma B.1 | `lemmaB1`, `lemmaB1_attained`, `lemmaB1_sqrt`, `wSq_blockDiagonal` | none | exact |
| Lemma B.N (block-rank net) | `lemmaBN_uncond`, `lemmaBN_card_uncond` | none | sharp ((6/ε), (18/ε)) |
| Lemma B.2 (oracle inequality, c₂ = 3072) | `lemmaB2_uncond`, `lemmaB2_sqrt_uncond`, `lemmaB2_bad_uncond` | none | sharp (12, 3072) |
| Lemma B.2, one event for all Δ\* | `lemmaB2_bad_unif_uncond` | none | sharp |
| Theorem B1(i) (greedy optimal at its capacity; within one item at P) | `AllocProblem.B1i_threshold`, `B1i_threshold_noTies`, `B1i_exact`, `B1i_near`, `B1i_nonbinding`; LP bound `fractional_knapsack_le` | none | exact |
| Theorem B1(i), risk form | `B1i_risk` (on ℰ₀, 1 − δ), `B1i_risk_joint` (1 − 2δ) | none / SampleCovBound | sharp |
| Theorem B1(ii), items 1–4 (corrected statement, D1/D6/D8) | `Envelope.B1ii_item1`, `B1ii_item1_eq`, `B1ii_item1_noTies`, `B1ii_item2`, `B1ii_item3`, `B1ii_item4`, `B1ii_commonAlpha` | none | exact |
| Theorem B1(iii), upper bound, deterministic part | `Envelope.B1iii_upper`, `B1iii_upper_max`, `F_r0_le`, `AllocProblem.F_min_le` | none | sharp (K_α = 256(2 + max 1/(2α−1))) |
| Theorem B1(iii), upper bound, per target (official form, C6) | `B1iii_upper_risk` (on ℰ₀, 1 − δ), `B1iii_upper_risk_joint` (1 − 2δ) | none / SampleCovBound | sharp |
| Theorem B1(iii), upper bound, uniform over 𝒜 (coupled noise; optional) | `B1iii_upper_risk_unif` (on ℰ₀, 1 − δ) | none | sharp |
| Theorem B1(iii), approximation floor | `B1iii_approx_floor` | none | exact (≥ A_P surely) |
| Theorem B1(iii), estimation floor and lower bound | `B1iii_est_floor`, `B1iii_lower`, `B1iii_lower_sqrt` | GrassmannianPacking, Fano | sharp (max(A_P, (c/2)U₀)) |
| Theorem B2 (Hölder; equality cases) | `PowerAlloc.B2_item1`, `B2_item1_prop`, `B2_item2`, `B2_item3`, `B2_item3_ratio`, `B2_item4`, `rOpt_eq_B1ii` | none | exact |
| Proposition B4, Steps 2–3 / item 1 (F(r̂) ≤ 4 min F) | `pilot_spectrum_sandwich`, `B4_item1`, `B4_item1_matrix`, `B4_item1_sqrt` | none | sharp (27/256, 4; 3.29 per D2) |
| Proposition B4, Step 1 (pilot noise ‖·‖_op bound) | `B4_step1` | GaussianOpNormBound | sharp |
| Proposition B4, Step 4 (weighted union bound) | `B4_step4_uncond`, `B4_step4_sqrt_uncond`, `B4_step4_bad_uncond` | none | sharp (2.1δ) |
| Proposition B4, items 1–2 on ℰ₀ | `B4_cond` (1 − 3.1δ) | GaussianOpNormBound | sharp (4, 96) |
| Proposition B4, end to end | `B4_joint` (1 − 4.1δ), `B4_joint_5δ` (paper's 1 − 5δ) | SampleCovBound, GaussianOpNormBound | sharp |

Phase 1 linear algebra (`LinAlg/`: Weyl, Eckart–Young–Mirsky, multiplicative singular-value
bounds, ‖B‖_* ≤ √rank‖B‖_F, the weighted-norm sandwich, the principal-submatrix bound,
‖PPᵀ − QQᵀ‖_F ≤ 2‖P − Q‖_F) and the Gaussian facts (`hasLaw_transpose_mul`, `hasLaw_frobInner`,
`gaussianMaxBound_holds`, `lowRankNet_holds`, `exists_net_of_subset_ball`) use no hypotheses.

Proposition B4 has no hypothesis-free version: Step 1 bounds the pilot noise through
`GaussianOpNormBound`, and nothing in the repository replaces it. Discharging that hypothesis,
or giving a Lemma-B.2-style net bound for Step 1, would make B4 item 2 hypothesis-free (on ℰ₀).

## The four remaining hypotheses (`LoraRank/Hypotheses.lean`)

Each is a `structure … : Prop` with one field. Theorems take it as an explicit argument; it is never
an `axiom`. Each docstring quotes its source verbatim.

1. **`Hyp.SampleCovBound`**: R. Vershynin, *High-Dimensional Probability*, 1st ed., Cambridge
   University Press, 2018, **Theorem 4.6.1** (two-sided bound on sub-gaussian matrices). Stated in
   the source's generality, with the absolute constant C existentially quantified. Used by: `lemma0`
   and every `_joint` statement. Deviation note: H1.
2. **`Hyp.GaussianOpNormBound`**: R. Vershynin, *Introduction to the non-asymptotic analysis of
   random matrices*, 2010, arXiv:1011.3027, **Theorem 5.32** (Gordon) + **Proposition 5.34**
   (Gaussian concentration), as combined in **Corollary 5.35**; also K. Davidson and S. Szarek,
   *Local operator theory, random matrices and Banach spaces*, 2001, **Thm II.13**. Only the upper
   tail is stated, with probability `exp(−t²/2)` (the corollary's two-sided form costs a factor 2).
   Used by: `lemma2*`, `theoremA_i_cond*`, `theoremA_i_joint`, `B4_step1`, `B4_cond`, `B4_joint*`.
   Deviation note: H2.
3. **`Hyp.GrassmannianPacking`**: A. Pajor, *Metric entropy of the Grassmann manifold*, Convex
   Geometric Analysis, MSRI Publ. 34, 1998, **Proposition 8** (p. 187), after S. Szarek (1982).
   Its q = 2 lower bound, read through a maximal separated set: `U_j` with orthonormal columns,
   `log N ≥ c₁rm`, separation `c₀√r`, with c₁ ≤ 8 (WLOG, D4). Used by: `exists_packing_family`,
   `aii_family`, `theoremA_ii*`, `B1iii_est_floor`, `B1iii_lower*`. Deviation note: H5.
4. **`Hyp.Fano`**: M. J. Wainwright, *High-Dimensional Statistics*, Cambridge University Press,
   2019, **Proposition 15.12** with the mutual-information bound **(15.34)**; B. Yu, *Assouad,
   Fano, and Le Cam*, in *Festschrift for Lucien Le Cam*, 1997, **Lemma 3**; Cover–Thomas,
   **Thm 2.10.1**. Standard form: average test error ≥ 1 − (b + log 2)/log N whenever all pairwise
   KLs are at most b ≥ 0 (N ≥ 2). Used by: `fano_estimation`, `theoremA_ii*`, `B1iii_est_floor`,
   `B1iii_lower*`. Deviation note: H6, which also holds the discharge plan: about 2–4 days,
   needing the finite-mixture KL decomposition, the Bernoulli KL closed form, and
   kl(p‖1/N) ≥ p log N − log 2.

Hypotheses introduced and since proved in Lean (no longer assumed): `LowRankNet` (Candès–Plan
2011, Lemma 3.1) → `lowRankNet_holds`; `GaussianMaxBound` (union bound + Gaussian Chernoff) →
`gaussianMaxBound_holds`.

## Not formalized

- Remarks in `proofs.md` that weren't requested: the sub-Gaussian-noise note, the RSC regime
  n ≪ d₁, the penalized-selection remark, the two-sided (K-FAC) extension, and Theorem A(i)'s
  boundary cases ρ < 1 and ρ > min(d₁, d₂) − 1.
- The design-and-noise (1 − 2δ) form of the uniform B1(iii) corollary. It needs measurability of
  an event quantified over all Δ\* ∈ 𝒜 (C6).
- Backlog: list-based greedy ≡ definitional greedy (checked numerically on 3,000 random instances).
