# Blueprint: `proofs.md` → Lean declarations

Status legend: **proved** (machine-checked, standard axioms only) · **proved-from-hyp** (proved,
taking a named `LoraRank.Hyp.*` hypothesis as an argument) · **open** (not yet formalized) ·
**blocked** (waiting on a decision; see `discrepancies.md`) · **out of scope** (not requested).

Indexing: Lean singular values are 0-indexed (`sv T i` is the paper's σ_{i+1}). The paper's tail
T(r) = ∑_{i>r} σᵢ² is `tailSq T r` / `mtailSq A r` (see discrepancies C3).

## Phase 1: linear algebra (`LoraRank/LinAlg/`)

| Paper ingredient | Lean declaration(s) | File | Status |
|---|---|---|---|
| Min-max (Courant–Fischer) for singular values (used throughout) | `exists_tail`, `sv_le_of_forall`, `exists_head`, `le_sv_of_forall`, `sv_eq_of_norm_eq`, `sv_min_mul_norm_le`, `norm_apply_le_sv_zero` | `MinMax.lean` | proved |
| Spectral expansion ‖Tx‖² = ∑ σₖ²⟨eₖ,x⟩² | `norm_sq_apply`, `norm_apply_rsv` | `Defs.lean` | proved |
| Weyl's inequality σ_{i+j}(S+T) ≤ σᵢ(S)+σⱼ(T) | `sv_add_le` | `Weyl.lean` | proved |
| Weyl perturbation bound \|σᵢ(S+T) − σᵢ(S)\| ≤ ‖T‖_op (B4 Step 2) | `abs_sv_add_sub_le`, `sv_zero_eq_opNorm` | `Weyl.lean` | proved |
| ‖·‖_F² = tr(T†T) = ∑σᵢ²; matrix bridge | `hsSq`, `hsSq_eq_sum_norm_sq`, `hsSq_eq_sum_sv_sq`, `frobSq`, `frob`, `hsSq_toEuclideanLin`, `frobSq_eq_sum_msv_sq`, `rank_eq_finrank_range`, `frob_add_le` | `HilbertSchmidt.lean` | proved |
| Eckart–Young–Mirsky (Frobenius), proved via Weyl (Lemma 1) | `tailSq_le_hsSq_sub`, `hsSq_sub_trunc`, `rank_trunc_le`, `eckart_young`, `eckart_young_matrix` | `EckartYoung.lean` | proved |
| Multiplicative bounds σᵢ(AG) ∈ [σᵢ(A)σ_min(G), σᵢ(A)‖G‖] (B4 Step 2) | `sv_comp_square_bounds`, `msv_mul_bounds`; general one-sided forms `sv_comp_le_right`, `le_sv_comp_right`, `sv_comp_le_left`, `le_sv_comp_left` | `Multiplicative.lean` | proved |
| ‖B‖_* ≤ √rank·‖B‖_F (Lemma 2 Step 2) | `nuc`, `nuc_le_sqrt_rank_mul`, `mnuc_le_sqrt_rank_mul` | `Nuclear.lean` | proved |
| Trace duality ⟨G,V⟩ ≤ ‖G‖_op‖V‖_* (Lemma 2 Step 2) | `hsInner_le`, `frobInner_le_msv_mul_mnuc`, `frobInner_le_sqrt_rank` | `Nuclear.lean` | proved |
| Weighted norm ‖A‖_S² = tr(ASAᵀ) = ‖AS^{1/2}‖_F² | `wSq`, `wSq_eq_frobSq` (any R with RRᵀ = S) | `WeightedNorm.lean` | proved |
| PSD-order comparison of weighted norms; Lemma 0's consequence | `wSq_mono`, `wSq_sandwich` | `WeightedNorm.lean` | proved |
| Rank invariance under invertible multiplication (Lemma 1) | `rank_mul_invertible_right`, `rank_mul_invertible_left` | `RankInvariance.lean` | proved |
| Principal-submatrix eigenvalue bound ("interlacing", B4) | `submatrix_quadForm_bounds`, `submatrix_eigenvalues_mem` | `PrincipalSubmatrix.lean` | proved |
| ‖PPᵀ−QQᵀ‖_F ≤ 2‖P−Q‖_F (A(ii) Step 3) | `frob_proj_sub_le`, `frobSq_mul_left_of_orthonormal`, `frobSq_mul_transpose_of_orthonormal`, `frobSq_of_orthonormal` | `ProjectionDiff.lean` | proved |
| σᵢ(T\*) = σᵢ(T), σᵢ(Aᵀ) = σᵢ(A); GGᵀ ∈ [a, b] ⇒ σᵢ(G) ∈ [√a, √b] (B4 Step 2; added in Phase 2) | `sv_adjoint`, `msv_transpose`, `msv_bounds_of_mul_transpose` | `Adjoint.lean` | proved |
| Σ^{1/2} (`CFC.sqrt`) satisfies RRᵀ = Σ and is invertible (C2; added in Phase 2) | `sqrt_mul_transpose_sqrt`, `isUnit_det_sqrt`, `transpose_sqrt` | `Sqrt.lean` | proved |

## Part A

| Paper item | Lean declaration(s) | Phase | Status |
|---|---|---|---|
| Lemma 0 (covariance concentration), probabilistic part | `Hyp.SampleCovBound` | 3 | open |
| Lemma 0, deterministic consequence (½‖A‖_Σ² ≤ ‖A‖_Σ̂² ≤ 3/2‖A‖_Σ²) | `wSq_sandwich` | 1 | proved |
| Lemma 1: min over rank ≤ r of R(Δ) = T(r), attained at [M\*]_r Σ^{-1/2} | `lemma1`, `lemma1_attained` (any R with RRᵀ = Σ); `lemma1_sqrt` (R = Σ^{1/2}) | 2 | proved (`PartA/Lemma1.lean`, `PartB/SqrtCorollaries.lean`) |
| Lemma 1: tail bound T(r) ≤ C²r^{1−2α}/(2α−1), via ∑_{i>r} i^{−2α} ≤ r^{1−2α}/(2α−1) | `sum_rpow_tail_le` (`PartA/PowerTail.lean`), `tailSq_le_of_powerLaw`, `lemma1_tail` | 2 | proved |
| Lemma 2, Step 1 (basic inequality) | (planned) | 3 | open |
| Lemma 2, Step 2 (deterministic part) | `frobInner_le_sqrt_rank` | 1 | proved |
| Lemma 2, Step 2 (Gaussian ‖G‖_op bound) | `Hyp.GaussianOpNormBound` | 3 | open |
| Lemma 2, Step 3 (a² ≤ b² + 2λ(a+b) ⇒ a² ≤ 4b² + 6λ²) | `quadratic_step` (no sign conditions needed) | 2 | proved (`PartA/QuadraticStep.lean`) |
| Lemma 2, Step 4 + statement | (planned) `lemma2_oracle` | 3 | open |
| Theorem A(i), as an implication from Lemma 2's bound (constant 12/(2α−1) + 144) | `theoremA_i`; shared rank-choice calculation `RankChoice.tail_at_ceil_le`, `ceil_le_two_mul`, `floor_mul_rho` | 2 | proved (`PartA/TheoremAi.lean`, `PartA/RankChoice.lean`) |
| Theorem A(i), boundary cases ρ < 1, ρ > min(d₁,d₂) − 1 | — | — | out of scope (not requested) |
| Lemma 3 (Grassmannian packing) | `Hyp.GrassmannPacking` | 4 | open |
| Theorem A(ii), Steps 1–6 | (planned) `theoremA_lower` | 4 | open |
| Fano's inequality | `Hyp.FanoInequality` | 4 | open |
| Remarks: sub-Gaussian noise, RSC regime n ≪ d₁ | — | — | out of scope |

## Part B

| Paper item | Lean declaration(s) | Phase | Status |
|---|---|---|---|
| Risk split (block-diagonal Σ) | `wSq_blockDiagonal` (blocks `blk`, `stack`) | 2 | proved (`PartB/LemmaB1.lean`) |
| Lemma B.1 (approximation splits by layer) | `lemmaB1`, `lemmaB1_attained`; `lemmaB1_sqrt` (R_ℓ = Σ_ℓ^{1/2}); tail bound per block via `lemma1_tail` | 2 | proved |
| Lemma B.N (block-rank net) | (planned) `lemmaBN`, from `Hyp.LowRankNet` | 3 | open |
| Lemma B.2 (oracle inequality, c₂ = 3072) | (planned) `lemmaB2` | 3 | open |
| B1 setup: F, items, values, densities, greedy order; Step 1 (F = const − value of a prefix selection) | `AllocProblem`, `AllocProblem.F_eq`, `AllocProblem.key` | 2 | proved (`Alloc/Defs.lean`) |
| B1(i) greedy rule ("take while it fits, stop at the first that does not") | `AllocProblem.greedy`, `rej`, `μ`, `vRej`, `rG`; prefix structure `greedy_mem_iff`; `cost_rG_le`; `lt_cost_rG_add_w_rej`; `rej_eq` | 2 | proved (`Alloc/Greedy.lean`) |
| B1(i) Step 3: LP relaxation / fractional knapsack (Dantzig) | `fractional_knapsack_le`, `fractional_knapsack_le_capacity` (weak duality with the price μ) | 2 | proved (`Alloc/Knapsack.lean`) |
| B1(i) Step 2 (prefix constraint is free) | subsumed: rank vectors are 0/1 selections, bounded by `selVal_le` | 2 | proved |
| B1(i).1 threshold form, and without ties | `B1i_threshold`, `B1i_threshold_noTies` | 2 | proved (`Alloc/TheoremB1i.lean`) |
| B1(i).2 exact at the budget it uses | `B1i_exact` | 2 | proved |
| B1(i).3 within v_rej at P; v_rej ≤ s² of one direction | `B1i_near`, `vRej_le` | 2 | proved |
| B1(i).4 non-binding budget | `B1i_nonbinding` | 2 | proved |
| Theorem B1(i), final risk display | (planned) | 3 | open |
| B1(ii) envelope setup; exact counts ρ_ℓ(τ) = min(m,⌊x⌋), ρ⁺_ℓ(τ) = min(m,⌈x⌉−1) (D1 ii-a) | `Envelope`, `Envelope.toProblem`, `card_le_energy`, `card_lt_energy` | 2 | proved (`Alloc/Envelope.lean`) |
| B1(ii) budget root: g non-increasing and continuous, g(τ̄) ≤ P, g(τ_P) = P if τ_P > 0 | `g_anti`, `g_continuousAt`, `tendsto_g`, `g_le_of_τP_le`, `g_τP_eq` | 2 | proved (`Alloc/BudgetRoot.lean`) |
| B1(ii) proof of items 2–3: items at density ≥ τ̄ come first and all fit | `mem_greedy_of_ge` | 2 | proved (`Alloc/TheoremB1ii.lean`) |
| B1(ii) item 1 (r^E = ρ(τ\*) up to ties) | `B1ii_item1` (sandwich), `B1ii_item1_eq` (equality when no direction sits at τ\*, paper form), `B1ii_item1_noTies` (= ρ⁺(τ\*)); D8 resolved | 2 | proved |
| B1(ii) item 2 (β ≤ τ\* ≤ τ̄) | `B1ii_item2` | 2 | proved |
| B1(ii) item 3 (r^E ≥ ρ̃; ρ̃ = ρ(τ_P) if τ_P > β, ρ⁺(β) otherwise) | `B1ii_item3` (`rhoTilde`, `rhoTilde_of_lt`, `rhoTilde_of_le`; helpers `B1ii_item3_rhoPlus`, `B1ii_item3_floor`) | 2 | proved (D6) |
| B1(ii) item 4 (∑ w(r^E − ρ̃) < ∑ w; r^E = ρ̃ if τ_P ≤ β) | `B1ii_item4` (helpers `B1ii_item4_rhoPlus`, `B1ii_item4_floor`) | 2 | proved (D6, D7) |
| B1(ii) common-α closed form of the continuous solution | `B1ii_commonAlpha` | 2 | proved |
| Theorem B1(iii), upper bound, deterministic part: Step 1 F̄(r⁰) ≤ K_αU₀; Step 2 min(r^P, r⁰) trick; F̄(r^E) ≤ A_P + K_αU₀ + v̄_rej | `Envelope.layer_r0_le`, `Envelope.F_r0_le`, `AllocProblem.F_min_le`, `Envelope.B1iii_upper`, `B1iii_upper_max` (K_α with the max) | 2 | proved (`Alloc/TheoremB1iiiUpper.lean`) |
| Theorem B1(iii), upper bound, risk form (with Lemma B.2, F ≤ F̄) | (planned) | 3 | open |
| Theorem B1(iii), lower bound (product prior + Fano) | (planned) | 4 | open |
| Theorem B2 Hölder steps with equality: two-point weighted AM-GM; tangent bound for t^{−p} | `amgm2_le`, `amgm2_eq_iff`, `tangent_le`, `tangent_eq_iff` | 2 | proved (`Alloc/WeightedAMGM.lean`) |
| Theorem B2, item 1 (Φ_opt, attained exactly at r ∝ (a/w)^γ); link to B1(ii) | `PowerAlloc.B2_item1`, `B2_item1_prop`, `rOpt_eq_B1ii` | 2 | proved (`Alloc/TheoremB2.lean`) |
| Theorem B2, item 2 (uniform split) | `B2_item2` | 2 | proved |
| Theorem B2, item 3 (ratio ≥ 1, equality iff a ∝ w) | `S_le`, `B2_item3`, `B2_item3_ratio` | 2 | proved |
| Theorem B2, item 4 (gap in the total bound) | `B2_item4` | 2 | proved |
| Proposition B4, Step 1 (pilot error) | uses `submatrix_eigenvalues_mem` (proved) + `Hyp.GaussianOpNormBound` | 3 | open |
| Proposition B4, Step 2 (spectrum sandwich) | `pilot_spectrum_sandwich`; `pilot_spectrum_sandwich_sqrt` (paper's G = Σ^{-1/2}Σ̂^{1/2}) | 2 | proved (`PartB/PilotSpectrum.lean`) |
| Proposition B4, Step 3 → item 1: F(r̂) ≤ 4·min F, min F = ∑∑ min(s², βw) (given η_ℓ² ≤ (27/256)βw_ℓ) | `pilot_term_le`, `AllocProblem.F_isLeast`, `B4_item1`; with Step 2 discharged: `B4_item1_matrix`, `B4_item1_sqrt` | 2 | proved (`PartB/PilotRule.lean`) |
| Proposition B4, Step 4 (weighted union bound) | (planned) | 3 | open |

## Backlog (low priority)

- List-based greedy ≡ definitional greedy. Write B1(i)'s greedy as a literal loop over the
  density-sorted list and prove it selects `AllocProblem.greedy`. So far this is only checked
  numerically: the two agree on 3,000 random rational instances.
