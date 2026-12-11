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
| Lemma 0 (covariance concentration), probabilistic part | `lemma0` (c_K = `lemma0Const`·K⁴), deterministic core `lemma0_det` | 3 | proved from `SampleCovBound` (`Prob/Lemma0.lean`) |
| Lemma 0, deterministic consequence (½‖A‖_Σ² ≤ ‖A‖_Σ̂² ≤ 3/2‖A‖_Σ²) | `wSq_sandwich` | 1 | proved |
| Lemma 1: min over rank ≤ r of R(Δ) = T(r), attained at [M\*]_r Σ^{-1/2} | `lemma1`, `lemma1_attained` (any R with RRᵀ = Σ); `lemma1_sqrt` (R = Σ^{1/2}) | 2 | proved (`PartA/Lemma1.lean`, `PartB/SqrtCorollaries.lean`) |
| Lemma 1: tail bound T(r) ≤ C²r^{1−2α}/(2α−1), via ∑_{i>r} i^{−2α} ≤ r^{1−2α}/(2α−1) | `sum_rpow_tail_le` (`PartA/PowerTail.lean`), `tailSq_le_of_powerLaw`, `lemma1_tail` | 2 | proved |
| Lemma 2, Step 1 (basic inequality); Steps 3–4 shared with B.2 | `oracle_core` (`frobSq_sub_eq`, `frobSq_mul_transpose`) | 3 | proved (`PartA/Lemma2Det.lean`) |
| Lemma 2, Step 2 (deterministic part) | `frobInner_le_sqrt_rank` | 1 | proved |
| Lemma 2, Step 2: Q with orthonormal columns spanning col(X); ⟨E, XUᵀ⟩ = ⟨G, V⟩ ≤ √(2r)‖G‖‖V‖_F; rank(Δ̂ − Δ_r) ≤ 2r | `exists_orthonormal_colspace`, `lemma2_det`, `rank_add_le`, `rank_sub_le` | 3 | proved |
| Lemma 2, Step 2: G = QᵀE has iid N(0, σ²) entries (rotation invariance) | `map_toMatL2_stdGaussMatrix`, `map_transpose_mul_stdGaussMatrix`, `hasLaw_transpose_mul` | 3 | proved (`Prob/GaussianMatrix.lean`) |
| Lemma 2, Step 2: ‖G‖_op ≤ σ(√d₁+√d₂+√(2log(1/δ))) w.p. 1−δ | `Hyp.GaussianOpNormBound` (one-sided; H2) | 3 | hypothesis |
| Lemma 2, Step 3 (a² ≤ b² + 2λ(a+b) ⇒ a² ≤ 4b² + 6λ²) | `quadratic_step` (no sign conditions needed) | 2 | proved (`PartA/QuadraticStep.lean`) |
| Lemma 2 (statement: on ℰ₀, w.p. ≥ 1−δ over the noise, every minimizer obeys R ≤ 12T(r) + 72σ²rD_δ/n) | `lemma2` (any R with RRᵀ = Σ), `lemma2_sqrt` (R = Σ^{1/2}) | 3 | proved from `GaussianOpNormBound` (`Prob/Lemma2.lean`) |
| Lemma 2 with c = 3072 in place of 72, as the L = 1 case of Lemma B.2 (no hypotheses) | `lemma2_viaB2` (form 12T(r) + 3072σ²(r(d₁+d₂) + log(1/δ))/n), `lemma2_viaB2_Ddelta` (form 12T(r) + 3072σ²rD_δ/n, r ≥ 1) | 3 | proved (`Prob/Lemma2ViaB2.lean`) |
| Lemma 2 / Theorem A(i) combined with Lemma 0 (1 − 2δ overall, design and noise jointly) | `theoremA_i_joint` (constant 144; + `GaussianOpNormBound`), `theoremA_i_joint_uncond` (constant 6144); `joint_of_cond`, `model_joint`, `DesignModel` | 3 | proved from `SampleCovBound` (`Prob/Joint.lean`, `Prob/EndToEnd.lean`) |
| Theorem A(i), as an implication from Lemma 2's bound (constant 12/(2α−1) + 144) | `theoremA_i`; shared rank-choice calculation `RankChoice.tail_at_ceil_le`, `ceil_le_two_mul`, `floor_mul_rho` | 2 | proved (`PartA/TheoremAi.lean`, `PartA/RankChoice.lean`) |
| Theorem A(i), any estimation constant c (gives 12/(2α−1) + 2c) | `theoremA_i_gen` (`theoremA_i` is its c = 72 case) | 2 | proved (`PartA/TheoremAi.lean`) |
| Theorem A(i) end-to-end, conditional on ℰ₀: w.p. ≥ 1−δ over the noise, every rank-r̄ minimizer obeys the rate | `theoremA_i_cond`, `theoremA_i_cond_sqrt` (constant 12/(2α−1) + 144); `theoremA_i_uncond`, `theoremA_i_uncond_sqrt` (constant 12/(2α−1) + 6144) | 3 | `_cond`: proved from `GaussianOpNormBound`; `_uncond`: proved (`Prob/TheoremAiProb.lean`) |
| Theorem A(i), boundary cases ρ < 1, ρ > min(d₁,d₂) − 1 | — | — | out of scope (not requested) |
| Lemma 3 (Grassmannian packing; WLOG c₁ ≤ 8, D4) | `Hyp.GrassmannianPacking` | 4 | hypothesis (H5) |
| Fano's inequality, standard testing form (D3) | `Hyp.Fano` | 4 | hypothesis (H6); discharge not attempted past the assessment (H6) |
| Theorem A(ii), Step 1 (whitening: R(Δ̂) = ‖M̂ − M\*‖_F² with M̂ = Δ̂R, M\* = Δ\*R) | `designLaw`, `designLaw_eq`, `risk_eq_whitened` | 4 | proved (`Lower/TheoremAii.lean`) |
| Theorem A(ii), Steps 2–3 (M_j = εU_jVᵀ or its transpose; σᵢ ≤ ε, rank ≤ r; ½c₀ε√r ≤ ‖M_j − M_k‖_F ≤ 2ε√r) | `exists_packing_family`, `firstCols_orthonormal`, `msv_smul_mul_transpose_le` | 4 | proved from `GrassmannianPacking` (`Lower/PackingFamily.lean`) |
| Theorem A(ii), Step 4 (KL = n‖M_j − M_k‖_F²/(2σ²)) | `stdGaussMatrix_map_add` (Cameron–Martin), `klDiv_shiftLaw` (equality), `klDiv_dataLaw_le` (data processing) | 4 | proved, no hypotheses (`Lower/GaussianShift.lean`, `Lower/GaussianKL.lean`) |
| Theorem A(ii), Step 5 (Fano ⇒ some j has E_j‖M̂ − M_j‖_F² ≥ s²/2) | `fano_estimation` (nearest-point test + Markov), `exists_le_of_avg_le` | 4 | proved from `Fano` (`Lower/FanoEstimation.lean`) |
| Theorem A(ii), Steps 2–6 packaged (family, KL bound, ratio ≤ ½, rate) | `aii_family`; arithmetic `aii_membership`, `aii_rate`; reindexing `msv_reindex`, `frob_reindex_sub` | 4 | proved from `GrassmannianPacking` (`Lower/AiiFamily.lean`) |
| **Theorem A(ii)** (c = c₀²c₁/512, c′ = 8/c₁, d₀ = 8 log 2/c₁) | `theoremA_ii` (any invertible R), `theoremA_ii_sqrt` (R = Σ^{1/2}) | 4 | proved from `GrassmannianPacking` + `Fano` |
| Remarks: sub-Gaussian noise, RSC regime n ≪ d₁ | — | — | out of scope |

## Part B

| Paper item | Lean declaration(s) | Phase | Status |
|---|---|---|---|
| Risk split (block-diagonal Σ) | `wSq_blockDiagonal` (blocks `blk`, `stack`) | 2 | proved (`PartB/LemmaB1.lean`) |
| Lemma B.1 (approximation splits by layer) | `lemmaB1`, `lemmaB1_attained`; `lemmaB1_sqrt` (R_ℓ = Σ_ℓ^{1/2}); tail bound per block via `lemma1_tail` | 2 | proved |
| Lemma B.N: unit-ball net of ℝ^{L₊} of size (3/ε')^{L₊} inside the ball (volumetric) | `card_le_of_separated`, `exists_ball_net` | 3 | proved (`Prob/BallNet.lean`) |
| Lemma B.N (block-rank net) | `lemmaBN_card` (cardinality over active blocks), `lemmaBN` (paper's log form); unconditional: `lemmaBN_card_uncond`, `lemmaBN_uncond` | 3 | proved (`LowRankNet` discharged) (`Prob/LemmaBN.lean`) |
| Lemma B.2, Step 2 (whitened process H; ⟨E, XUᵀ⟩ = ⟨H, UΣ^{1/2}⟩; ⟨H,V⟩ ~ N(0, ≤ 3/2 σ²n‖V‖²)) | `whiteNoise`, `frobInner_noise_eq`, `map_frobInner_stdGaussMatrix`, `hasLaw_frobInner` | 3 | proved |
| Lemma B.2, Steps 1, 2, 5 (deterministic) | `lemmaB2_det` (via `oracle_core`) | 3 | proved (`Prob/LemmaB2Det.lean`) |
| Lemma B.2, Step 3 (net to set, φ ≤ 4/3 max; SVD top/bottom split) | `net_to_set`, `exists_rank_split`, `rank_sub_trunc_le` | 3 | proved |
| Lemma B.2, Step 4 (Gaussian maximum over the net; log|𝒩| ≤ (4 log 144 + log 48)|r|_w ≤ 24|r|_w) | `gaussianMaxBound_holds`, `log_net_card_le`, `log48_add_four_log144_le` | 3 | proved |
| Lemma B.2 (oracle inequality, c₂ = 3072) | `lemmaB2`, `lemmaB2_bad` (bad-event form), `lemmaB2_bad_unif` (one bad set for all Δ\*), `lemmaB2_sqrt`; unconditional: `lemmaB2_uncond`, `lemmaB2_sqrt_uncond`, `lemmaB2_bad_unif_uncond` | 3 | proved (`LowRankNet` discharged) (`Prob/LemmaB2.lean`) |
| B1 setup: F, items, values, densities, greedy order; Step 1 (F = const − value of a prefix selection) | `AllocProblem`, `AllocProblem.F_eq`, `AllocProblem.key` | 2 | proved (`Alloc/Defs.lean`) |
| B1(i) greedy rule ("take while it fits, stop at the first that does not") | `AllocProblem.greedy`, `rej`, `μ`, `vRej`, `rG`; prefix structure `greedy_mem_iff`; `cost_rG_le`; `lt_cost_rG_add_w_rej`; `rej_eq` | 2 | proved (`Alloc/Greedy.lean`) |
| B1(i) Step 3: LP relaxation / fractional knapsack (Dantzig) | `fractional_knapsack_le`, `fractional_knapsack_le_capacity` (weak duality with the price μ) | 2 | proved (`Alloc/Knapsack.lean`) |
| B1(i) Step 2 (prefix constraint is free) | subsumed: rank vectors are 0/1 selections, bounded by `selVal_le` | 2 | proved |
| B1(i).1 threshold form, and without ties | `B1i_threshold`, `B1i_threshold_noTies` | 2 | proved (`Alloc/TheoremB1i.lean`) |
| B1(i).2 exact at the budget it uses | `B1i_exact` | 2 | proved |
| B1(i).3 within v_rej at P; v_rej ≤ s² of one direction | `B1i_near`, `vRej_le` | 2 | proved |
| B1(i).4 non-binding budget | `B1i_nonbinding` | 2 | proved |
| Theorem B1(i), final risk display (R(Δ̂_{r^G}) ≤ 12(F(r) + v_rej) + c₂σ²log(1/δ)/n for every r ∈ ℛ_P) | `B1i_risk` (on ℰ₀, 1 − δ), `B1i_risk_joint` (1 − 2δ); `matProblem`, `lemmaB2_F` | 3 | proved (`Prob/B1Risk.lean`; joint from `SampleCovBound`, `Prob/EndToEnd.lean`) |
| B1(ii) envelope setup; exact counts ρ_ℓ(τ) = min(m,⌊x⌋), ρ⁺_ℓ(τ) = min(m,⌈x⌉−1) (D1 ii-a) | `Envelope`, `Envelope.toProblem`, `card_le_energy`, `card_lt_energy` | 2 | proved (`Alloc/Envelope.lean`) |
| B1(ii) budget root: g non-increasing and continuous, g(τ̄) ≤ P, g(τ_P) = P if τ_P > 0 | `g_anti`, `g_continuousAt`, `tendsto_g`, `g_le_of_τP_le`, `g_τP_eq` | 2 | proved (`Alloc/BudgetRoot.lean`) |
| B1(ii) proof of items 2–3: items at density ≥ τ̄ come first and all fit | `mem_greedy_of_ge` | 2 | proved (`Alloc/TheoremB1ii.lean`) |
| B1(ii) item 1 (r^E = ρ(τ\*) up to ties) | `B1ii_item1` (sandwich), `B1ii_item1_eq` (equality when no direction sits at τ\*, paper form), `B1ii_item1_noTies` (= ρ⁺(τ\*)); D8 resolved | 2 | proved |
| B1(ii) item 2 (β ≤ τ\* ≤ τ̄) | `B1ii_item2` | 2 | proved |
| B1(ii) item 3 (r^E ≥ ρ̃; ρ̃ = ρ(τ_P) if τ_P > β, ρ⁺(β) otherwise) | `B1ii_item3` (`rhoTilde`, `rhoTilde_of_lt`, `rhoTilde_of_le`; helpers `B1ii_item3_rhoPlus`, `B1ii_item3_floor`) | 2 | proved (D6) |
| B1(ii) item 4 (∑ w(r^E − ρ̃) < ∑ w; r^E = ρ̃ if τ_P ≤ β) | `B1ii_item4` (helpers `B1ii_item4_rhoPlus`, `B1ii_item4_floor`) | 2 | proved (D6, D7) |
| B1(ii) common-α closed form of the continuous solution | `B1ii_commonAlpha` | 2 | proved |
| Theorem B1(iii), upper bound, deterministic part: Step 1 F̄(r⁰) ≤ K_αU₀; Step 2 min(r^P, r⁰) trick; F̄(r^E) ≤ A_P + K_αU₀ + v̄_rej | `Envelope.layer_r0_le`, `Envelope.F_r0_le`, `AllocProblem.F_min_le`, `Envelope.B1iii_upper`, `B1iii_upper_max` (K_α with the max) | 2 | proved (`Alloc/TheoremB1iiiUpper.lean`) |
| Theorem B1(iii), upper bound, risk form (with Lemma B.2, F ≤ F̄) | `B1iii_upper_risk` (on ℰ₀, 1 − δ), `B1iii_upper_risk_joint` (1 − 2δ); `F_le_of_energy_le` | 3 | proved per Δ\* (official form, C6) (`Prob/B1Risk.lean`, `Prob/EndToEnd.lean`); uniform over 𝒜 with coupled noise, conditional on ℰ₀: `B1iii_upper_risk_unif` via `lemmaB2_bad_unif_uncond` |
| Theorem B1(iii), approximation floor (envelope target Δ̄\* ∈ 𝒜; R(Δ̂) ≥ A_P surely, Lemma B.1) | `B1iii_approx_floor`; envelope block `envBlock`, `diagMat`, `msv_diagMat_le`, `le_msv_diagMat`, `tail_le_mtailSq_envBlock` | 4 | proved, no hypotheses (`Lower/DiagSV.lean`, `Lower/B1iiiLower.lean`) |
| Theorem B1(iii), estimation floor (product prior; Fano per layer on the layer's slice; average over the other indices; d′_ℓ ≥ w_ℓ/2, (½)^{1−γ} ≥ ½) | `B1iii_est_floor`; `splitIdx`, `sum_splitIdx` | 4 | proved from `GrassmannianPacking` + `Fano` |
| **Theorem B1(iii), lower bound** (≥ max(A_P, (c/2)U₀) for estimators in 𝔈_P) | `B1iii_lower`, `B1iii_lower_sqrt` | 4 | proved from `GrassmannianPacking` + `Fano` |
| Theorem B2 Hölder steps with equality: two-point weighted AM-GM; tangent bound for t^{−p} | `amgm2_le`, `amgm2_eq_iff`, `tangent_le`, `tangent_eq_iff` | 2 | proved (`Alloc/WeightedAMGM.lean`) |
| Theorem B2, item 1 (Φ_opt, attained exactly at r ∝ (a/w)^γ); link to B1(ii) | `PowerAlloc.B2_item1`, `B2_item1_prop`, `rOpt_eq_B1ii` | 2 | proved (`Alloc/TheoremB2.lean`) |
| Theorem B2, item 2 (uniform split) | `B2_item2` | 2 | proved |
| Theorem B2, item 3 (ratio ≥ 1, equality iff a ∝ w) | `S_le`, `B2_item3`, `B2_item3_ratio` | 2 | proved |
| Theorem B2, item 4 (gap in the total bound) | `B2_item4` | 2 | proved |
| Proposition B4, Step 1 (pilot error, η_ℓ² ≤ 27σ²w_ℓ/n = (27/256)βw_ℓ w.p. ≥ 1 − δ on ℰ₀) | `B4_step1`, `B4_step1_bad`; algebra `pilotN_eq`, `pilotY_quad_le`, `msv_pilotY_le`, `pilotY_posDef`, `msv_noise_le` | 3 | proved from `GaussianOpNormBound` (`PartB/PilotAlgebra.lean`, `Prob/B4Pilot.lean`) |
| Proposition B4, Step 2 (spectrum sandwich) | `pilot_spectrum_sandwich`; `pilot_spectrum_sandwich_sqrt` (paper's G = Σ^{-1/2}Σ̂^{1/2}) | 2 | proved (`PartB/PilotSpectrum.lean`) |
| Proposition B4, Step 3 → item 1: F(r̂) ≤ 4·min F, min F = ∑∑ min(s², βw) (given η_ℓ² ≤ (27/256)βw_ℓ) | `pilot_term_le`, `AllocProblem.F_isLeast`, `B4_item1`; with Step 2 discharged: `B4_item1_matrix`, `B4_item1_sqrt` | 2 | proved (`PartB/PilotRule.lean`) |
| Proposition B4, Step 4 (weighted union bound, 2.1δ; 1/(1−x) ≤ e^{2x}; e^{2/e} < 2.1) | `B4_step4`, `B4_step4_sqrt`, unconditional `B4_step4_uncond`, `B4_step4_sqrt_uncond`, `sum_exp_neg_wcount_le`, `inv_one_sub_le_exp_two_mul`, `exp_two_div_e_lt` | 3 | proved (`LowRankNet` discharged) (`Prob/B4Step4.lean`) |
| Proposition B4, items 1–2 on ℰ₀ (w.p. ≥ 1 − 3.1δ over the noise) | `B4_cond`, `B4_cond_bad`, `pilotRank`, `pilotM_eq`, `pilotG_quad`, `B4_step4_bad` | 3 | proved from `GaussianOpNormBound` (`Prob/B4Pilot.lean`) |
| Proposition B4, items 1–2 end to end (1 − 4.1δ ≤ 1 − 5δ) | `B4_joint`, `B4_joint_5δ`; measurability `msv_eq_of_transpose_mul_eq`, `msv_pilotM`, `measurable_pilotRank`, `measurableSet_B4_event` | 3 | proved from `SampleCovBound` + `GaussianOpNormBound` (`Prob/B4Joint.lean`) |
| `LowRankNet` discharge: subset-of-ball nets (any norm), isometry and operator-norm bounds, Stiefel factor `X = XVVᵀ` | `exists_net_of_subset_ball`, `norm_toEuclideanLin_of_orthonormal`, `frobSq_mul_transpose_le_opNorm`, `exists_stiefel_factor`, `lowRankNet_holds` | 3 | proved (`Prob/LowRankNet.lean`) |

## Hypotheses (`LoraRank/Hypotheses.lean`)

| Hypothesis | Source | Used by | Status |
|---|---|---|---|
| `Hyp.SampleCovBound` | Vershynin, *HDP*, Thm 4.6.1 (∃ absolute C) | `lemma0`, `model_joint`, all `_joint` theorems | hypothesis (H1); not to be discharged (user decision) |
| `Hyp.GaussianOpNormBound` | Vershynin 2010, Thm 5.32 + Prop 5.34 (proof of Cor 5.35), one-sided | `lemma2`, `lemma2_sqrt`, `theoremA_i_cond`, `theoremA_i_cond_sqrt` | hypothesis (H2); bypassed (with 3072 for 72) by `lemma2_viaB2` |
| `Hyp.LowRankNet` | Candès–Plan 2011, Lemma 3.1, net inside S_r, ε ∈ (0,1] | `lemmaBN_card`, `lemmaBN`, `lemmaB2*`, `B4_step4*` (superseded by the `_uncond` forms, which alone are listed in `main_theorems.txt`) | **discharged** (`lowRankNet_holds`, H3) |
| `Hyp.GaussianMaxBound` | union bound + Gaussian Chernoff | — | **discharged** (`gaussianMaxBound_holds`, H4) |
| `Hyp.GrassmannianPacking` | Pajor 1998, Prop. 8 (Szarek 1982), lower bound at q = 2 read through a maximal separated set; WLOG c₁ ≤ 8 | `exists_packing_family`, `aii_family`, `theoremA_ii*`, `B1iii_est_floor`, `B1iii_lower*` | hypothesis (H5) |
| `Hyp.Fano` | Wainwright 2019, Prop. 15.12 + (15.34); Yu 1997, Lemma 3 | `fano_estimation`, `theoremA_ii*`, `B1iii_est_floor`, `B1iii_lower*` | hypothesis (H6) |

The per-theorem list is generated by `scripts/check_axioms.py` into `scripts/hypothesis_report.txt`.

## Backlog (low priority)

- List-based greedy ≡ definitional greedy. Write B1(i)'s greedy as a literal loop over the
  density-sorted list and prove it selects `AllocProblem.greedy`. So far this is only checked
  numerically: the two agree on 3,000 random rational instances.
