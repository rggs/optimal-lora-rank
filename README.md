# Choosing LoRA ranks: experiments

Code for three experiments that test the rank-selection theory:

- **E1** (Part A): on a single synthetic layer, the best rank is `#{i : s_i² > cσ²(d_in+d_out)/n}`, where s are
  the singular values of the *weighted* matrix `Δ*Σ^{1/2}`.
- **E2** (Part B): with several layers and a parameter budget, the best allocation is greedy in `s²/w`.
  Theorem B2 gives the loss ratio of uniform rank to the optimal allocation.
- **E3**: real LoRA on roberta-base (GLUE), with Qwen2.5-0.5B on GSM8K as an option. Ranks are allocated from
  pilot spectra and compared against uniform rank, a gradient-at-init proxy, and AdaLoRA.

Every run is driven by a YAML config in `configs/`, uses fixed seeds, and writes CSVs (plus PNGs) to `results/`.

## Setup

```bash
uv sync            # Python 3.13, torch (CUDA wheels), transformers, peft, datasets
uv run pytest      # 117 tests, ~10 s (the E3 component tests need a CUDA GPU)
```

## Layout

```
src/optimal_lora_rank/
  rrr.py         closed-form reduced-rank regression, exact population risk, block-rank ERM (BCD)
  allocation.py  greedy s²/w allocator, uniform, envelope closed form, random, B2 formula, Part A predictors
  synthetic.py   Gaussian problems with a prescribed spectrum for Δ*Σ^{1/2}
  spectra.py     forward-hook second moments Σ̂, output-gradient Fisher F_out (K-FAC), gradient at init,
                 weighted spectra, power-law fits
  data.py        GLUE / GSM8K loading, subsampling, collation
  models.py      target-module discovery, LoRA with per-module ranks (peft rank_pattern), AdaLoRA
  training.py    the single training recipe (AdamW, warmup + linear decay, bf16 autocast, early stopping)
  e1.py e2.py e3.py   experiment drivers;   plots.py   all figures, read from the CSVs
configs/   e1.yaml  e2.yaml  e3_roberta.yaml  e3_qwen.yaml
scripts/   run_e1.sh  run_e2.sh  run_e3.sh
tests/     test_allocation.py  test_rrr.py  test_e3_components.py
```

Any config value can be overridden from the command line, e.g.
`uv run python -m optimal_lora_rank.e1 --set seeds=[0] ns=[500,1000]`. The scripts pass their extra arguments
through as overrides.

## Reproducing each figure

| Command | Output (in `results/…`) | What it shows |
|---|---|---|
| `scripts/run_e1.sh` | `e1/e1_best_rank_vs_n.png` | best rank vs n (log-log); fitted slope vs the threshold rule's slope and vs 1/(2α) |
| | `e1/e1_pred_vs_best.png` | predicted vs best rank; c is fit once on α=1 and tested on α=0.75 and 1.5; weighted and unweighted spectrum |
| | `e1/e1_risk_ratio.png` | risk at the predicted rank / risk at the oracle best rank |
| | `e1/e1_weighted_vs_unweighted.png` | risk vs r: RRR vs truncated SVD of Δ̂_OLS, and noise-free truncation of Δ*Σ^{1/2} vs Δ* |
| | `e1/{curves,summary,slopes}.csv`, `calibration.json` | raw risk curves, per-run summary, slopes, fitted c |
| `scripts/run_e2.sh` | `e2/e2_allocations.png` | risk / oracle-greedy risk for 6 allocation rules at 10/25/50% budgets (`pilot_debiased_naive` and `pilot_debiased` are in `allocations.csv` only) |
| | `e2/e2_b2_ratio.png` | measured uniform/greedy risk ratio vs the B2 formula, as heterogeneity varies |
| | `e2/{allocations,hetero}.csv` | per-run ranks, parameter counts, risks |
| `scripts/run_e3.sh` | `e3/roberta/e3_c2_over_w.png` | C_ℓ²/w_ℓ across modules (uniform rank is optimal iff this is flat) |
| | `e3/roberta/e3_alpha_hist.png` | distribution of the fitted α_ℓ |
| | `e3/roberta/e3_rank_sweep.png` | uniform-rank sweep, cross-entropy (top) and score (bottom), with the Part A predicted rank and the flat-region onset marked |
| | `e3/roberta/e3_pred_vs_best.png` | Part A predicted rank vs the onset of the flat region of the sweep |
| | `e3/roberta/e3_flat_region.png` | does Part A predict the flat region? CE vs rank, and the share of above-noise-floor pilot energy left beyond each rank |
| | `e3/roberta/e3_focus_n500_b2.png` | **focus:** every method at n = 500 and budget 2, each seed shown, CE and score (AdaLoRA: score only) |
| | `e3/roberta/e3_allocations_b{2,8,32}.png` | the eight allocation methods at each budget, CE and score, mean ± std over seeds (× = collapsed run, kept; AdaLoRA in the score row only) |
| | `e3/roberta/e3_ce_vs_params.png`, `e3_score_vs_params.png` | CE / score vs **actual** trainable parameter count, every method; the uniform sweep traces a curve |
| | `e3/roberta/e3_weighting.png` | ΔW vs ΔW·Σ̂^{1/2} and G vs G·Σ̂^{-1/2}: effective ranks and top-k output-subspace overlap per module |
| | `e3/roberta/e3_weighting_alloc.png` | how much the greedy allocation changes between weighted, raw and gradient spectra |
| | `e3/roberta/e3_stability.png` | pilot C² and α fitted on two disjoint halves of the data |
| | `e3/roberta/summary.csv` | validation CE and score, mean ± std over seeds, and collapse count, for every (task, n, method, rank) |
| | `methods_vs_uniform.csv` | each method − uniform (and `adalora_ranks` − `adalora`), paired by (task, n, budget, seed): ΔCE, win rates, Δscore, collapses; overall, per n, per budget. `ce_comparable = False` marks AdaLoRA rows (score only) |
| | `e3/roberta/e3_predicted_gain.png`, `predicted_gain.csv`, `predicted_gain_corr.csv` | predicted gain F(uniform)/F(greedy) from the pilot spectra (weighted, raw, K-FAC) and noise floor vs the measured CE gain, per (task, n, budget); correlations with permutation p-values. Every row is repeated at floor scales 1, 1/4, 1/16 (`floor_scale`); the figure shows scale 1 |
| | `floor_capture.csv`, `floor_capture_summary.csv` | per module and floor scale: Part A r*, above-floor energy, and the share of it that budget 2 captures (uniform and greedy) |
| | `outlier_share.csv`, `pilot_vs_raw_modules.csv`, `outlier_vs_loss.csv` | share of rank and parameters in outlier-dominated modules per method (including the untrained `grad_greedy_kfac`); `pilot_greedy` vs `pilot_greedy_raw` vs `pilot_greedy_kfac` ranks per module; outlier tilt vs ΔCE |
| | `collapses.csv` | collapsed runs per method (LR tuning runs are in `lr_sweep*.csv`) |
| | `rank_prediction.csv`, `rank_prediction_heldout.csv`, `flat_region.csv` | Part A rank prediction per (task, n), held-out error and CE regret, and the flat-region check |
| | `sigma.csv` | Σ̂ per module: λ_max, λ_min, ε, condition number before and after damping |
| | `adalora_search.csv` | every AdaLoRA budget-search attempt (triplet budget → parameter count) |
| | `weighting.csv`, `weighting_alloc.csv` | the per-module numbers behind the two weighting figures |
| | `e3/roberta/e3_grad_eps.png`, `grad_eps_alloc.csv`, `sigma_outliers.csv` | G·Σ̂^{-1/2} allocation overlap across ε values; share of tr(Σ̂) in the top-1/top-5 eigen-directions |
| | `e3/roberta/e3_kfac_alloc.png`, `kfac_fout.csv` | allocation overlap of the K-FAC spectra with the one-sided ones, against the pilot re-run baseline; per-module F_out top-1/top-5 trace share, damped condition number, and the re-run's spectrum reproduction error |
| | `runs.csv`, `fits.csv`, `stability*.csv`, `lr*.json`, `lr_sweep*.csv` | raw logs |
| `QWEN=1 scripts/run_e3.sh` | the same files under `e3/qwen/` | Qwen2.5-0.5B on GSM8K |

To redraw figures without rerunning: `uv run python -m optimal_lora_rank.plots {e1,e2,e3} --dir <results dir>`.

E3 stages can also be run one at a time:
`uv run python -m optimal_lora_rank.e3 --config configs/e3_roberta.yaml --stage {lr,pilot,kfac,alloc,sweep,stability,eps,analyze}`.
Each stage skips runs already in `runs.csv` and reuses the pilot caches in `spectra/`.

## Compute

Hardware: one RTX 5070 Ti (16 GB), not the 24 GB the spec assumed.

| Experiment | Runs | Wall clock |
|---|---|---|
| E1 | 2 bases × 3 α × 5 seeds × 6 n | 13 s on an idle machine (48 min when rerun next to E3 and another CPU-heavy job) |
| E2 | 5 seeds × 3 n × 3 budgets × 10 allocations + 21 B2 runs | 1 min 45 s idle with 7 allocations (35 min for the final 10-allocation run, next to E3) |
| E3 roberta | LR tuning (2 families × 4 LRs × 3 ranks × 3 seeds = 72 runs) + 9 full-FT pilots + 3 half-data pilot pairs + 3 tasks × 3 n × 3 seeds × (6 methods × 3 budgets + 8-rank sweep), minus duplicates = 702 runs, plus 112 aborted AdaLoRA budget-search attempts; then the `adalora_ranks` control (3 × 3 × 3 seeds × 3 budgets = 81 runs); then the `kfac` stage (9 pilot re-runs with backward hooks) and `pilot_greedy_kfac` (81 runs) | 7 h 42 min (`results/logs/e3_roberta.log`) + 35 min for the control (`results/logs/e3_adalora_ranks.log`) + 13 min for `kfac` (`e3_kfac.log`) + 37 min for `pilot_greedy_kfac` (`e3_kfac_train.log`); the archived first run took 7 h 0 min |
| E3 Qwen | the same structure, 1 task | not run (est. 1–2 GPU-days) |

E1 and E2 are float64 NumPy on small matrices (BCD is thousands of tiny eigendecompositions), so they run on
the CPU: a consumer GPU does float64 at 1/64 rate, and float32 would blur the exact-risk comparisons.

## Deviations from the spec, and choices the spec left open

**Hardware**
- The GPU has 16 GB, not 24 GB. Qwen's full fine-tune pilot (fp32 weights + grads + AdamW ≈ 8 GB) uses gradient
  checkpointing with batch size 8. roberta-base needs no special handling.

**E1**
- **C is chosen per α by a rule** (`e1.choose_C`, `C: auto`). With threshold constant c₀, the predicted rank
  r*(n) = #{i : C² i^{-2α} > c₀σ²(d_in+d_out)/n} must lie in [2, d/4] = [2, 32] (d = min(d_in, d_out) = 128)
  at every n in the grid. C_α centres the continuous r*(n) = (C²n/(c₀σ²w))^{1/(2α)} geometrically in that
  range at the geometric middle of the n grid: r*(√(n_min·n_max)) = √(2·32) = 8, i.e.
  C_α = 8^α·√(c₀σ²(d_in+d_out)/√(n_min·n_max)). c₀ = 1.43 is the c fitted on α = 1 in the first full run
  (c is a property of the RRR risk, not of C, and is refit every run). This gives C = 2.10 / 3.52 / 9.97 for
  α = 0.75 / 1 / 1.5 and r* ranges [2, 25], [3, 19], [4, 14]. The code refuses any C (automatic or given) that
  leaves the range, and `analyze` warns if a *calibrated* prediction does. With c₀ = 1 the rule held only for
  c = 1: at α = 0.75 the n grid spans a factor 32^{2/3} ≈ 10 of the 16 available, which leaves a factor ≈ √2
  of slack in c, and the fitted c = 1.43 gave r̂ = 1 at n = 500. In the current run all calibrated predictions
  lie in [2, 26] (fitted c = 1.46 aligned, 1.33 random). The reason for staying at r ≤ d/4: near full rank a
  rank-r matrix has r(d_in+d_out−r) degrees of freedom, not the r(d_in+d_out) the theory counts (an earlier
  shared C = 5 drove α = 0.75 to full rank at n ≥ 8k).
- **Two input-covariance bases.** In `random`, M*'s right singular vectors are independent of Σ's eigenbasis.
  Then s(Δ*) and s(Δ*Σ^{1/2}) have nearly the same shape, and the unweighted rule does just as well once its
  constant c is refit. In `aligned`, they are Σ's top eigenvectors, so s_i(Δ*) ∝ i^{-(α−β/2)} follows a different
  power law. This is the case where the theory says the weighted spectrum matters. In the full run the unweighted
  rule gets the n-scaling wrong there (slope 2.0 vs 0.82 measured at α=0.75) and costs 32% / 11% / 7% excess
  risk at α = 0.75 / 1 / 1.5, against ≤ 1.2% for the weighted rule.
- "Truncating the SVD of Δ* vs Δ*Σ^{1/2}" is reported three ways:
  - the rank predicted from each spectrum, each with its own c fit on the calibration α;
  - the estimators themselves: RRR (weighted) vs the truncated SVD of Δ̂_OLS;
  - noise-free truncation of each matrix.

  In the aligned basis the two noise-free truncations coincide, because the matrices share singular vectors.
- **How c is fit:** a grid search minimizing the mean |log((r̂+1)/(r*+1))| over all α=1 runs, separately for
  each basis.
- **Slopes** (`slopes.csv`; least-squares log-log fits over the six n, means over seeds):

  | basis | α | 1/(2α) | rule, continuous ρ | rule, integer r̂ = ⌊ρ⌋ | measured best rank |
  |---|---|---|---|---|---|
  | aligned | 0.75 | 0.667 | 0.667 | 0.736 | 0.819 |
  | aligned | 1.0 | 0.500 | 0.500 | 0.532 | 0.623 |
  | aligned | 1.5 | 0.333 | 0.333 | 0.361 | 0.433 |
  | random | 0.75 | 0.667 | 0.667 | 0.721 | 0.862 |
  | random | 1.0 | 0.500 | 0.500 | 0.543 | 0.639 |
  | random | 1.5 | 0.333 | 0.333 | 0.366 | 0.422 |

  The finite-grid slope exceeds 1/(2α) only because of integer rounding: the rule's continuous threshold
  crossing ρ (fitted c, before rounding) has slope exactly 1/(2α), but r̂ = ⌊ρ⌋ ≈ ρ − ½, and over
  r ∈ [2, 32] subtracting ½ steepens the log-log slope by ≈ ρ/(ρ − ½), most at the small-n end. The measured
  slope is steeper still, mainly because at n = 500 the oracle best rank is about 1 below the prediction for
  every α (e.g. 1.4 vs 2 at α = 0.75); without n = 500 the measured and rounded-rule slopes agree to within
  0.01–0.03, except random α = 0.75 (0.68 vs 0.78). This costs little: the risk at the predicted rank is
  within 1.2% of the best rank's risk in every (basis, α).

**E2**
- "Full-rank parameter count" means the dense count Σ d_in,ℓ·d_out. Each budget is rounded to a multiple of
  Σ w_ℓ so that uniform rank spends it exactly. Without this, uniform rank loses up to Σw − 1 parameters to
  rounding, which biased the B2 comparison (measured ratio 1.2 at zero heterogeneity).
- The B2 sweep uses the budget of uniform rank 8 (≈ 21% of dense), with common α = 1. Heterogeneity is set by
  C_ℓ² = g·w_ℓ·h^{u_ℓ}, so C²/w spans a factor of h across layers.
- **Greedy allocator:** a direction that doesn't fit is skipped, and the allocator keeps going with smaller
  layers. This is exactly optimal when widths are equal, or when the budget falls at a breakpoint of the sorted
  s²/w list. With unequal widths at other budgets it is a near-optimal knapsack heuristic. The tests check both
  exact cases against brute force.
- The **envelope rule** allows a different α_ℓ per layer: it sets a common threshold τ and keeps
  r_ℓ = (C_ℓ²/(w_ℓτ))^{1/(2α_ℓ)}, solving for τ by bisection. With a common α this reduces to
  r_ℓ ∝ (C_ℓ²/w_ℓ)^{1/(2α)}. Ranks are then floored and topped up within the budget.
- **Block coordinate descent** starts from zero and stops when the relative decrease in the objective falls
  below `tol`, or after `max_iter` iterations. The iteration count is logged.
- **Pilot rule:** a joint full-rank OLS fit, then the spectrum of Δ̂_ℓ Σ̂_ℓ^{1/2} with Σ̂_ℓ = X_ℓᵀX_ℓ/n.
- **Debiased pilots** (`e2.debias`): ŝ_i² ← max(ŝ_i² − τ²(√d_ℓ + √d_out)², 0), the squared noise-bulk edge
  (`pilot_debias: gd` swaps in Gavish–Donoho optimal shrinkage, which gave the same allocations in every cell we
  checked). Three variants sit next to the plain pilot:
  - `pilot_debiased_naive`: τ² = σ̂²/n, the formula as specified;
  - `pilot_debiased`: τ² = σ̂²·tr([(XᵀX)^{-1}]_ℓℓ Σ̂_ℓ)/d_ℓ, the joint OLS fit's actual per-block noise level;
  - `pilot_debiased_stop`: the same, but directions shrunk to 0 are not allocated, so it may spend < P.

  The first two spend the full budget: once the debiased directions are exhausted, leftover budget follows
  the plain pilot's order. At n = 1000 with the 50% budget (median risk / oracle-greedy risk over 5 seeds):
  plain 1.300, debiased-naive 1.304, debiased 1.300, debiased-stop **0.803** (spending 46% of P). The naive
  noise level is ≈ 2× too small there, because the joint fit has Σd = 560 regressors at n = 1000
  (τ²_eff/τ²_naive = 1.8–2.2; 1.1–1.15 at n = 4000), so its edge removes almost nothing. With the correct
  level, debiasing finds signal for only ~46% of the budget. Forced to spend the rest, every pilot variant puts
  it on noise directions and lands at the same 1.30. The 1.30 gap is therefore not a spectrum-estimation error
  that debiasing can fix: the 50% budget exceeds what n = 1000 supports, and even the oracle allocation
  overfits (spending less beats it by 20%). This is Part A's non-binding regime, where the noise threshold,
  not the budget, should set the ranks. Elsewhere debiasing changes little (1.033 → 1.045 at n = 1000, 25%;
  ≤ 1.054 vs 1.048 at n = 4000, 50%; identical at n = 16000).
- **B2: formula vs exact discrete vs measured** (`hetero.csv`, `e2_b2_ratio.png`). The sweep uses a common
  α = 1 for every layer (`hetero.alpha`; the `common_alpha` column confirms it). Besides the B2 formula and the
  measured ERM risk ratio, we report the exact discrete ratio Σ_ℓ tail_ℓ(uniform) / Σ_ℓ tail_ℓ(r*) from the true
  spectra, with r* the exact optimal integer allocation (`allocation.exact_allocate`, a DP knapsack; greedy
  differs from it at h = 4, 16, 32 by one rank in two layers):

  | h | 1 | 2 | 4 | 8 | 16 | 32 | 64 |
  |---|---|---|---|---|---|---|---|
  | B2 formula | 1.000 | 1.011 | 1.045 | 1.101 | 1.179 | 1.279 | 1.398 |
  | exact discrete | 1.000 | 1.011 | 1.051 | 1.121 | 1.220 | 1.355 | 1.534 |
  | measured (greedy) | 1.000 | 1.011 | 1.048 | 1.117 | 1.199 | 1.331 | 1.516 |

  No (h, layer) has an optimal rank at a boundary (r ≤ 1 or r = m_ℓ): the extremes are r = 2 (layer 1 at
  h = 32, 64) and r = 20 (m_ℓ ≥ 32). The measured ratio follows the exact discrete one, and B2's shortfall at
  large h comes from the continuum approximation, not from boundaries. B2 replaces Σ_{i>r} i^{-2α} with
  ∫_r^∞ x^{-2α}dx = r^{1−2α}/(2α−1), which overstates small-rank tails (α = 1: 0.50 vs 0.39 at r = 2, 0.125 vs
  0.118 at r = 8). Uniform keeps r = 8 everywhere, while the optimum pushes low-C²/w layers down to r = 2–3, so
  the formula overstates the optimum's tail and understates the ratio.

**E3**
- **Tasks:** the third GLUE task is QNLI. MRPC has only 3,668 training examples, so its n = 8000 setting is
  capped at 3,168. The actual n is logged as `n_actual`.
- **Splits:** a 500-example dev set for early stopping is carved from the training split and kept disjoint from
  the n training examples. Reported metrics are on the official GLUE validation split. **The primary metric is
  cross-entropy** (mean NLL of the label); the task score (F1 for MRPC, accuracy otherwise) is secondary. The
  checkpoint kept from each run is the one with the lowest dev cross-entropy, and early stopping uses it too. Subsamples are fixed and nested across n (`data_seed`); seeds change initialization and data
  order only.
- **Methods** (all at the same parameter budget P = r_b·Σ_ℓ w_ℓ, for r_b ∈ {2, 8, 32}): `uniform`;
  `pilot_greedy` (greedy s²/w on s(ΔW·Σ̂^{1/2}), the theory's rule); `pilot_greedy_raw` (on s(ΔW), unweighted);
  `grad_greedy` (on s(G·Σ̂^{-1/2})); `grad_greedy_raw` (on s(G), the raw gradient at init); `adalora`; and
  `adalora_ranks`, a control: the final per-module ranks of the `adalora` run at the same (task, n, seed,
  budget), trained as plain rsLoRA under the shared protocol (LoRA LR, CE checkpoint selection). It separates
  AdaLoRA's allocation from its training (SVD parameterization, pruning schedule, 40× LR, late checkpoint).
  `pilot_greedy_kfac` (greedy on the two-sided s(F_out^{1/2}·ΔW·Σ̂^{1/2}), below) was added afterwards,
  because its allocation overlapped both `pilot_greedy` and `pilot_greedy_raw` by less than 70%.
  The spec did not fix the E3 budgets; we use three. The two unweighted variants are added
  to measure whether the Σ̂ weighting matters (see below).
- **n means training examples (sequences)**, not tokens, everywhere: the subsample size, the 1/n in the Part A
  rule, and the x-axes. Σ̂ is a per-token average, so a token count would rescale τ by tokens per example,
  which differs between tasks (≈ 14 for SST-2; see `n_eff` in `rank_prediction.csv`). The rank prediction is therefore also reported
  with n = training tokens (`unit = tokens` in `rank_prediction.csv`), each with its own calibrated τ.
- **Σ̂** is the mean of x xᵀ over all non-padding tokens at each target module's input, computed at the
  pretrained weights W0 during a bf16-autocast forward pass (accumulated in fp32).
- **Damping:** every weighted spectrum uses Σ̂ + εI with ε = 1e-4·tr(Σ̂)/d (`pilot.sigma_damp`), through an
  eigendecomposition of Σ̂ (float64, CPU): W·Q·diag((λ+ε)^p) has the singular values and left singular vectors
  of W(Σ̂+εI)^p. The condition numbers of Σ̂ and of Σ̂ + εI are logged per module in `sigma.csv`. They are very
  large for RoBERTa (medians over tasks, n and layers: 3×10⁴ for the attention.output input, 2×10⁶ for the
  q/k/v input, 6×10⁵ for the FFN-in input, 5×10⁷ for the FFN-out input), driven by the well-known outlier
  activation dimensions: the top eigen-direction alone carries ≈ 70% of tr(Σ̂) at the q/k/v and FFN-in inputs
  (top 5: 77–79%; `sigma_outliers.csv`, `e3_grad_eps.png`), versus 31% / 40% at the attention.output input and
  26% / 50% at the FFN-out input. ε = 1e-4·tr/d is of the order of λ_min, so it lowers the condition number by
  a median factor of only 1.36 (it matters most for FFN-out, 5×10⁷ → 6×10⁶).
- **Sensitivity of the G·Σ̂^{-1/2} proxy to ε** (`--stage eps`, no training): Σ̂ and G are recomputed at W0
  exactly as in the pilot, and the greedy allocation is redone with ε/(tr Σ̂/d) ∈ {1e-4, 1e-3, 1e-2}. Across
  all 9 (task, n) and the 3 budgets, any two of these allocations share ≥ 92.8% of their parameters (mean
  97–99.5%; Spearman ρ of the ranks ≥ 0.97), above the 80% bar we set for training an extra variant, so none
  was trained. Larger budgets change more modules' ranks by ±1 (up to 42% of modules between 1e-4 and 1e-2 at
  budget 32) without moving many parameters. The recomputed 1e-4 allocation reproduces the cached pilot
  allocation (≥ 99.8% overlap; the residue is GPU nondeterminism in G).
- **Gradient-at-init proxies:** both are run and reported. `grad_greedy` uses s(G·Σ̂^{-1/2}): for squared loss
  at initialization G = −Δ*Σ, so G·Σ^{-1/2} = −Δ*Σ^{1/2}, the weighted target. `grad_greedy_raw` uses s(G).
  (`pilot.grad_weighting_power: 0.5` gives the literal G·Σ̂^{1/2} instead.) G is the mean gradient over the
  training subsample at W0, which includes the randomly initialized classifier head (fixed seed).
- **Two-sided (K-FAC) weighting** (`--stage kfac`, `kfac_fout.csv`). Part A's Σ̂^{1/2} weights only the input
  side; under the K-FAC approximation the loss Hessian of a linear module is Σ_in ⊗ F_out, with F_out = E[g gᵀ]
  and g the gradient of the loss w.r.t. the module's output, per token. So the loss-weighted error of ΔW is
  ‖F_out^{1/2}·ΔW·Σ̂^{1/2}‖_F². F_out is collected with backward (tensor) hooks on each module's output, over the
  non-padding tokens, each per-token gradient scaled by the batch size (so it is the gradient of that token's
  sequence-mean loss, independent of batching), and damped like Σ̂ (ε = 1e-4·tr/d). Two versions: F_pilot,
  averaged over every step of the full fine-tune pilot (train mode, dropout on), and F_W0, from the same
  gradient pass at W0 that gives G (random head). The stage re-runs each pilot with the same seed and data, so
  ΔW is the same as the cached pilot's up to GPU nondeterminism (median relative error of the top 32 singular
  values 3%; the re-run allocations share 97–98% of parameters with the cached ones on average, minimum 90%,
  which is the noise floor for every overlap below). Spectra: `s_kfac` = s(F_pilot^{1/2}·ΔW·Σ̂^{1/2}) and the
  gradient analogue `s_grad_kfac` = s(F_W0^{-1/2}·G·Σ̂^{-1/2}) (for a quadratic loss at W0, G ≈ −F·Δ*·Σ, so this
  recovers F^{1/2}Δ*Σ^{1/2}). q/k/v share Σ̂ but each has its own F_out.
- **Weighting analysis** (`weighting.csv`, `e3_weighting*.png`): per module and (task, n), the effective rank
  exp(H(p)), p_i = s_i²/Σs², and the 90%-energy rank of ΔW vs ΔW·Σ̂^{1/2} and of G vs G·Σ̂^{-1/2}; the overlap
  ‖U_kᵀU'_k‖_F²/k of their top-k left singular subspaces (the output directions a rank-k B matrix spans; the
  Σ-optimal rank-k approximation of ΔW is U'_kU'_kᵀΔW) for k ∈ {1, 4, 8, 16, 32}; and, per budget, how much the
  greedy allocation changes (shared parameters / P, Spearman correlation of the per-module ranks, and the
  fraction of modules whose rank changes).
- **LoRA scaling is rsLoRA for every method:** the update is scaled by lora_alpha/√r_ℓ (lora_alpha = 16), so a
  module's update scale does not depend on the rank the allocator gives it. (With the standard alpha/r, a
  non-uniform allocation also changes each module's effective learning rate, which confounds the comparison.)
  peft's AdaLoRA scales by lora_alpha/init_r, so we pass lora_alpha·√init_r to get lora_alpha/√init_r.
  `lora.scaling: standard | proportional` restores alpha/r or a constant scale (alpha_ℓ ∝ r_ℓ).
- **AdaLoRA is matched to the parameter budget to within ±2%.** AdaLoRA budgets in kept singular-value
  triplets, not parameters, and prefers the narrow attention modules, so at target_r = r_b it uses only ~77–86%
  of P. We therefore search its total triplet budget K (peft's `target_r × #modules`, set directly on the rank
  allocator so it need not be a multiple of the module count): the allocation is frozen at step T − tfinal; if
  its parameter count Σ_ℓ r_ℓ(d_in + d_out + 1) misses P by more than 2%, the run is stopped at that step and
  restarted (same seed) with K corrected by interpolation, at most 6 attempts. The accepted K warm-starts the
  next seed, so most seeds need one attempt. Every attempt is logged in `adalora_search.csv`. init_r is
  2·r_b (`init_r_factor`, the paper uses 1.5×) to leave the search room above the native K. Checkpoints are only
  eligible for early stopping after the allocation is final.
- **AdaLoRA is compared on score only.** Because its checkpoint can only come from the last tfinal = 20% of
  training (after the allocation is frozen), and at its tuned LR it is over-confident there, its validation CE
  measures the checkpoint window, not the allocation (details under the results). Its CE is still logged, but
  every AdaLoRA comparison in `methods_vs_uniform.csv` carries `ce_comparable = False`. The `adalora_ranks`
  control uses the shared protocol, so its CE is comparable to the LoRA methods.
- Greedy allocations fill P to within one module width (≤ 0.3%); uniform is exact. `stage analyze` prints
  min/max params/P per method and flags any run outside ±2%.
- **Training recipe (every method, pilot included):** AdamW, linear warmup over the first 6% of steps then
  linear decay, gradient clipping at norm 1.0, bf16 autocast, evaluation on dev every 50 steps, patience 6.
- **Collapse detection:** a run is flagged `collapsed` if its dev accuracy at the first evaluation at or after
  half of its steps (the last one, if it stopped earlier) is at most the majority-class rate + 0.02. Collapsed
  runs are **kept** in every mean and comparison; `collapses.csv` and the `collapsed` column of
  `methods_vs_uniform.csv` count them per method.
- **Learning rates.** The full fine-tune pilot uses a fixed LR (2e-5 for RoBERTa, 1e-5 for Qwen), not tuned.
  LoRA and AdaLoRA are tuned **separately, on SST-2 only** (n = 2000; QNLI and MRPC are never used for tuning):
  every LR in the grid is run at ranks {2, 8, 128} (AdaLoRA: budget ranks) × seeds {0, 1, 2}. An LR with **any
  collapsed run is disqualified**; of the rest, the one with the highest mean dev score over the 9 runs wins.
  Grids: LoRA {5e-5, 1e-4, 2e-4, 3e-4}; AdaLoRA the same ×10, {5e-4, 1e-3, 2e-3, 3e-3}, because its singular
  values E start at zero and it barely moves at LoRA rates. The winning LR is then held fixed for every
  allocation, budget and sweep rank. The full table is in `lr.json` / `adalora_lr.json`.
- **Why the LRs were re-tuned (first run archived in `results/archive_lr5e-4/`).** The first full E3 run tuned
  the LoRA LR once, on one seed at rank 8, and picked 5e-4 (dev 0.926 vs 0.922 at 1e-4, within seed noise).
  Under rsLoRA the update grows with rank, and 5e-4 turned out to be too high above rank ~8: in the uniform
  sweep CE and score fell steadily with rank (e.g. MRPC n = 2000: 91.3 at r = 4, 82.6 at r = 128), and 22 of
  630 runs stuck at chance, almost all on QNLI and at high rank, and none of them AdaLoRA or `grad_greedy`. A
  25-minute check (`archive_lr5e-4/lr_diagnostic/`, QNLI and MRPC at n = 2000, 3 seeds) gave no collapses at
  1e-4 and a flat sweep from rank 2 to 128 (MRPC 89.9–91.1, QNLI 84.6–85.8). So the first run's allocation
  comparisons and rank prediction mostly measured stability at a too-high LR: the greedy allocations give a few
  modules very large ranks, exactly where 5e-4 fails. Its numbers are not used anywhere below.
- **The classifier head** (peft `modules_to_save`) is trained by every method and is not counted in the budget.
- **Part A prediction for real models:** σ² is unknown, so the uniform-rank prediction is
  r̂ = argmin_r Σ_ℓ Σ_{i>r} s_{ℓ,i}² + (τ/n)·r·Σ_ℓ w_ℓ over the swept ranks, with s the pilot spectrum of
  ΔW_ℓ·Σ̂_ℓ^{1/2}. For one layer this is exactly E1's rule #{s_i² > τw/n} with τ = cσ². The target is the
  **onset of the flat region** of the uniform sweep, not its argmin: the flat region is the set of swept ranks
  whose mean validation CE is within one standard error (over seeds) of the minimum, and r_flat is its smallest
  rank. (Once the LR is stable the sweep is close to flat at high rank, so the argmin is mostly noise.) As in
  E1, τ is calibrated once, on SST-2 at n = 2000 (the geometric middle of the τ interval that reproduces r_flat
  there), and tested on the 8 held-out (task, n). `rank_prediction_heldout.csv` reports the mean
  |log₂(r̂/r_flat)|, the fraction exact, the fraction of r̂ inside the flat region, and the CE regret.
- **Flat-region check** (`flat_region.csv`, `e3_flat_region.png`): with the same τ, direction i of module ℓ is
  above the noise floor iff s_{ℓ,i}² > τw_ℓ/n (Part A's per-module r*_ℓ). For each swept rank r we report the
  fraction of modules with r*_ℓ ≥ r and the share of the above-floor pilot energy that lies beyond r. Part A
  predicts that CE stops improving once that share is ≈ 0: `floor_rank` is the first swept rank ≥ the 90th
  percentile of r*_ℓ, and `flat_beyond_floor` says whether every swept rank from there on is in the flat region.
  Because the minimum of eight noisy means is biased low, that 1-SE test is strict; the main test is
  `flat_by_slope`: the OLS slope of per-run CE on log₂ r over the ranks ≥ `floor_rank` (one point per seed and
  rank) is within 2 standard errors of zero.
- **Which noise floor.** Every floor in the predicted-gain and floor-capture analyses is τ·w_ℓ/n with τ
  **calibrated on E3 itself** (SST-2, n = 2000, to its r_flat = 1; the smallest τ that predicts rank 1), one τ
  per spectrum: 0.0188 (weighted), 0.0079 (raw), 6.3e-6 (K-FAC), 79 (gradient K-FAC). It is not the theoretical
  256σ²/n (σ² is not defined for cross-entropy) and not E1's c. Because r_flat = 1 pins τ at the edge of its
  interval, the analyses are repeated with the floor at 1/4 and 1/16 of the calibrated value
  (`analysis.floor_scales`).
- **Predicted gain of greedy over uniform** (`predicted_gain.csv`): for each (task, n, budget), F(r) =
  Σ_ℓ Σ_{i>r_ℓ} s_{ℓ,i}² + β·Σ_ℓ r_ℓw_ℓ with β = τ/n, the Part A objective (approximation error plus the
  noise-floor price of each parameter). F(uniform)/F(greedy) is computed twice: from the weighted spectrum
  s(ΔW·Σ̂^{1/2}) for `pilot_greedy`, and from the raw s(ΔW) for `pilot_greedy_raw`, each with its own τ calibrated
  the same way (SST-2 n = 2000, to r_flat = 1: τ = 0.0188 weighted, 0.0079 raw). The allocations are the ones
  actually trained. The measured gains are uniform − greedy (CE) and greedy − uniform (score), paired by seed, so
  positive = greedy better. Correlations are over the 27 settings per spectrum, Pearson and Spearman, with
  two-sided permutation p-values (10,000 permutations). `tail_ratio` is the same ratio with β = 0. The same is
  done for `s_kfac` with `pilot_greedy_kfac`; every spectrum is also scored against every other method's
  allocation (`matched = False`), and `pooled` correlates over all methods at once.
- **Floor capture at budget 2** (`floor_capture*.csv`): per module, the above-floor energy Σ_{s_i² > τw/n} s_i²,
  and the share of it in the top 2 directions (uniform rank 2) or in the top r_ℓ (the greedy allocation at
  budget 2). Modules with no above-floor direction are counted but have no share.
- **Outlier diagnosis** (`outlier_share.csv`, `pilot_vs_raw_modules.csv`): a module is outlier-dominated if the top
  5 eigen-directions of its input Σ̂ hold more than 50% of tr(Σ̂) (`sigma_outliers.csv`). For every trained
  fixed-budget run, the share of total rank (and of parameters) in those modules, averaged over seeds; and the
  per-module ranks of `pilot_greedy` and `pilot_greedy_raw` (deterministic, so seed 0).
- **Power-law fits** use the top 32 singular values (`pilot.fit_range`).
- **Qwen** is scored by answer-token loss on 500 GSM8K test examples (score = −loss), not generation accuracy.

**E3 results (RoBERTa; 3 seeds; CE = validation cross-entropy, lower is better)**
- **Learning rates** (`lr.json`, `adalora_lr.json`): no LR in either grid collapsed on SST-2. LoRA: mean dev
  accuracy 0.909 / 0.907 / 0.908 / 0.900 at 5e-5 / 1e-4 / 2e-4 / 3e-4, so **5e-5** won, at the lower edge of the
  grid (the analysis warns), but the top three are within 0.2 points; the dev CE ranks 2e-4 first (0.247 vs
  0.249). AdaLoRA: 0.911 / 0.920 / **0.921** / 0.918 at 5e-4 / 1e-3 / 2e-3 / 3e-3 → 2e-3, the same as in the
  archived run.
- **Collapses:** none in any of the 864 runs (702 + the 81-run control + 81 `pilot_greedy_kfac`; `collapses.csv`), against 22 of 630 in
  the archived run at 5e-4.
- **Budgets:** uniform is exact, greedy allocations within 0.3% below P, AdaLoRA 0.982–1.019·P, `adalora_ranks`
  0.981–1.019·P (same ranks, without AdaLoRA's one singular value per rank).
- **The greedy allocations are indistinguishable from uniform** (`methods_vs_uniform.csv`; 81 pairs per method
  matched on task, n, budget and seed; ± is one standard error):

  | method − uniform | ΔCE | CE win rate | Δscore (points) |
  |---|---|---|---|
  | `pilot_greedy` (s(ΔW·Σ̂^½), the theory's rule) | +0.0022 ± 0.0018 | 43% | −0.28 ± 0.11 |
  | `pilot_greedy_raw` (s(ΔW)) | +0.0024 ± 0.0021 | 51% | −0.11 ± 0.10 |
  | `grad_greedy` (s(G·Σ̂^-½)) | −0.0006 ± 0.0024 | 48% | −0.11 ± 0.11 |
  | `grad_greedy_raw` (s(G)) | −0.0004 ± 0.0022 | 47% | −0.05 ± 0.12 |
  | `adalora` | not comparable (see below) | — | **+0.96 ± 0.17** |
  | `adalora_ranks` (AdaLoRA's final ranks, trained as rsLoRA) | +0.0019 ± 0.0025 | 51% | −0.17 ± 0.11 |
  | `pilot_greedy_kfac` (s(F_out^½·ΔW·Σ̂^½)) | **+0.0133 ± 0.0028** | 32% | **−0.67 ± 0.13** |

  The same holds at n = 500 and at budget 2 (`e3_focus_n500_b2.png`): every greedy ΔCE is within 1.6 SE of 0
  (n = 500: −0.007 to +0.003; budget 2: −0.000 to +0.004). The exception is `pilot_greedy_kfac`, the only
  allocation clearly worse than uniform (below). The one consistent sign is against the theory's rule:
  `pilot_greedy` costs about 0.3 points of score, and at n = 8000 it is worse on both metrics (ΔCE +0.007 ± 0.003,
  Δscore −0.43 ± 0.17). This is what the B2 check
  predicts: C_ℓ²/w_ℓ is not flat across modules (`e3_c2_over_w.png`), but under a stable LR the uniform sweep is
  flat in rank (below), so moving rank between modules has nothing to gain.
- **AdaLoRA is compared on score only; caveat: its checkpoint window.** Its weights are only eligible after its
  rank budget is final, at 80% of training (tfinal = 20%), so it trains almost to the end (1361 of 1413 steps on
  average) while the LoRA runs stop early (≈ 710 steps). In the per-step log its best dev CE over the whole run
  is 0.374, in line with LoRA (0.36); over its eligible last 20% it is 0.915, against 0.48–0.57 for the LoRA runs
  over the same window. So the high-LR AdaLoRA run ends up accurate but over-confident, and its validation CE
  (+0.47 over uniform) reflects the checkpoint window, not its allocation. On score it beats uniform by
  +0.96 ± 0.17 points (wins 74% of pairs; n = 500 / 2000 / 8000: +1.12 / +1.18 / +0.59; budget 2 / 8 / 32:
  +0.74 / +0.83 / +1.31).
- **AdaLoRA's gain is not its allocation** (`adalora_ranks`). Training AdaLoRA's own final per-module ranks as
  plain rsLoRA under the shared protocol (LR 5e-5, CE checkpoint selection) gives the same result as the other
  allocation rules: vs uniform ΔCE +0.0019 ± 0.0025 (51% CE wins), Δscore −0.17 ± 0.11 points, with no n or
  budget where it differs from uniform by more than 1.8 SE (largest: n = 8000, ΔCE +0.005 ± 0.003). Against
  AdaLoRA itself, on score, the control loses −1.13 ± 0.17 points (AdaLoRA wins 83% of the 81 pairs; n = 500 /
  2000 / 8000: −1.04 / −1.41 / −0.94). So the +1-point score gain comes from how AdaLoRA trains (SVD
  parameterization with orthogonality regularization, importance-based pruning from init_r = 2·r_b, its 40×
  higher LR, and training to ≈ the end), not from which modules end up with which rank.
- **The uniform sweep is flat in rank under a stable LR** (`e3_rank_sweep.png`, `e3_flat_region.png`). From r = 1
  to 128 the mean CE moves by about one seed standard deviation, except at n = 500.
- **Part A and the flat region.** With τ calibrated on SST-2 n = 2000, nearly all above-noise-floor pilot energy
  lies within the top 1–2 directions per module (90th percentile of r*_ℓ: 1–3 at n ≤ 2000 and for MRPC, whose n = 8000 is capped at 3,168; 7–8 for SST-2 and QNLI at n = 8000), so
  Part A predicts no CE gain past rank 1–8. Beyond that `floor_rank`, the CE slope per doubling of r is within
  2 SE of 0 in 7 of 9 settings, all 6 at n ≥ 2000 (|slope| ≤ 0.0037, e.g. QNLI n = 2000: −0.0004 ± 0.0009). The
  two exceptions are at n = 500, where **CE rises with rank**: SST-2 +0.0049 ± 0.0016 and QNLI +0.0083 ± 0.0021
  per doubling (+0.06 CE from r = 1 to 128 on QNLI), which is the variance term of Part A (∝ r/n) showing up
  where n is smallest. MRPC n = 500 falls with rank, −0.0070 ± 0.0035 (exactly 2 SE; its seed SD is 0.04, the
  noisiest setting). With n = tokens the result is the same (7/9).
- **The predicted rank itself is poorly checkable.** The flat-region onset r_flat (CE within 1 SE of the
  minimum) jumps between 1 and 128 from setting to setting because the curves are flat. The calibration
  setting has r_flat = 1, so τ is pinned at the smallest value that predicts rank 1. Held out: mean
  |log₂(r̂/r_flat)| = 2.0, exact 2/8, r̂ in the flat region 2/8, mean CE regret 0.019 (max 0.069 at MRPC n = 500).
  The regret is the meaningful number: at r̂ the CE is at most a few hundredths above the best swept rank.
- **Weighting** (`weighting*.csv`, `e3_weighting*.png`; means over modules of a type, all tasks and n). Σ̂^{1/2}
  collapses ΔW onto the outlier directions: the effective rank of ΔW vs ΔW·Σ̂^{1/2} is 114 → 2.0 (FFN in),
  80 → 2.5 (query), 100 → 10 (key), 15 → 1.3 (FFN out). Their top-k output subspaces still overlap 0.69–0.80
  for k ≥ 4. For the gradient the weighting does the opposite: G has effective rank 1.1–3.2 and G·Σ̂^{-1/2}
  3.6–19. The allocations follow (means per budget): `pilot_greedy` and `pilot_greedy_raw` share 79–86% of P, but
  `pilot_greedy` and `grad_greedy` share only 33–49%, with negative rank correlation (−0.46 to −0.61). These
  allocations are very different and still train to the same CE, which is the flat-in-rank result again.
- **Stability and ε:** split-half pilot allocations share 95–98% of their parameters (minimum 93%); the
  G·Σ̂^-½ allocation overlaps ≥ 92.8% across ε (the gradient at W0 does not depend on the LR).
- **The predicted gain does not show up in the measured one** (`predicted_gain*.csv`, `e3_predicted_gain.png`).
  Part A/B predicts small gains for greedy over uniform: F(uniform)/F(greedy) − 1 is 0.02–1.4% at n = 500, where
  the noise term β·P is 89–99.9% of F, 0.1–4.3% at n = 2000 and 0.5–9.0% at n = 8000 (weighted spectrum); the raw
  spectrum predicts 0.03–3.3%. Across the 27 (task, n, budget) settings the weighted prediction is **negatively**
  correlated with the measured CE gain of `pilot_greedy` (Pearson −0.37, permutation p = 0.06; Spearman −0.42,
  p = 0.03): the largest predicted gains are at n = 8000, where `pilot_greedy` loses CE to uniform in 8 of 9
  settings (−0.002 to −0.016). With the score instead of CE: +0.05 / +0.20 (p ≥ 0.3). The raw prediction is
  uncorrelated with `pilot_greedy_raw`'s gain (CE +0.09 / +0.15, score +0.09 / +0.06, all p ≥ 0.45). Dropping
  the noise term (β = 0) does not help: weighted −0.03 / −0.02, raw −0.40 (p = 0.035) / −0.33 (p = 0.09). Of the
  16 correlations, two reach p < 0.05, both negative, which is about what chance gives; the conclusion is that
  the predicted gain has no positive predictive value here.
- **Budget 2 already captures nearly all above-floor energy** (`floor_capture_summary.csv`; weighted spectrum,
  τ = 0.0188). At n ≤ 2000 every module's r*_ℓ is ≤ 2, so uniform rank 2 captures 100% of the above-floor energy
  of every module, and 25–39 of the 72 modules have no direction above the floor at all at n = 500. At n = 8000
  uniform rank 2 captures 95.7% of the total above-floor energy for SST-2 (median module 96%, worst 64%; r*_ℓ up
  to 11), 98.7% for QNLI (median 96%, worst 55%; r*_ℓ up to 10) and 99.6% for MRPC (n = 3,168; r*_ℓ ≤ 4); the
  greedy allocation at budget 2 captures 96.5–100%. So by Part A's own floor there is almost nothing left for a
  reallocation to win at any budget we tested, which is why F(uniform)/F(greedy) stays close to 1. (With the raw
  spectrum and its τ the floor is higher in the noise-heavy settings: MRPC and QNLI at n = 500 have no
  above-floor direction at all, but at n = 8000 rank 2 captures only 55–58% for SST-2 and QNLI, with r*_ℓ up to
  29, while the sweep is just as flat there.)
- **Why `pilot_greedy` loses at n = 8000: the Σ̂^{1/2} weighting tilts rank toward outlier-dominated inputs.**
  52–53 of the 72 modules are outlier-dominated (top-5 Σ̂ directions > 50% of tr Σ̂): q/k/v in layers 1–11 (one
  shared input), the FFN input (`intermediate.dense`) in all 12 layers, and the FFN output (`output.dense`) in
  layers 7–11 (also 4 and 6 for SST-2), plus `attention.output.dense` in layers 8–9 (MRPC) or 8–10 (QNLI). Uniform puts
  73–74% of its rank there. `pilot_greedy` puts **84–88%** there at every n and budget, `pilot_greedy_raw`
  70–76%, `grad_greedy` 38–55%, `grad_greedy_raw` 66–80%, AdaLoRA 67–77% (`outlier_share.csv`). Per module at
  n = 8000 (means over tasks and layers), `pilot_greedy` takes rank away from the non-outlier attention output
  (budget 2: 0.8 vs 2.3; budget 32: 9 vs 23) and FFN output (1.4 vs 2.2; 12 vs 22), and gives it to the FFN input
  (2.9 vs 1.9; 59 vs 47) and query/key (+0.4–0.7 at budget 2; q/k/v +2–4.5 at budget 32). The non-outlier modules get
  about half the rank they get under `pilot_greedy_raw` (summed over tasks: 62 vs 126 at budget 2, 823 vs 1,662
  at budget 32); the number of modules left at rank 0 is similar (8 vs 10 at n = 8000, budget 2). This is the
  same mechanism as the effective-rank collapse above: Σ̂^{1/2} multiplies ΔW's input directions by √λ, so a
  module whose input has a few huge-variance directions gets a large weighted spectrum. **But the tilt alone does
  not explain the n = 8000 loss:** it is about the same at every n (outlier rank share, `pilot_greedy` −
  `pilot_greedy_raw`: +0.10 / +0.12 / +0.13 at n = 500 / 2000 / 8000), while the CE difference is −0.006 /
  −0.002 / +0.007. `pilot_greedy` is worse than `pilot_greedy_raw` in 8 of 9 settings at n = 8000. Across all
  27 settings the correlation of the tilt with ΔCE is +0.32 (permutation p = 0.11): same sign as the hypothesis,
  but weak (`outlier_vs_loss.csv`).
- **Lowering the noise floor (1/4 and 1/16 of the calibrated τ) changes none of this** (`floor_scale` in
  `predicted_gain*.csv`, `floor_capture_summary.csv`). Weighted spectrum, share of the total above-floor
  energy that uniform rank 2 captures at n = 8000 (SST-2 / QNLI / MRPC): 95.7 / 98.7 / 99.6% at τ, 94.0 / 98.0 /
  98.0% at τ/4, 92.7 / 97.5 / 96.9% at τ/16 (n = 2000 at τ/16: 96.5 / 98.9 / 98.6%), even though r*_ℓ now reaches
  29–90 at n = 8000. The weighted energy is so concentrated that a lower floor admits many directions but little
  energy. The raw spectrum is not concentrated, and there rank 2 captures much less: at n = 8000, 55 / 58 / 93% at
  τ, 36 / 40 / 65% at τ/4, 29 / 31 / 47% at τ/16 (n = 2000 at τ/16: 65 / 50 / 75%). The predicted gains grow as the
  floor drops: weighted, at most 9.0 / 13.7 / 17.9% (n = 8000) at τ / τ/4 / τ/16, and at most 1.4 / 4.0 / 8.1%
  at n = 500; raw, at most 3.3 / 5.2 / 6.0%. But the correlation with the measured CE gain does not turn
  positive: weighted (`pilot_greedy`) Spearman −0.42 (p = 0.03), −0.43 (p = 0.03), −0.32 (p = 0.10); raw
  (`pilot_greedy_raw`) +0.15, −0.06, −0.18 (all p ≥ 0.38); with the score, all |ρ| ≤ 0.20 and p ≥ 0.30. So a lower
  floor raises the predicted gain from "≈ 0" to "a few percent", which the measurements do not show either.
- **Two-sided (K-FAC) weighting: different allocation, trained, worse than uniform.**
  - *F_out.* At W0 (random head) F_out is itself outlier-dominated: its top 5 directions hold a median 66% of
    tr F_out and more than 50% in 73% of modules; over the pilot trajectory, 44% and 34% of modules. After
    damping its condition number is a median 1.5×10⁶ at W0 and 3×10⁴ over the pilot (`kfac_fout.csv`).
  - *Spectra.* s(F^{1/2}·ΔW·Σ̂^{1/2}) is even more concentrated than the one-sided spectrum (effective rank
    1.3–3.3 by module type). The gradient analogue s(F_W0^{-1/2}·G·Σ̂^{-1/2}) is nearly flat (effective rank
    223–619): F_W0^{-1/2} multiplies the near-null directions of a 10⁶-conditioned F_W0 by up to 10³, so its
    spectrum is mostly damping, and its calibrated τ (79) has no meaning. We report it but would not use it.
  - *Allocation and the training decision* (`weighting_alloc.csv`, `e3_kfac_alloc.png`). `pilot_greedy_kfac`
    shares 66% of P with `pilot_greedy` (range 60–71% over task, n and budget; rank correlation 0.28) and 69%
    with `pilot_greedy_raw` (61–77%; 0.38), against 97–98% between the pilot and its re-run. Both means are below
    the 70% bar, so it was trained (81 runs). It shares 33% with `grad_greedy_kfac` (rank correlation −0.32).
  - *Outlier share* (`outlier_share.csv`, means over tasks per n and budget). `pilot_greedy_kfac` puts 63–68% of
    its rank in the outlier-dominated modules, **less than uniform** (73–74%), against 84–88% for `pilot_greedy`
    and 70–76% for `pilot_greedy_raw`. `grad_greedy_kfac` (untrained) puts 67–89% there. Per module type at
    n = 8000, budget 32 (K-FAC / `pilot_greedy` / `pilot_greedy_raw` ranks, uniform = 32; means over tasks
    and layers): value 52 / 29 / 24, attention output 29.5 / 9 / 23, FFN output 31 / 12 / 22; query 15 / 36 / 33,
    key 20 / 38 / 34, FFN input 37 / 59 / 47. F_out moves rank to the modules whose outputs the loss is most
    sensitive to (value and the two output projections) and away from query/key.
  - *Measured result.* `pilot_greedy_kfac` is the only allocation clearly worse than uniform: ΔCE +0.0133 ± 0.0028
    (uniform wins 68% of the 81 pairs), Δscore −0.67 ± 0.13 points. By n: +0.020 ± 0.006 / +0.005 ± 0.004 /
    +0.015 ± 0.004 at n = 500 / 2000 / 8000; by budget +0.012 to +0.014; by task +0.013 on all three. It is also
    worse than `pilot_greedy` (ΔCE +0.011 ± 0.003, Δscore −0.39 ± 0.13) and `pilot_greedy_raw` (+0.011 ± 0.003,
    −0.56 ± 0.12).
  - *Predicted vs measured.* The K-FAC spectrum predicts the largest gains of any spectrum (at τ: up to 1.5 / 9.8
    / 38% at n = 500 / 2000 / 8000; up to 64% at τ/16), and the correlation with the measured gain is null:
    Spearman +0.10 (p = 0.63) on CE and +0.13 (p = 0.54) on score at τ, +0.12 (p ≥ 0.54) at τ/4 and τ/16. The
    prediction is large where the measured gain is negative.
  - *What this says about the outlier tilt.* Removing the tilt toward outlier-dominated modules did not help;
    the allocation with the least rank there is the worst. Together with the weak tilt–ΔCE correlation above, the
    `pilot_greedy` loss at n = 8000 is better read as "any allocation far from uniform costs a little", not as a
    specific failure of Σ̂^{1/2}. Caveats: F_pilot is averaged over a trajectory with dropout and a moving head, not
    the curvature at the end point; and only one damping (1e-4·tr/d) was tried for F_out.
- **Multiple comparisons.** Across the predicted-gain analyses we computed well over 100 correlations (4
  spectra × 7 methods + pooled × 3 floor scales × 2 targets × 2 kinds, plus the tail-only predictor). A handful
  reach p < 0.05 (e.g. pooled `s_kfac` vs score, Spearman −0.16, p = 0.049), about what chance gives; none of
  the conclusions above rests on a single one of them.
