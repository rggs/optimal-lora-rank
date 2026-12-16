# Part A: Minimax-Optimal LoRA Rank under Power-Law Spectral Decay

Nov 28, 2026 · @Ryan

Rank-r LoRA ERM on a single linear layer achieves the minimax rate over power-law spectral classes, with optimal rank r\* ≍ (n/(d₁+d₂))^{1/(2α)} set by the spectrum of Δ\*Σ^{1/2}. The proof assumes n ≳ d₁; a remark extends it to n ≪ d₁ via restricted strong convexity.

## Setup and assumptions

**Model.** We observe n i.i.d. pairs (xᵢ, yᵢ) with xᵢ ∈ ℝ^{d₁}, yᵢ ∈ ℝ^{d₂}, a frozen pretrained matrix W₀ ∈ ℝ^{d₂×d₁}, and

```latex
y = (W_0 + \Delta^*)\,x + \xi .
```

This is LoRA applied to one linear layer on frozen features (a final head, or any layer whose inputs are held fixed). Subtracting the frozen prediction gives the residual response z = y − W₀x = Δ\*x + ξ. Stack the data as X ∈ ℝ^{n×d₁}, Z and E ∈ ℝ^{n×d₂}, so Z = XΔ\*ᵀ + E.

**Assumptions.**

1. (A1, design) The xᵢ are i.i.d., mean zero, with covariance Σ = E\[xxᵀ\] ≻ 0, and the whitened vector Σ^{-1/2}x is K-sub-Gaussian.
2. (A2, noise) The ξᵢ are i.i.d. N(0, σ²I\_{d₂}) and independent of X; σ is known.
3. (A3, spectral class) Δ\* ∈ 𝒜(α, C), defined below, for some α > 1/2 and C > 0.
4. (A4, sample size) n ≥ c\_K (d₁ + log(1/δ)), where c\_K depends only on K.

**Notation.** For a positive semidefinite S, write ‖A‖\_S² = tr(A S Aᵀ) = ‖A S^{1/2}‖\_F². The empirical covariance is Σ̂ = XᵀX/n. Singular values are σ₁(·) ≥ σ₂(·) ≥ ⋯, and ‖·‖\_op and ‖·‖\_\* are the operator and nuclear norms.

**Risk.** For a candidate update Δ, the excess population risk is

```latex
R(\Delta) = \mathbb{E}\,\|(\Delta-\Delta^*)x\|_2^2 = \|\Delta-\Delta^*\|_\Sigma^2 .
```

**LoRA ERM.** The LoRA parameter set {BA : B ∈ ℝ^{d₂×r}, A ∈ ℝ^{r×d₁}} equals the set of matrices of rank at most r. So LoRA empirical risk minimization is rank-constrained least squares (reduced-rank regression):

```latex
\hat\Delta_r \in \arg\min_{\operatorname{rank}(\Delta)\le r}\ \frac1n\,\|Z - X\Delta^\top\|_F^2 .
```

A minimizer exists whenever Σ̂ ≻ 0: the feasible set is closed and the objective is coercive. Any minimizer works below.

**Weighted target and spectral class.** Let M\* = Δ\*Σ^{1/2}. The class is

```latex
\mathcal{A}(\alpha, C) = \{\Delta^* : \sigma_i(\Delta^*\Sigma^{1/2}) \le C\, i^{-\alpha}\ \text{for all } i \ge 1\}.
```

The class is defined on the covariance-weighted spectrum, not on Δ\* itself. Lemma 1 shows this is the spectrum the risk actually sees. Throughout, write D\_δ = d₁ + d₂ + 2 log(1/δ) and d = max(d₁, d₂).

## Main theorem

**Theorem A.** Assume (A1)–(A4) and let

```latex
\rho = \left(\frac{C^2 n}{\sigma^2 D_\delta}\right)^{1/(2\alpha)}, \qquad \bar r = \lceil \rho \rceil .
```

(i) *Upper bound.* If 1 ≤ ρ ≤ min(d₁, d₂) − 1, then with probability at least 1 − 2δ,

```latex
R(\hat\Delta_{\bar r}) \le \left(\frac{12}{2\alpha-1} + 144\right) C^{1/\alpha}\left(\frac{\sigma^2 D_\delta}{n}\right)^{1-\frac{1}{2\alpha}} .
```

(ii) *Lower bound.* There are absolute constants c, c′, d₀ > 0 such that, for Gaussian design x \~ N(0, Σ) and whenever d ≥ d₀ and 2 ≤ ρ′ := (c′C²n/(σ²d))^{1/(2α)} ≤ min(d₁, d₂)/2,

```latex
\inf_{\hat\Delta}\ \sup_{\Delta^*\in\mathcal{A}(\alpha,C)}\ \mathbb{E}\,R(\hat\Delta) \ \ge\ c\; C^{1/\alpha}\left(\frac{\sigma^2 d}{n}\right)^{1-\frac{1}{2\alpha}} .
```

The infimum is over all estimators, including ones that know Σ and are not rank-constrained.

**Reading.** Since d ≤ d₁ + d₂ ≤ 2d, the two bounds match up to constants for any fixed δ. Rank-ρ LoRA ERM is therefore minimax-optimal over 𝒜(α, C). The optimal rank is about the number of singular values of Δ\*Σ^{1/2} whose square exceeds the noise floor σ²(d₁ + d₂)/n.

**Proof map.** Lemma 0 controls Σ̂. Lemma 1 gives the approximation error, Lemma 2 the estimation error, and the rank optimization combines them for (i). Lemma 3 (a Grassmannian packing) and Fano's inequality give (ii).

## Lemma 0: covariance concentration

**Lemma 0.** Under (A1) there is a constant c\_K, depending only on K, such that if n ≥ c\_K(d₁ + log(1/δ)), then with probability at least 1 − δ

```latex
\tfrac12\,\Sigma \preceq \hat\Sigma \preceq \tfrac32\,\Sigma .
```

Consequently Σ̂ ≻ 0, X has full column rank, and for every A ∈ ℝ^{d₂×d₁}

```latex
\tfrac12\,\|A\|_\Sigma^2 \le \|A\|_{\hat\Sigma}^2 \le \tfrac32\,\|A\|_\Sigma^2 .
```

*Proof.* Let wᵢ = Σ^{-1/2}xᵢ, which are isotropic and K-sub-Gaussian. The standard sample-covariance bound (Vershynin, *High-Dimensional Probability*, Thm. 4.6.1) gives, with probability at least 1 − 2e^{−t},

```latex
\Big\|\tfrac1n\sum_{i=1}^n w_i w_i^\top - I\Big\|_{op} \le C' K^2\left(\sqrt{\frac{d_1+t}{n}} + \frac{d_1+t}{n}\right).
```

Take t = log(2/δ) and c\_K large enough that the right side is at most 1/2. The matrix inside equals Σ^{-1/2}Σ̂Σ^{-1/2} − I, which gives the first display. For the second, write ‖A‖\_{Σ̂}² = tr(Bᵀ (Σ^{-1/2}Σ̂Σ^{-1/2}) B) with B = Σ^{1/2}Aᵀ, and bound the middle factor between I/2 and 3I/2. ∎

Write ℰ₀ for the event of Lemma 0. Everything after this conditions on X, so ℰ₀ is fixed before the noise is drawn.

## Lemma 1: approximation error

**Lemma 1 (Eckart–Young–Mirsky with covariance).** For every 0 ≤ r ≤ min(d₁, d₂),

```latex
\min_{\operatorname{rank}(\Delta)\le r} R(\Delta) = \sum_{i>r}\sigma_i(M^*)^2 =: T(r),
```

attained at Δ\_r = \[M\*\]\_r Σ^{-1/2}, where \[M\*\]\_r is the truncated SVD of M\* = Δ\*Σ^{1/2}. Under (A3), for r ≥ 1,

```latex
T(r) \le \frac{C^2}{2\alpha-1}\, r^{1-2\alpha}.
```

*Proof.* R(Δ) = ‖ΔΣ^{1/2} − M\*‖\_F². Because Σ^{1/2} is invertible, Δ ↦ ΔΣ^{1/2} is a bijection of ℝ^{d₂×d₁} that preserves rank. The minimum therefore equals min over rank(M) ≤ r of ‖M − M\*‖\_F², which is the tail sum by the Eckart–Young–Mirsky theorem, attained at the truncated SVD. For the tail bound, i^{−2α} ≤ ∫\_{i−1}^{i} t^{−2α} dt for i ≥ 2, so summing over i ≥ r + 1 gives ∑\_{i>r} i^{−2α} ≤ ∫\_r^∞ t^{−2α} dt = r^{1−2α}/(2α − 1). ∎

**Remark.** The relevant spectrum is that of Δ\*Σ^{1/2}, not Δ\*. A direction of Δ\* that the inputs rarely excite (small Σ eigenvalue) costs little to drop. Plain truncated SVD of Δ\* is the optimal rank-r LoRA only when Σ ∝ I.

## Lemma 2: estimation error

**Lemma 2 (oracle inequality).** On ℰ₀, for every 1 ≤ r ≤ min(d₁, d₂), with probability at least 1 − δ over the noise,

```latex
R(\hat\Delta_r) \le 12\,T(r) + \frac{72\,\sigma^2\, r\, D_\delta}{n}.
```

Combined with Lemma 0, the bound holds with probability at least 1 − 2δ overall.

*Proof.* Write a = ‖Δ̂\_r − Δ\*‖\_{Σ̂}, b = ‖Δ\_r − Δ\*‖\_{Σ̂} with Δ\_r from Lemma 1, and U = Δ̂\_r − Δ\_r, which has rank at most 2r.

*Step 1 (basic inequality).* Since Z − XΔᵀ = X(Δ\* − Δ)ᵀ + E, for every Δ

```latex
\frac1n\|Z - X\Delta^\top\|_F^2 = \|\Delta-\Delta^*\|_{\hat\Sigma}^2 - \frac2n\langle E,\, X(\Delta-\Delta^*)^\top\rangle + \frac1n\|E\|_F^2 .
```

Δ\_r is feasible, so the empirical loss at Δ̂\_r is at most that at Δ\_r. Cancelling ‖E‖\_F²/n gives

```latex
a^2 \le b^2 + \frac2n\,\langle E,\, XU^\top\rangle .
```

*Step 2 (noise term).* On ℰ₀, X has rank d₁. Let Q ∈ ℝ^{n×d₁} have orthonormal columns spanning col(X), so XUᵀ = QQᵀXUᵀ. Set G = QᵀE ∈ ℝ^{d₁×d₂} and V = QᵀXUᵀ. Then

```latex
\langle E, XU^\top\rangle = \langle G, V\rangle \le \|G\|_{op}\,\|V\|_* \le \sqrt{2r}\,\|G\|_{op}\,\|V\|_F = \sqrt{2r}\,\|G\|_{op}\,\sqrt n\,\|U\|_{\hat\Sigma}.
```

The second inequality uses rank(V) ≤ 2r; the equality uses ‖V‖\_F = ‖XUᵀ‖\_F. Conditional on X, each column of E is N(0, σ²I\_n) and Q has orthonormal columns, so G has i.i.d. N(0, σ²) entries. Gordon's inequality gives E‖G‖\_op ≤ σ(√d₁ + √d₂). The operator norm is 1-Lipschitz in the entries, so Gaussian concentration gives, with probability at least 1 − δ,

```latex
\|G\|_{op} \le \sigma\big(\sqrt{d_1} + \sqrt{d_2} + \sqrt{2\log(1/\delta)}\big).
```

Call this event ℰ₁. On ℰ₁, (2/n)⟨E, XUᵀ⟩ ≤ 2λ‖U‖\_{Σ̂}, where

```latex
\lambda = \sigma\sqrt{\frac{2r}{n}}\big(\sqrt{d_1}+\sqrt{d_2}+\sqrt{2\log(1/\delta)}\big), \qquad \lambda^2 \le \frac{6\,\sigma^2 r D_\delta}{n},
```

using (p + q + s)² ≤ 3(p² + q² + s²).

*Step 3 (solve).* The triangle inequality gives ‖U‖\_{Σ̂} ≤ a + b, so a² ≤ b² + 2λa + 2λb. Bound 2λb ≤ b² + λ² to get (a − λ)² ≤ 2b² + 2λ². Hence a ≤ λ + √(2b² + 2λ²), and squaring with (p + q)² ≤ 2p² + 2q²,

```latex
a^2 \le 4b^2 + 6\lambda^2 .
```

*Step 4 (back to population norm).* By Lemma 0, R(Δ̂\_r) ≤ 2a² and b² ≤ (3/2)‖Δ\_r − Δ\*‖\_Σ² = (3/2)T(r). So R(Δ̂\_r) ≤ 8b² + 12λ² ≤ 12T(r) + 72σ²rD\_δ/n. ∎

**Remarks.**

- There is no log n factor. It disappears because we condition on X and the noise is Gaussian, so a single Gaussian-matrix bound replaces the chaining argument used for general Lipschitz losses.
- Lemma 2 holds for *every* minimizer, so it does not depend on how the nonconvex LoRA problem is solved. Here it has a closed form. Let Δ̂\_OLS = ZᵀX(XᵀX)^{−1} and let V\_r ∈ ℝ^{d₂×r} hold the top-r right singular vectors of the fitted values XΔ̂\_OLSᵀ. Then Δ̂\_r = V\_rV\_rᵀΔ̂\_OLS, the reduced-rank regression solution (Terry Ma, Thm. 3.1). This is what the experiments can compute exactly.

**Relaxing (A2) to sub-Gaussian noise.** Nothing changes substantially; only constants do. Suppose the ξᵢ have independent, mean-zero, σ-sub-Gaussian coordinates.

- *Lemma 2, Step 2* is the only place the Gaussian law is used. G = QᵀE no longer has i.i.d. entries, but for fixed unit vectors u, v the scalar uᵀGv = (Qu)ᵀEv is a weighted sum of independent sub-Gaussians with unit ℓ₂ weight, hence σ-sub-Gaussian. A 1/4-net over the two spheres (Vershynin, §4.4) then gives ‖G‖\_op ≤ cσ(√d₁ + √d₂ + √log(1/δ)) with probability at least 1 − δ. The rest of the proof is unchanged, with larger absolute constants.
- *The lower bound* is unaffected: Gaussian noise belongs to the sub-Gaussian class, so the minimax bound over the larger class is at least as large.
- *Correlated noise* with covariance Σ\_ξ replaces σ² by ‖Σ\_ξ‖\_op in the upper bound.
- *Known σ* is used only to set ρ (and the penalty in the adaptive criterion). When n > d₁, the residual variance of OLS estimates it consistently.

## Proof of Theorem A(i): choosing the rank

Work on ℰ₀ ∩ ℰ₁, which has probability at least 1 − 2δ. By definition of ρ,

```latex
C^2\rho^{-2\alpha} = \frac{\sigma^2 D_\delta}{n}, \qquad\text{so}\qquad C^2\rho^{1-2\alpha} = \frac{\sigma^2 D_\delta\,\rho}{n}.
```

Since 1 ≤ ρ ≤ min(d₁, d₂) − 1, the rank r̄ = ⌈ρ⌉ is admissible in Lemma 2 and satisfies ρ ≤ r̄ ≤ 2ρ.

- *Approximation.* 1 − 2α < 0 and r̄ ≥ ρ, so Lemma 1 gives T(r̄) ≤ C²ρ^{1−2α}/(2α − 1) = σ²D\_δρ/((2α − 1)n).
- *Estimation.* r̄ ≤ 2ρ, so 72σ²r̄D\_δ/n ≤ 144σ²D\_δρ/n.

Adding the two through Lemma 2,

```latex
R(\hat\Delta_{\bar r}) \le \left(\frac{12}{2\alpha-1}+144\right)\frac{\sigma^2 D_\delta\,\rho}{n} = \left(\frac{12}{2\alpha-1}+144\right) C^{1/\alpha}\left(\frac{\sigma^2 D_\delta}{n}\right)^{1-\frac1{2\alpha}},
```

where the last step substitutes ρ = (C²n/(σ²D\_δ))^{1/(2α)}. ∎

**Why this rank.** ρ is where the power-law envelope C²i^{−2α} crosses the noise floor σ²D\_δ/n. So r̄ keeps exactly the directions whose (envelope) signal energy exceeds the per-direction estimation cost. Any r in \[ρ/2, 2ρ\] gives the same rate with different constants. The constant grows like 1/(2α − 1) as α ↓ 1/2, where the tail stops being summable.

**Boundary cases.**

- ρ < 1 (signal below the noise floor): take r = 0, i.e. Δ̂ = 0. Then R = ‖M\*‖\_F² ≤ 2αC²/(2α − 1) < (2α/(2α − 1))·σ²D\_δ/n.
- ρ > min(d₁, d₂) − 1 (plenty of data): take r = min(d₁, d₂), i.e. full fine-tuning (OLS). Lemma 2 with T = 0 gives the parametric rate 72σ² min(d₁, d₂) D\_δ/n.

## Proof of Theorem A(ii): the lower bound

**Lemma 3 (Grassmannian packing; Szarek 1982, Pajor 1998).** There are absolute constants c₀, c₁ > 0 such that for all integers 1 ≤ r ≤ m/2 there exist U₁, …, U\_N ∈ ℝ^{m×r} with orthonormal columns, N ≥ exp(c₁rm), and

```latex
\|U_jU_j^\top - U_kU_k^\top\|_F \ge c_0\sqrt r \qquad (j\ne k).
```

This follows from the metric-entropy bounds for the Grassmannian G(m, r) under the Frobenius distance between projections: its covering number at scale η is at least (c√r/η)^{r(m−r)}, and r(m − r) ≥ rm/2. We cite it rather than reprove it.

*Proof of (ii).* We also assume d ≥ 8 log 2/c₁, which only excludes very small dimensions.

*Step 1 (reduce to Σ = I).* With x \~ N(0, Σ), set w = Σ^{-1/2}x \~ N(0, I) and M\* = Δ\*Σ^{1/2}. Then z = M\*w + ξ, and any estimator Δ̂ gives M̂ = Δ̂Σ^{1/2} with R(Δ̂) = ‖M̂ − M\*‖\_F². Since the data map invertibly given Σ, and the class constrains only the spectrum of M\*, it suffices to lower-bound estimation of M\* ∈ {M : σᵢ(M) ≤ Ci^{−α}} from isotropic Gaussian inputs. Knowing Σ only helps the estimator, so the bound covers all estimators.

*Step 2 (hypotheses).* Suppose d₂ ≥ d₁, so d = d₂ (otherwise swap the roles of the two factors below). Fix 1 ≤ r ≤ min(d₁, d₂)/2, a matrix V ∈ ℝ^{d₁×r} with orthonormal columns, and the packing U₁, …, U\_N ∈ ℝ^{d₂×r} from Lemma 3 with m = d. For ε > 0 set

```latex
M_j = \varepsilon\, U_j V^\top, \qquad j = 1,\dots,N .
```

Each M\_j has exactly r nonzero singular values, all equal to ε. So M\_j is in the class whenever ε ≤ Cr^{−α}, because then ε ≤ Ci^{−α} for every i ≤ r.

*Step 3 (separation).* For orthonormal P, Q, ‖PPᵀ − QQᵀ‖\_F = ‖P(P − Q)ᵀ + (P − Q)Qᵀ‖\_F ≤ 2‖P − Q‖\_F. Hence, for j ≠ k,

```latex
\tfrac12 c_0\,\varepsilon\sqrt r \ \le\ \|M_j - M_k\|_F = \varepsilon\|U_j - U_k\|_F \ \le\ 2\varepsilon\sqrt r .
```

*Step 4 (KL divergence).* Let P\_j be the law of one sample (w, z) under M\_j. Then

```latex
\mathrm{KL}(P_j^{\otimes n}\,\|\,P_k^{\otimes n}) = \frac{n}{2\sigma^2}\,\mathbb{E}_w\|(M_j-M_k)w\|^2 = \frac{n}{2\sigma^2}\|M_j-M_k\|_F^2 \le \frac{2n\varepsilon^2 r}{\sigma^2}.
```

*Step 5 (Fano).* With separation 2s, where s = c₀ε√r/4, the standard form of Fano's inequality (e.g. Wainwright 2019, Ch. 15; Yu 1997) gives

```latex
\inf_{\hat M}\max_j P_j\big(\|\hat M - M_j\|_F \ge s\big) \ge 1 - \frac{\max_{j,k}\mathrm{KL} + \log 2}{\log N}.
```

Choose ε² = c₁σ²d/(8n). Then max KL ≤ c₁rd/4 ≤ (log N)/4, and log 2 ≤ (log N)/4 by the assumption on d. The right side is at least 1/2, so for every estimator some j has

```latex
\mathbb{E}_j\|\hat M - M_j\|_F^2 \ge \frac{s^2}{2} = \frac{c_0^2\varepsilon^2 r}{32} = \frac{c_0^2 c_1}{256}\cdot\frac{\sigma^2 r d}{n}.
```

*Step 6 (choose r).* Membership needs ε ≤ Cr^{−α}, i.e. r ≤ ρ′ := (c′C²n/(σ²d))^{1/(2α)} with c′ = 8/c₁. Take r = ⌊ρ′⌋. The hypothesis 2 ≤ ρ′ ≤ min(d₁, d₂)/2 makes r admissible and gives r ≥ ρ′/2. Therefore

```latex
\sup_{\Delta^*\in\mathcal A(\alpha,C)}\mathbb{E}\,R(\hat\Delta) \ge \frac{c_0^2c_1}{512}\cdot\frac{\sigma^2 d\,\rho'}{n} \ge \frac{c_0^2c_1}{512}\, C^{1/\alpha}\left(\frac{\sigma^2 d}{n}\right)^{1-\frac1{2\alpha}},
```

using σ²dρ′/n = (c′)^{1/(2α)}C^{1/α}(σ²d/n)^{1−1/(2α)} and c′ ≥ 1, which holds because we may take c₁ ≤ 8 without loss of generality (shrinking c₁ keeps Lemma 3 valid). This proves (ii) with c = c₀²c₁/512. ∎

**Sanity check.** A power-law spectrum with exponent α puts M\* in a weak Schatten-q ball with q = 1/α. Negahban and Wainwright's rate (d/n)^{1−q/2} for such balls then reads (d/n)^{1−1/(2α)}, which matches Theorem A.

## Remark: the regime n ≪ d₁ via restricted strong convexity

The upper bound survives without (A4), at the price of a condition-number-type constant, once n ≳ r(d₁ + d₂). This is the regime that matters for real LoRA, where the layer width dwarfs the fine-tuning set. The lower bound needs no change: its proof never used n ≥ d₁.

**What changes.** Lemma 0 fails when n < d₁, since Σ̂ is singular. Replace it with two weaker events.

1. *Restricted strong convexity (RSC) at rank 2r.* For some κ ∈ (0, 1\],

   ```latex
   \|U\|_{\hat\Sigma}^2 \ge \kappa\,\|U\|_\Sigma^2 \qquad\text{for all } U \text{ with } \operatorname{rank}(U)\le 2r .
   ```

   Under (A1) this holds with κ = 1/2 and probability at least 1 − e^{−cn} once n ≥ c\_K r(d₁ + d₂). The proof covers the whitened set {UΣ^{1/2} : rank ≤ 2r, ‖·‖\_F = 1} by an ε-net of size (9/ε)^{2r(d₁+d₂+1)} (Candès and Plan 2011, Lemma 3.1), applies Bernstein's inequality at each net point, and extends to the whole set in the usual way.
2. *Upper deviation at one fixed matrix.* For the single matrix A = Δ\_r − Δ\*, ‖A‖\_{Σ̂}² ≤ 2‖A‖\_Σ² with probability at least 1 − δ once n ≥ c\_K log(1/δ) (Hanson–Wright). No uniformity is needed, because A does not depend on the data.

**Proof changes.** Steps 1–3 of Lemma 2 go through verbatim, with Q now spanning col(X) of dimension s = rank(X) ≤ min(n, d₁). So G is s × d₂ and √d₁ becomes √min(n, d₁) in λ; again a² ≤ 4b² + 6λ². Step 4 changes, because Δ̂\_r − Δ\* is not low rank and RSC does not apply to it. Split it as U + (Δ\_r − Δ\*), where U has rank at most 2r:

```latex
\sqrt{R(\hat\Delta_r)} \le \|U\|_\Sigma + \sqrt{T(r)} \le \kappa^{-1/2}(a+b) + \sqrt{T(r)} .
```

With b² ≤ 2T(r) and a² ≤ 4b² + 6λ², this gives

```latex
R(\hat\Delta_r) \le \frac{c}{\kappa}\left(T(r) + \frac{\sigma^2 r\,\big(\min(n,d_1) + d_2 + \log(1/\delta)\big)}{n}\right).
```

The rank optimization is unchanged, so Theorem A(i) holds with constants scaled by 1/κ, under n ≳ r̄(d₁ + d₂) instead of n ≳ d₁.

**Two caveats.**

- The condition n ≳ r̄(d₁ + d₂) is natural rather than restrictive: it says the estimation term r̄(d₁ + d₂)/n is O(1), the only regime where the bound is informative.
- With Σ̂ singular, the rank-constrained problem has no closed form, and the infimum need not be attained. Any ε-approximate minimizer works, adding ε to the bound. The result is purely statistical and says nothing about whether gradient descent on (B, A) reaches such a point; that question is where Jang et al.'s √N threshold enters (Part B).

## Scope and links to Part B

- **Adaptivity (not proved here).** ρ depends on α and C, which are unknown in practice. Bunea, She and Wegkamp's rank selection criterion, r̂ = argmin\_r ‖Z − XΔ̂\_rᵀ‖\_F² + μσ²r(d₁ + d₂), attains min\_r of the Lemma 2 bound up to constants. Stating it as Theorem A′ by citation is enough; it is also the natural baseline in the experiments.
- **Beyond a single linear layer.** Lemma 1 is exact because the covariance acts by right multiplication. Under an NTK linearization, y ≈ ⟨∇\_W f₀(x), Δ⟩ is trace regression with a general covariance operator on vec(Δ). Then Lemma 1 holds only up to the sandwich λ\_min T(r) ≤ approximation error ≤ λ\_max T(r), and the rates pick up the condition number.
- **Where Part B starts.** For α ≥ 1, ρ ≤ n^{1/(2α)} ≤ √n, so the statistically optimal rank sits below Jang et al.'s √N threshold for a benign loss landscape. Constrained ERM prefers the small rank; trainability prefers the large one.

## Part B: allocating rank across layers

Under a separability assumption, the best split of a LoRA parameter budget across layers is a single threshold on signal per parameter, and LoRA ERM with that split is minimax-optimal among adapters that fit the budget. A uniform rank is optimal exactly when each layer's signal energy is proportional to its width. The proofs reuse Part A's Lemmas 0–2 and Fano argument; the only genuinely new estimate is the covering bound in Lemma B.2, which also removes the log L factor of the earlier sketch.

### B.0 Setup and assumptions

**Model.** L blocks of features feed a shared output:

```latex
y = \sum_{\ell=1}^{L} (W_\ell + \Delta^*_\ell)\,x_\ell + \xi, \qquad x_\ell\in\mathbb R^{d_\ell},\ \ y\in\mathbb R^{k}.
```

Stack x = (x₁, …, x\_L) ∈ ℝ^D with D = ∑\_ℓ d\_ℓ, and Δ = \[Δ₁ | ⋯ | Δ\_L\] ∈ ℝ^{k×D}. Then y = (W + Δ\*)x + ξ is exactly Part A's model with d₁ = D and d₂ = k. The LoRA constraint is now per block.

**Assumptions.**

1. (S1, design) x is mean zero with covariance Σ = diag(Σ₁, …, Σ\_L) ≻ 0, and Σ^{-1/2}x is K-sub-Gaussian. Block-diagonality is the separability assumption.
2. (S2, noise) ξ \~ N(0, σ²I\_k), independent of x. Part A's sub-Gaussian note applies unchanged.
3. (S3, spectral classes) Used only for (ii)–(iii) of Theorem B1 and for Theorem B2: Δ\*\_ℓ ∈ 𝒜\_ℓ := 𝒜(α\_ℓ, C\_ℓ) for each ℓ, with α\_ℓ > 1/2, where 𝒜 is Part A's class defined on Δ\*\_ℓΣ\_ℓ^{1/2}.
4. (S4, sample size) n ≥ c\_K(D + log(1/δ)). The remark at the end of Part B replaces this with n ≳ ∑\_ℓ r\_ℓw\_ℓ.

**Notation.**

- M\*\_ℓ = Δ\*\_ℓΣ\_ℓ^{1/2}, with singular values s\_{ℓ,1} ≥ s\_{ℓ,2} ≥ ⋯ ≥ s\_{ℓ,m\_ℓ}, where m\_ℓ = min(d\_ℓ, k).
- T\_ℓ(r) = ∑\_{i>r} s\_{ℓ,i}², the tail of block ℓ.
- w\_ℓ = d\_ℓ + k, the parameters per unit of rank in block ℓ.
- For **r** = (r₁, …, r\_L) with 0 ≤ r\_ℓ ≤ m\_ℓ: the block-rank set 𝓜(**r**) = {Δ : rank Δ\_ℓ ≤ r\_ℓ for all ℓ}, its parameter count |**r**|\_w = ∑\_ℓ r\_ℓw\_ℓ, and the active count L\_+(**r**) = #{ℓ : r\_ℓ ≥ 1}.
- Budget-feasible ranks ℛ\_P = {**r** : |**r**|\_w ≤ P}.

**Estimator.** LoRA ERM with block ranks **r**: Δ̂\_**r** ∈ argmin over Δ ∈ 𝓜(**r**) of (1/n)‖Z − XΔᵀ‖\_F². It exists on ℰ₀ by the same argument as in Part A.

**Risk splits.** Because Σ is block-diagonal, for every Δ

```latex
R(\Delta) = \|\Delta-\Delta^*\|_\Sigma^2 = \sum_{\ell=1}^L \|(\Delta_\ell - \Delta^*_\ell)\Sigma_\ell^{1/2}\|_F^2 .
```

The empirical Σ̂ is *not* block-diagonal, so the empirical loss does not split. The proofs work in the Σ-norm and pass to Σ̂ only through Lemma 0.

### Lemma B.1: approximation splits by layer

**Lemma B.1.** For every **r** with 0 ≤ r\_ℓ ≤ m\_ℓ,

```latex
\min_{\Delta\in\mathcal M(\mathbf r)} R(\Delta) = \sum_{\ell=1}^L T_\ell(r_\ell),
```

attained at Δ\_**r** = (\[M\*\_ℓ\]\_{r\_ℓ}Σ\_ℓ^{-1/2})\_ℓ, the blockwise truncated weighted SVD. Under (S3), T\_ℓ(r) ≤ C\_ℓ²r^{1−2α\_ℓ}/(2α\_ℓ − 1) for r ≥ 1.

*Proof.* By the risk split, R(Δ) is a sum of terms, the ℓ-th depending only on Δ\_ℓ. The constraint Δ ∈ 𝓜(**r**) is also a product of per-block constraints. So the minimum is the sum of per-block minima, and each is T\_ℓ(r\_ℓ), attained at the stated point, by Lemma 1 applied with Σ\_ℓ in place of Σ. The tail bound is Lemma 1's. ∎

### Lemma B.2: estimation error is the total parameter count over n

Part A's noise bound treats the update as one matrix of rank ∑\_ℓ 2r\_ℓ and would charge (∑\_ℓ r\_ℓ)(D + k)/n, billing every layer for every other layer's width. A covering of the block-rank set fixes this.

**Lemma B.N (block-rank net).** For **s** = (s\_ℓ) let 𝒯(**s**) = {V = (V\_ℓ) : rank V\_ℓ ≤ s\_ℓ, ∑\_ℓ ‖V\_ℓ‖\_F² ≤ 1}, with V\_ℓ ∈ ℝ^{k×d\_ℓ}. For ε ∈ (0, 1\] there is an ε-net 𝒩 ⊂ 𝒯(**s**) in Frobenius norm with

```latex
\log|\mathcal N| \le \sum_\ell s_\ell (w_\ell+1)\log\frac{18}{\varepsilon} + L_+(\mathbf s)\log\frac6\varepsilon .
```

*Proof.* Set ε′ = ε/2 and drop blocks with s\_ℓ = 0, which are zero. For each active block, the set of rank-≤ s\_ℓ matrices with unit Frobenius norm has an ε′-net 𝒩\_ℓ of size at most (9/ε′)^{s\_ℓ(w\_ℓ+1)} (Candès and Plan 2011, Lemma 3.1). The unit ball of ℝ^{L\_+} has an ε′-net 𝒩\_t of size at most (3/ε′)^{L\_+}. Take 𝒩 = {(t\_ℓV̄\_ℓ)\_ℓ : t ∈ 𝒩\_t, V̄\_ℓ ∈ 𝒩\_ℓ} ⊂ 𝒯(**s**). Given V ∈ 𝒯(**s**), write V\_ℓ = t\_ℓV̄\_ℓ with t\_ℓ = ‖V\_ℓ‖\_F and ‖V̄\_ℓ‖\_F = 1, and choose t′, V̄′\_ℓ within ε′ of t, V̄\_ℓ. Then ‖t\_ℓV̄\_ℓ − t′\_ℓV̄′\_ℓ‖\_F ≤ t\_ℓε′ + |t\_ℓ − t′\_ℓ|, and summing squares with (p + q)² ≤ 2p² + 2q² gives a total error at most √(4ε′²) = ε. ∎

**Lemma B.2 (oracle inequality).** On ℰ₀ (Lemma 0 for the joint Σ, valid under (S4)), for every **r** with 0 ≤ r\_ℓ ≤ m\_ℓ, with probability at least 1 − δ over the noise,

```latex
R(\hat\Delta_{\mathbf r}) \le 12\sum_{\ell} T_\ell(r_\ell) + c_2\,\frac{\sigma^2\big(|\mathbf r|_w + \log(1/\delta)\big)}{n}, \qquad c_2 = 3072 .
```

*Proof.* Let a = ‖Δ̂\_**r** − Δ\*‖\_{Σ̂}, b = ‖Δ\_**r** − Δ\*‖\_{Σ̂} with Δ\_**r** from Lemma B.1, and U = Δ̂\_**r** − Δ\_**r** ∈ 𝓜(2**r**).

*Step 1 (basic inequality).* Exactly as in Lemma 2: a² ≤ b² + (2/n)⟨E, XUᵀ⟩.

*Step 2 (whitened noise process).* Let X̃ = XΣ^{-1/2} and H = EᵀX̃/√n ∈ ℝ^{k×D}. A trace computation gives (1/√n)⟨E, XUᵀ⟩ = ⟨H, UΣ^{1/2}⟩. Conditional on X, for fixed V,

```latex
\langle H, V\rangle \sim \mathcal N\!\big(0,\ \sigma^2\operatorname{tr}(V\tilde\Sigma V^\top)\big), \qquad \tilde\Sigma = \Sigma^{-1/2}\hat\Sigma\Sigma^{-1/2} \preceq \tfrac32 I \ \text{on } \mathcal E_0,
```

so its variance is at most (3/2)σ²‖V‖\_F². Since Σ is block-diagonal, V = UΣ^{1/2} has blocks V\_ℓ = U\_ℓΣ\_ℓ^{1/2} of the same ranks, and ‖V‖\_F = ‖U‖\_Σ. So V/‖V‖\_F ∈ 𝒯(2**r**), and with φ = sup over V ∈ 𝒯(2**r**) of ⟨H, V⟩,

```latex
\tfrac2n\langle E, XU^\top\rangle \le \tfrac{2}{\sqrt n}\,\varphi\,\|U\|_\Sigma \le 2\lambda\,\|U\|_{\hat\Sigma}, \qquad \lambda := \sqrt{2/n}\;\varphi,
```

using ‖U‖\_Σ ≤ √2‖U‖\_{Σ̂} on ℰ₀.

*Step 3 (net to set).* Take the 1/8-net 𝒩 of 𝒯(2**r**) from Lemma B.N. For V ∈ 𝒯(2**r**) pick V′ ∈ 𝒩 with ‖V − V′‖\_F ≤ 1/8. The difference has block ranks at most 4r\_ℓ. Splitting each block's SVD into its top and bottom halves writes it as A + B with A, B ∈ ‖V − V′‖\_F · 𝒯(2**r**). Hence ⟨H, V − V′⟩ ≤ 2φ/8, and taking the supremum gives φ ≤ (4/3) max over 𝒩 of ⟨H, V′⟩.

*Step 4 (Gaussian maximum).* Each ⟨H, V′⟩ is centred Gaussian with variance at most (3/2)σ². A union bound gives, with probability at least 1 − δ, max over 𝒩 ≤ σ√(3/2)·√(2 log|𝒩| + 2 log(1/δ)). By Lemma B.N with ε = 1/8, using w\_ℓ + 1 ≤ 2w\_ℓ and L\_+ ≤ |**r**|\_w,

```latex
\log|\mathcal N| \le (4\log 144 + \log 48)\,|\mathbf r|_w \le 24\,|\mathbf r|_w,
\qquad\text{so}\qquad
\lambda^2 = \frac{2\varphi^2}{n} \le \frac{256\,\sigma^2\big(|\mathbf r|_w + \log(1/\delta)\big)}{n}.
```

*Step 5 (conclude).* Steps 3 and 4 of Lemma 2 apply verbatim: a² ≤ 4b² + 6λ², R(Δ̂\_**r**) ≤ 2a², and b² ≤ (3/2)∑\_ℓ T\_ℓ(r\_ℓ). So R(Δ̂\_**r**) ≤ 12∑\_ℓ T\_ℓ(r\_ℓ) + 12λ², which is the claim with c₂ = 12 · 256. ∎

**Remarks.** The bound has no log L factor: the active-block term L\_+ in the net is absorbed because each active block costs at least w\_ℓ ≥ 1 parameters. With L = 1 it recovers Lemma 2 up to constants. The constant 3072 is not optimized.

### Theorem B1 (i): the threshold allocation

Let β = c₂σ²/(12n) = 256σ²/n and define the allocation objective

```latex
F(\mathbf r) = \sum_\ell T_\ell(r_\ell) + \beta\,|\mathbf r|_w ,
```

so that Lemma B.2 reads R(Δ̂\_**r**) ≤ 12F(**r**) + c₂σ²log(1/δ)/n. Index directions by items (ℓ, i), 1 ≤ i ≤ m\_ℓ, with value v\_{ℓ,i} = s\_{ℓ,i}² − βw\_ℓ, weight w\_ℓ, and density ρ\_{ℓ,i} = s\_{ℓ,i}²/w\_ℓ − β.

**Greedy allocation.** List the items with ρ > 0 by decreasing density, breaking ties by (ℓ, i) lexicographically. Take them in that order while the total weight stays at most P, and stop at the first item that does not fit (the *rejected* item, if any). Let **r**^G count the items taken from each layer, and let μ be the rejected item's density (μ = 0 if none is rejected).

**Theorem B1 (i).**

1. *Threshold form.* For every ℓ, #{i : ρ\_{ℓ,i} > μ} ≤ r^G\_ℓ ≤ #{i : ρ\_{ℓ,i} ≥ μ}. Without ties, r^G\_ℓ = #{i : s\_{ℓ,i}² > (β + μ)w\_ℓ}.
2. *Exact at the budget it uses.* F(**r**^G) = min{F(**r**) : |**r**|\_w ≤ |**r**^G|\_w}.
3. *Near-exact at the budget P.* F(**r**^G) ≤ min over ℛ\_P of F + v\_rej, where v\_rej ≤ max\_ℓ s\_{ℓ, r^G\_ℓ+1}² is the rejected item's value (0 if none). That is one direction of one layer.
4. *Non-binding budget.* If nothing is rejected, **r**^G minimizes F over ℛ\_P, and r^G\_ℓ = #{i : s\_{ℓ,i}² > βw\_ℓ}: Part A's rule, layer by layer.

Consequently LoRA ERM with ranks **r**^G satisfies, with probability at least 1 − 2δ,

```latex
R(\hat\Delta_{\mathbf r^G}) \le 12\Big(\min_{\mathbf r\in\mathcal R_P} F(\mathbf r) + v_{\rm rej}\Big) + \frac{c_2\,\sigma^2\log(1/\delta)}{n}.
```

*Proof.* **Step 1 (reformulate).** Since T\_ℓ(r) = T\_ℓ(0) − ∑\_{i≤r} s\_{ℓ,i}²,

```latex
F(\mathbf r) = \sum_\ell T_\ell(0) - \sum_\ell\sum_{i\le r_\ell} v_{\ell,i}.
```

Minimizing F over ranks with |**r**|\_w ≤ Q is maximizing the total value of a selection of items of total weight at most Q, under the constraint that each layer's selection is a prefix {1, …, r\_ℓ}.

**Step 2 (the prefix constraint is free).** Drop the prefix constraint to get an ordinary 0/1 knapsack. Within a layer, all items have the same weight w\_ℓ and values non-increasing in i. Replacing a layer's selected items by the same number of leading items keeps the weight and does not lower the value. So the knapsack optimum is attained by a prefix selection, and both problems have the same optimal value. Items with v ≤ 0 never help and can be dropped. The tie-breaking rule keeps the greedy order consistent with the order within each layer, so the greedy selection is a prefix in every layer and corresponds to **r**^G.

**Step 3 (LP relaxation).** For the fractional knapsack (x\_j ∈ \[0, 1\]), an optimal solution takes items in decreasing density and fills the remaining capacity with a fraction of the first item that does not fit (Dantzig 1957). The greedy rule takes exactly the integral part of that solution. Write IP(Q) and LP(Q) for the integer and fractional optima at capacity Q, and val(G) for the greedy value; always val(G) ≤ IP(Q) ≤ LP(Q).

- At Q = |**r**^G|\_w the fractional solution is integral, so LP(Q) = val(G) and greedy is optimal. This is item 2.
- At Q = P, LP(P) ≤ val(G) + v\_rej, since the fraction taken of the rejected item is at most 1. This is item 3, and with no rejected item it is item 4.

Item 1 holds because the greedy rule takes every positive item denser than the rejected one and none sparser. The final bound combines item 3 with Lemma B.2. ∎

**Note.** **r**^G uses the true weighted spectra, so it is an oracle allocation. Part (ii) below replaces them with the class envelopes, which gives a data-independent allocation; the experiments estimate the spectra.

### Theorem B1 (ii)–(iii): closed form and minimax optimality

Assume (S3) and write γ\_ℓ = 1/(2α\_ℓ). The *envelope* of layer ℓ has singular values C\_ℓ i^{−α\_ℓ}, i ≤ m\_ℓ, and tail T̄\_ℓ(r) = ∑\_{r\<i≤m\_ℓ} C\_ℓ²i^{−2α\_ℓ}. Every Δ\* ∈ 𝒜 = ∏\_ℓ 𝒜\_ℓ has T\_ℓ ≤ T̄\_ℓ pointwise, with equality for the envelope target Δ̄\* whose weighted blocks have exactly the envelope singular values. Let F̄ be F with T̄\_ℓ in place of T\_ℓ, so F(**r**; Δ\*) ≤ F̄(**r**) for every Δ\* ∈ 𝒜.

**Theorem B1 (ii) (closed form).** Greedy applied to the envelope gives a data-independent allocation **r**^E; let τ\* = β + μ be its threshold (μ the rejected envelope item's density, 0 if none). For τ > 0 set

```latex
\rho_\ell(\tau) = \min\Big(m_\ell,\ \Big\lfloor \Big(\frac{C_\ell^2}{\tau\, w_\ell}\Big)^{\gamma_\ell}\Big\rfloor\Big), \qquad g(\tau) = \sum_\ell w_\ell \min\Big(m_\ell,\ \Big(\frac{C_\ell^2}{\tau\, w_\ell}\Big)^{\gamma_\ell}\Big),
```

and τ\_P = inf{τ > 0 : g(τ) ≤ P} (so τ\_P = 0 when P is at least the full capacity ∑\_ℓ w\_ℓm\_ℓ). g is continuous and non-increasing, so g(τ\_P) = P whenever τ\_P > 0. Let τ̄ = max(β, τ\_P). Then:

1. *Exact form.* ρ⁺\_ℓ(τ\*) ≤ r^E\_ℓ ≤ ρ\_ℓ(τ\*), where ρ⁺\_ℓ is ρ\_ℓ with the count taken strictly above the threshold (> in place of ≥). When no envelope direction sits exactly at τ\*, the two agree and r^E\_ℓ = ρ\_ℓ(τ\*).
2. *Where the threshold sits.* β ≤ τ\* ≤ τ̄.
3. *The formula is a lower bound.* r^E\_ℓ ≥ ρ̃\_ℓ for every ℓ, where ρ̃\_ℓ = min(m\_ℓ, #{i : C\_ℓ²i^{−2α\_ℓ} ≥ τ\_P w\_ℓ and C\_ℓ²i^{−2α\_ℓ} > β w\_ℓ}) counts the directions at or above the budget level and strictly above the noise floor (so ρ̃\_ℓ = ρ\_ℓ(τ\_P) when τ\_P > β).
4. *Rounding gap.* ∑\_ℓ w\_ℓ(r^E\_ℓ − ρ̃\_ℓ) < ∑\_ℓ w\_ℓ, and r^E = ρ̃ exactly when τ\_P ≤ β.

With a common exponent α (γ = 1/(2α)), a binding budget and no layer capped at m\_ℓ, the continuous solution of g(τ) = P is explicit:

```latex
\Big(\frac{C_\ell^2}{\tau_P w_\ell}\Big)^{\gamma} = P\cdot\frac{(C_\ell^2/w_\ell)^{\gamma}}{\sum_m w_m^{1-\gamma}C_m^{2\gamma}} ,
```

so by items 3–4 the greedy ranks are these values rounded down, plus fewer than ∑\_ℓ w\_ℓ parameters of extra allocation in total.

*Proof.* Envelope densities are C\_ℓ²i^{−2α\_ℓ}/w\_ℓ − β, decreasing in i, and the items of layer ℓ with C\_ℓ²i^{−2α\_ℓ} ≥ τw\_ℓ number exactly ρ\_ℓ(τ). Item 1 is Theorem B1(i), item 1, restated with this count.

*Item 2.* Only items of positive value are considered, so τ\* ≥ β (with equality when nothing is rejected). The items with envelope density at least τ̄ come first in greedy order, and their total weight is ∑\_ℓ w\_ℓρ\_ℓ(τ̄) ≤ g(τ̄) ≤ g(τ\_P) ≤ P, using ⌊x⌋ ≤ x and that g is non-increasing. So all of them fit, and any rejected item has density below τ̄, which gives τ\* ≤ τ̄.

*Item 3.* If τ\_P > β, the directions counted by ρ̃\_ℓ have density at least τ̄ and are all taken, by the argument for item 2. If τ\_P ≤ β, they are exactly the positive-value directions, whose total weight is at most g(β) ≤ P, so all are taken.

*Item 4.* If τ\_P ≤ β, every positive-value item fits (their weight is at most g(β) ≤ P), so nothing is rejected and greedy takes exactly the positive-value directions: r^E = ρ̃. Otherwise g(τ\_P) = P, and since min(m, ⌊x⌋) ≥ min(m, x) − 1, the formula spends ∑\_ℓ w\_ℓρ̃\_ℓ = ∑\_ℓ w\_ℓρ\_ℓ(τ\_P) > P − ∑\_ℓ w\_ℓ (strict, because ⌊x⌋ > x − 1), while greedy spends at most P. ∎

*Correction note.* An earlier version stated r^E\_ℓ = ρ\_ℓ(max(β, τ\_P)) as an identity "up to ties and rounding"; read literally that is false (two layers, P = 3: greedy gives (1, 2), the formula (1, 1)). Items 3–4 are the exact replacement. ρ̃ counts only directions strictly above the noise floor because greedy never takes a direction exactly at it (a second issue found in the formalization: with C² = β = w = 1, greedy takes nothing while ρ(β) = 1). Found during the Lean formalization.

**Theorem B1 (iii) (minimax optimality).** Let 𝔈\_P be the estimators whose output lies in 𝓜(**r**) for some **r** ∈ ℛ\_P, where **r** may depend on the data. Define

```latex
A_P = \min_{\mathbf r\in\mathcal R_P}\sum_\ell \bar T_\ell(r_\ell), \qquad U_0 = \sum_\ell C_\ell^{1/\alpha_\ell}\Big(\frac{\sigma^2 w_\ell}{n}\Big)^{1-\gamma_\ell}.
```

Assume Gaussian design and that every layer satisfies Part A's interior conditions: 1 ≤ ρ\_ℓ := (C\_ℓ²/(βw\_ℓ))^{γ\_ℓ} ≤ m\_ℓ − 1, and the lower-bound conditions of Theorem A(ii) for dimensions (k, d\_ℓ). Then:

- *Lower bound.* inf over Δ̂ ∈ 𝔈\_P of sup over 𝒜 of E R(Δ̂) ≥ max(A\_P, (c/2)U₀), with c from Theorem A(ii).
- *Upper bound.* For every Δ\* ∈ 𝒜, with probability at least 1 − 2δ, R(Δ̂\_{**r**^E}) ≤ 12(A\_P + K\_αU₀ + v̄\_rej) + c₂σ²log(1/δ)/n, where K\_α = 256(2 + max\_ℓ 1/(2α\_ℓ − 1)) and v̄\_rej is the envelope greedy's rejected value, at most one envelope direction.

So for fixed δ, LoRA ERM with the envelope allocation is minimax-optimal over budget-P adapters up to constants depending only on the α\_ℓ, apart from the one-direction rounding term.

*Proof of the lower bound.* **Approximation floor.** Take the target Δ̄\* ∈ 𝒜. Any Δ̂ ∈ 𝔈\_P lies in some 𝓜(**r**) with **r** ∈ ℛ\_P, so by Lemma B.1, R(Δ̂) ≥ min over ℛ\_P of ∑\_ℓ T̄\_ℓ(r\_ℓ) = A\_P surely.

**Estimation floor (any estimator).** Whitening each block (x\_ℓ ↦ Σ\_ℓ^{-1/2}x\_ℓ) reduces to isotropic, independent blocks w\_ℓ \~ N(0, I) and targets M\_ℓ. For each ℓ, let π\_ℓ be uniform on Part A's packing {M\_{ℓ,j}} for dimensions (k, d\_ℓ), and take the product prior π = ⊗\_ℓ π\_ℓ, which is supported in 𝒜. The risk splits, so the Bayes risk is ∑\_ℓ E\_π‖M̂\_ℓ − M\_ℓ‖\_F². Fix ℓ and give the estimator the other blocks' targets (M\_m)\_{m≠ℓ} for free, which can only lower its risk. Then z − ∑\_{m≠ℓ}M\_mw\_m = M\_ℓw\_ℓ + ξ, and the remaining data are independent of M\_ℓ. So the problem is Part A's single-layer problem. Fano's inequality bounds the *average* error over the uniform prior, so Steps 4–6 of Theorem A(ii) give E\_π‖M̂\_ℓ − M\_ℓ‖\_F² ≥ cC\_ℓ^{1/α\_ℓ}(σ²d′\_ℓ/n)^{1−γ\_ℓ} with d′\_ℓ = max(d\_ℓ, k) ≥ w\_ℓ/2. Since (1/2)^{1−γ\_ℓ} ≥ 1/2, summing over ℓ gives Bayes risk ≥ (c/2)U₀, and the minimax risk is at least the Bayes risk. ∎

*Proof of the upper bound.* For every Δ\* ∈ 𝒜, Lemma B.2 and F ≤ F̄ give R(Δ̂\_{**r**^E}) ≤ 12F̄(**r**^E) + c₂σ²log(1/δ)/n, and (i) applied to the envelope gives F̄(**r**^E) ≤ min over ℛ\_P of F̄ + v̄\_rej. It remains to show min over ℛ\_P of F̄ ≤ A\_P + K\_αU₀.

1. *Unconstrained per-layer choice.* Let r⁰\_ℓ = ⌈ρ\_ℓ⌉. Exactly as in the proof of Theorem A(i), with βw\_ℓ as the noise floor, T̄\_ℓ(r⁰\_ℓ) + βw\_ℓr⁰\_ℓ ≤ (2 + 1/(2α\_ℓ − 1))βw\_ℓρ\_ℓ. Also βw\_ℓρ\_ℓ = C\_ℓ^{1/α\_ℓ}(256σ²w\_ℓ/n)^{1−γ\_ℓ} ≤ 256C\_ℓ^{1/α\_ℓ}(σ²w\_ℓ/n)^{1−γ\_ℓ}. Summing, F̄(**r**⁰) ≤ K\_αU₀.
2. *Combine with the budget.* Let **r**^P attain A\_P and set **r** = min(**r**^P, **r**⁰) componentwise. It is feasible, since it is below **r**^P. Each T̄\_ℓ is non-increasing, so T̄\_ℓ(min(a, b)) = max(T̄\_ℓ(a), T̄\_ℓ(b)) ≤ T̄\_ℓ(a) + T̄\_ℓ(b), and |**r**|\_w ≤ |**r**⁰|\_w. Hence

```latex
\min_{\mathcal R_P}\bar F \le \bar F(\mathbf r) \le \sum_\ell \bar T_\ell(r^P_\ell) + \bar F(\mathbf r^0) \le A_P + K_\alpha U_0. \qquad\blacksquare
```

**Reading.** The upper bound is a constant times A\_P + U₀ and the lower bound is at least half of A\_P + (c/2)U₀. The budget's cost (A\_P) and the cost of finite data (U₀) simply add, and the envelope allocation pays each only up to a constant.

### Theorem B2: when a uniform rank is optimal

Take a common exponent α > 1/2, write γ = 1/(2α), p = 2α − 1 > 0, a\_ℓ = C\_ℓ²/(2α − 1) and W = ∑\_ℓ w\_ℓ. Lemma B.1's tail bound gives the envelope approximation bound Φ(**r**) = ∑\_ℓ a\_ℓr\_ℓ^{−p}. Relax ranks to real numbers r\_ℓ > 0 and compare allocations that spend the whole budget, ∑\_ℓ w\_ℓr\_ℓ = P.

**Theorem B2.**

1. *Optimal split.* The minimum of Φ over allocations that spend P is

   ```latex
   \Phi_{\rm opt} = \Big(\sum_\ell a_\ell^{\gamma}w_\ell^{1-\gamma}\Big)^{2\alpha}P^{-p}, \qquad\text{attained at } r_\ell \propto (a_\ell/w_\ell)^{\gamma},
   ```

   which is the allocation of Theorem B1(ii).
2. *Uniform split.* r\_ℓ = P/W gives Φ\_unif = (∑\_ℓ a\_ℓ)W^p P^{−p}.
3. *Ratio.*

   ```latex
   \frac{\Phi_{\rm unif}}{\Phi_{\rm opt}} = \frac{\big(\sum_\ell a_\ell\big)\big(\sum_\ell w_\ell\big)^{2\alpha-1}}{\Big(\sum_\ell a_\ell^{\gamma}\, w_\ell^{1-\gamma}\Big)^{2\alpha}} \ \ge\ 1,
   ```

   with equality if and only if a\_ℓ ∝ w\_ℓ, i.e. C\_ℓ²/w\_ℓ is the same for every layer.
4. *Total bound.* Both allocations spend exactly P parameters, so their estimation terms βP are equal. The gap in the full bound Φ + βP is exactly Φ\_unif − Φ\_opt ≥ 0.

*Proof.* Write u\_ℓ = w\_ℓr\_ℓ for the parameters spent on layer ℓ and b\_ℓ = a\_ℓw\_ℓ^p, so Φ = ∑\_ℓ b\_ℓu\_ℓ^{−p} subject to ∑\_ℓ u\_ℓ = P.

*Item 1.* Hölder's inequality with exponents p + 1 and (p + 1)/p gives

```latex
\sum_\ell b_\ell^{\frac1{p+1}} = \sum_\ell \big(b_\ell u_\ell^{-p}\big)^{\frac1{p+1}} u_\ell^{\frac p{p+1}} \le \Big(\sum_\ell b_\ell u_\ell^{-p}\Big)^{\frac1{p+1}}\Big(\sum_\ell u_\ell\Big)^{\frac p{p+1}} .
```

Raising to the power p + 1 = 2α gives Φ ≥ (∑\_ℓ b\_ℓ^{1/(2α)})^{2α}P^{−p}. Equality holds iff b\_ℓu\_ℓ^{−p} ∝ u\_ℓ, i.e. u\_ℓ ∝ b\_ℓ^{1/(2α)}, equivalently r\_ℓ ∝ (a\_ℓ/w\_ℓ)^γ. Finally b\_ℓ^{1/(2α)} = a\_ℓ^γw\_ℓ^{1−γ}.

*Item 2.* Substitute u\_ℓ = w\_ℓP/W: Φ = ∑\_ℓ a\_ℓw\_ℓ^p(w\_ℓP/W)^{−p} = (∑\_ℓ a\_ℓ)(W/P)^p.

*Item 3.* The ratio is item 2 over item 1. Hölder again, with exponents 1/γ and 1/(1 − γ), gives ∑\_ℓ a\_ℓ^γw\_ℓ^{1−γ} ≤ (∑a\_ℓ)^γ(∑w\_ℓ)^{1−γ}. Raising to the power 2α = 1/γ shows the ratio is at least 1, with equality iff a\_ℓ ∝ w\_ℓ.

*Item 4.* Immediate from ∑\_ℓ w\_ℓr\_ℓ = P for both allocations. ∎

**Scope.** B2 compares worst-case (envelope) bounds over a continuous relaxation. With integer ranks of at least 1 the rounding changes each layer's spend by less than w\_ℓ. For unequal exponents α\_ℓ there is no closed-form ratio, but Theorem B1(ii) still gives the optimal split, and layers with slower decay receive more rank as n or P grows.

### Proposition B4: a computable pilot rule

Theorem B1 needs the true spectra or the class parameters. Proposition B4 replaces them with the spectra of one full-rank pilot fit and keeps the oracle guarantee up to a factor of 4 in the objective, when the budget does not bind. This is the rule the experiments implement.

**Pilot rule.** Fit OLS, Δ̂^OLS = ZᵀX(XᵀX)^{−1}. For each layer form M̂\_ℓ = Δ̂^OLS\_ℓ Σ̂\_ℓ^{1/2}, where Σ̂\_ℓ is the ℓ-th diagonal block of Σ̂, with singular values ŝ\_{ℓ,1} ≥ ŝ\_{ℓ,2} ≥ ⋯. Set

```latex
\hat r_\ell = \#\{\, i : \hat s_{\ell,i}^2 \ge \beta\, w_\ell \,\}, \qquad \beta = \frac{256\,\sigma^2}{n},
```

and fit LoRA ERM with block ranks **r̂**.

**Proposition B4.** Assume (S1), (S2), (S4), δ ≤ 1/e and log(L/δ) ≤ w\_ℓ for every ℓ. With probability at least 1 − 5δ:

1. F(**r̂**) ≤ 4 min over **r** of F(**r**), and the minimum has the closed form ∑\_ℓ∑\_i min(s\_{ℓ,i}², βw\_ℓ);
2. R(Δ̂\_{**r̂**}) ≤ 96 min over **r** of F(**r**) + c₂σ²log(1/δ)/n.

The minimum is over all **r**, so this is the non-binding-budget case of Theorem B1, achieved without oracle knowledge.

*Proof.* Work on ℰ₀ and write S = Σ^{-1/2}Σ̂Σ^{-1/2}, whose eigenvalues lie in \[1/2, 3/2\]. Its diagonal blocks S\_ℓℓ = Σ\_ℓ^{-1/2}Σ̂\_ℓΣ\_ℓ^{-1/2} have eigenvalues in the same range by interlacing.

*Step 1 (pilot error, per block).* With Q̃ = XΣ̂^{-1/2}/√n, which has orthonormal columns,

```latex
N := (\hat\Delta^{\rm OLS} - \Delta^*)\hat\Sigma^{1/2} = \tfrac1n E^\top X\hat\Sigma^{-1/2} = \tfrac{1}{\sqrt n}E^\top\tilde Q ,
```

so conditional on X, N ∈ ℝ^{k×D} has i.i.d. N(0, σ²/n) entries. Block ℓ's error is (Δ̂^OLS\_ℓ − Δ\*\_ℓ)Σ̂\_ℓ^{1/2} = NB\_ℓ, with B\_ℓ = Σ̂^{-1/2}J\_ℓΣ̂\_ℓ^{1/2} and J\_ℓ the coordinate injection of block ℓ. Then ‖B\_ℓ‖\_op² is the largest eigenvalue of Σ̂\_ℓ\[Σ̂^{-1}\]\_ℓℓ, which is similar to S\_ℓℓ\[S^{-1}\]\_ℓℓ and so at most (3/2)·2 = 3. The rows of NB\_ℓ are i.i.d. N(0, (σ²/n)B\_ℓᵀB\_ℓ), so NB\_ℓ has the law of N′B′ with N′ ∈ ℝ^{k×d\_ℓ} i.i.d. N(0, σ²/n) and ‖B′‖\_op ≤ √3. Gaussian matrix concentration and a union bound over the L blocks give, with probability at least 1 − δ, for every ℓ,

```latex
\eta_\ell := \|(\hat\Delta^{\rm OLS}_\ell - \Delta^*_\ell)\hat\Sigma_\ell^{1/2}\|_{op} \le \sqrt3\,\frac{\sigma}{\sqrt n}\Big(\sqrt{d_\ell}+\sqrt k+\sqrt{2\log(L/\delta)}\Big), \qquad \eta_\ell^2 \le \frac{27\,\sigma^2 w_\ell}{n},
```

using (p + q + t)² ≤ 3(p² + q² + t²) and log(L/δ) ≤ w\_ℓ.

*Step 2 (spectrum sandwich).* Write Δ\*\_ℓΣ̂\_ℓ^{1/2} = M\*\_ℓG\_ℓ with G\_ℓ = Σ\_ℓ^{-1/2}Σ̂\_ℓ^{1/2}. Since G\_ℓG\_ℓᵀ = S\_ℓℓ, the singular values of G\_ℓ lie in \[1/√2, √(3/2)\], and so σ\_i(M\*\_ℓG\_ℓ) lies between s\_{ℓ,i}/√2 and √(3/2)·s\_{ℓ,i}. Weyl's inequality adds at most η\_ℓ:

```latex
\tfrac{1}{\sqrt2}\,s_{\ell,i} - \eta_\ell \ \le\ \hat s_{\ell,i} \ \le\ \sqrt{\tfrac32}\,s_{\ell,i} + \eta_\ell .
```

*Step 3 (termwise comparison).* Fix ℓ and write φ = βw\_ℓ for its noise floor. For any rank r, F\_ℓ(r) := T\_ℓ(r) + φr = ∑\_{i≤r}φ + ∑\_{i>r}s\_{ℓ,i}². Because the s\_{ℓ,i} are sorted, the minimum over r is ∑\_i min(s\_{ℓ,i}², φ). By Step 1, η\_ℓ² ≤ (27/256)φ, so η\_ℓ ≤ 0.325√φ. The ŝ\_{ℓ,i} are sorted too, so i ≤ r̂\_ℓ exactly when ŝ\_{ℓ,i}² ≥ φ.

- *Kept directions (i ≤ r̂\_ℓ).* By Step 2, s\_{ℓ,i} ≥ √(2/3)(1 − 0.325)√φ ≥ 0.55√φ, so s\_{ℓ,i}² ≥ 0.304φ. The term contributes φ ≤ 3.29·min(s\_{ℓ,i}², φ).
- *Dropped directions (i > r̂\_ℓ).* By Step 2, s\_{ℓ,i} < √2(1 + 0.325)√φ ≤ 1.88√φ, so s\_{ℓ,i}² < 3.6φ. The term contributes s\_{ℓ,i}² ≤ 3.6·min(s\_{ℓ,i}², φ).

Every term is at most 4 min(s\_{ℓ,i}², φ). Summing over i and ℓ gives item 1.

*Step 4 (uniform oracle inequality).* **r̂** depends on the data, so Lemma B.2 is needed for all **r** at once. Apply it to each **r** with confidence δe^{−|**r**|\_w}. On ℰ₀ the failure probabilities sum to at most

```latex
\delta\prod_\ell \frac{1}{1-e^{-w_\ell}} \le \delta\,\exp\Big(2\sum_\ell e^{-w_\ell}\Big) \le e^{2/e}\,\delta < 2.1\,\delta ,
```

using 1/(1 − x) ≤ e^{2x} for x ≤ 1/2, and w\_ℓ ≥ log L + 1 (from log(L/δ) ≤ w\_ℓ and δ ≤ 1/e). So, simultaneously for all **r**, R(Δ̂\_**r**) ≤ 12∑\_ℓ T\_ℓ(r\_ℓ) + c₂σ²(2|**r**|\_w + log(1/δ))/n. Since 2c₂σ²/n = 24β, this is at most 24F(**r**) + c₂σ²log(1/δ)/n. Take **r** = **r̂** and apply item 1. The three events (ℰ₀, Step 1, Step 4) fail with total probability at most 5δ. ∎

**Remarks.**

- *Unknown σ.* Replace σ² with the residual estimate σ̂² = ‖Z − X(Δ̂^OLS)ᵀ‖\_F²/(k(n − D)). Step 3 tolerates any constant-factor error in the noise floor, so if σ̂²/σ² ∈ \[1/2, 2\] the result holds with a larger constant in place of 4.
- *Binding budget.* The rule to implement runs the greedy of Theorem B1(i) on the estimated densities ŝ\_{ℓ,i}²/w\_ℓ − β. Step 3 is termwise within a layer and does not cover the comparisons across layers that a binding budget forces, so this case is not proved; the experiments should test it.
- *Small n.* The OLS pilot needs n ≥ D. With a ridge or full fine-tune pilot, the proof goes through whenever the pilot's per-block error satisfies η\_ℓ² ≤ cβw\_ℓ for a small enough constant c, which is the property to check empirically, e.g. by comparing pilot spectra across two halves of the data.
- *Penalized selection.* The fully adaptive alternative minimizes (1/n)‖Z − XΔ̂\_**r**ᵀ‖\_F² + μσ²|**r**|\_w/n over **r** ∈ ℛ\_P, the multi-layer analogue of Bunea, She and Wegkamp's rank selection criterion. The same weighted union bound as in Step 4 should give the oracle bound min over ℛ\_P of F, including a binding budget. We do not pursue it: the argument is standard, and the block-rank ERM has no closed form, so the criterion cannot be computed at scale.

### Remarks, open gaps and novelty

**Small n.** (S4) asks for n ≳ D = ∑\_ℓ d\_ℓ, which is unrealistic for many layers. Part A's RSC remark transfers with one change: RSC is needed over 𝓜(2**r**) rather than over rank-2r matrices. Lemma B.N with Bernstein's inequality at each net point gives it with κ = 1/2 once n ≥ c\_K|**r**|\_w, the total adapter parameter count. Step 5 of Lemma B.2 then follows Part A's remark: split Δ̂\_**r** − Δ\* = U + (Δ\_**r** − Δ\*), apply RSC to U only, and use a fixed-matrix bound for Δ\_**r** − Δ\*. The result holds with constants scaled by 1/κ. The noise step is unchanged, because the covering bound never used n ≥ D.

**Open gaps.**

- **Coupled layers (Proposition B3, not done).** Everything above uses block-diagonal Σ. If the off-diagonal blocks are nonzero, the risk no longer splits and Lemma B.1 fails. The target statement: if ‖Σ\_diag^{-1/2}ΣΣ\_diag^{-1/2} − I‖\_op ≤ η < 1, then the risk is within factors (1 ± η) of the separable risk, so the separable allocation is within (1 + η)/(1 − η) of optimal. This sandwich step looks routine; the hard part is relating η to a real transformer, where blocks are different layers' activations under an NTK linearization.
- **Oracle spectra.** **r**^G needs the true weighted spectra and **r**^E needs (α\_ℓ, C\_ℓ). Proposition B4 removes this for a non-binding budget. The binding-budget pilot rule and the penalized criterion remain unproved.
- **Trainability.** The allocation can give a layer a rank below the √N threshold Jang et al. need for a benign landscape. The theory is about ERM, not gradient descent.
- **Constants.** c₂ = 3072 and K\_α are loose and not optimized.

**What is new relative to prior work.** Greedy importance-based allocation is AdaLoRA's heuristic, and water-filling is classical. As far as our search found, the following are new:

- the width-normalized threshold rule, derived from a risk bound rather than posited, with exact optimality at the budget it uses (Theorem B1(i));
- the block-rank covering bound, giving an estimation cost equal to the total adapter parameter count over n with no log L factor (Lemma B.2);
- minimax optimality under a parameter budget, with the budget cost A\_P and the data cost U₀ shown to add (Theorem B1(iii));
- the exact condition for a uniform rank to be optimal, and its loss otherwise (Theorem B2).

## Verification status (Lean 4)

Every result in Parts A and B is machine-checked in Lean 4 (Mathlib v4.36.0; 190 main declarations, branch optimal-lora-rank), using only Lean's standard axioms plus at most four classical theorems stated as hypotheses. The deterministic results, which carry most of the project's new content, use no hypotheses at all.

| Result | Lean declarations | Hypotheses still used |
| --- | --- | --- |
| Lemma 0 | lemma0 | SampleCovBound |
| Lemma 1 | lemma1, lemma1\_attained, lemma1\_sqrt | none |
| Lemma 2, sharp constant 72 | lemma2, lemma2\_sqrt | GaussianOpNormBound |
| Lemma 2, constant 3072 (one-layer case of Lemma B.2) | from lemmaB2\_uncond | none |
| Theorem A(i), sharp constant | theoremA\_i\_cond | GaussianOpNormBound |
| Theorem A(i), constant 6144 in place of 144 | theoremA\_i\_uncond | none |
| Theorem A(ii) | theoremA\_ii, theoremA\_ii\_sqrt | GrassmannianPacking, Fano |
| Lemma B.1 | lemmaB1, lemmaB1\_attained | none |
| Lemmas B.N and B.2 | lemmaBN\_uncond, lemmaB2\_uncond | none |
| Theorem B1(i) | B1i\_threshold, B1i\_exact, B1i\_near, B1i\_nonbinding | none |
| Theorem B1(ii), items 1–4 | B1ii\_item1, B1ii\_item1\_eq and the other B1ii\_ declarations | none |
| Theorem B1(iii), upper bound (per target; uniform over the class) | B1iii\_upper, B1iii\_upper\_max, B1iii\_upper\_risk\_unif | none |
| Theorem B1(iii), approximation floor | B1iii\_approx\_floor | none |
| Theorem B1(iii), estimation floor and lower bound | B1iii\_est\_floor, B1iii\_lower | GrassmannianPacking, Fano |
| Theorem B2 | B2\_ declarations | none |
| Proposition B4, Steps 2–4 and item 1 | pilot\_spectrum\_sandwich, B4\_item1, B4\_step4\_uncond | none |
| End-to-end probability statements (design event included) | \_joint forms | SampleCovBound (plus GaussianOpNormBound for sharp constants) |

**The four hypotheses.** All are textbook results, quoted from their sources in the Lean docstrings.

- *SampleCovBound*: sample-covariance concentration (Vershynin, *High-Dimensional Probability*, Thm. 4.6.1).
- *GaussianOpNormBound*: the operator norm of a Gaussian matrix (Gordon's inequality plus Gaussian concentration). Needed only for sharp constants.
- *GrassmannianPacking*: metric entropy of the Grassmannian (Pajor 1998).
- *Fano*: Fano's inequality in its standard average-error form (Wainwright 2019, Ch. 15; Yu 1997). Formalizing it needs a few KL lemmas that Mathlib lacks; estimated at 2–4 days, left for later.

Two further hypotheses used during the work, LowRankNet (Candès–Plan Lemma 3.1) and GaussianMaxBound, were proved in Lean and are no longer assumed.

**Not formalized:** the small-n RSC remarks, the sub-Gaussian-noise note, the penalized-selection remark and the two-sided (K-FAC) extension.

**Corrections found by the formalization:**

- Theorem B1(ii): the closed form was stated as an identity "up to rounding" and was false as written; it is now an exact four-item statement (lower bound, threshold location, rounding gap).
- Theorem B1(ii), items 3–4: directions exactly at the noise floor were counted by the formula but never taken by greedy; the count ρ̃ now excludes them.
- Theorem B1(ii), item 1: "up to ties" replaced by the sandwich ρ⁺(τ\*) ≤ r^E ≤ ρ(τ\*).
- Theorem B1(iii): the upper bound holds for each target Δ\* (probability per target), not with the supremum inside the probability.
- Proposition B4: constant 3.3 corrected to 3.29 (conclusion unchanged).
- Theorem A(ii): Fano citation corrected; the assumption c₁ ≤ 8 made explicit.

All constants in the paper were checked and hold.

## References

- Bunea, She, Wegkamp (2011). [Optimal selection of reduced rank estimators of high-dimensional matrices](https://projecteuclid.org/euclid.aos/1304947051). *Ann. Statist.* 39(2).
- Candès, Plan (2011). Tight oracle inequalities for low-rank matrix recovery from a minimal number of noisy random measurements. *IEEE Trans. Inf. Theory* 57(4).
- Jang, Lee, Ryu (2024). [LoRA Training in the NTK Regime has No Spurious Local Minima](https://proceedings.mlr.press/v235/jang24d.html). ICML.
- Ma, T. [LoRA Fine-Tuning as Reduced-Rank Regression in Frozen-Feature Models](https://terrytm.github.io/papers/staixlora.pdf). Submitted to STAI-X 2026.
- Negahban, Wainwright (2011). [Estimation of (near) low-rank matrices with noise and high-dimensional scaling](https://projecteuclid.org/journals/annals-of-statistics/volume-39/issue-2/Estimation-of-near-low-rank-matrices-with-noise-and-high/10.1214/10-AOS850.full). *Ann. Statist.* 39(2).
- Pajor (1998). Metric entropy of the Grassmann manifold. *Convex Geometric Analysis*, MSRI Publ. 34.
- Szarek (1982). Nets of Grassmann manifold and orthogonal group. *Proc. Research Workshop on Banach Space Theory*.
- Tsybakov (2009). *Introduction to Nonparametric Estimation*. Springer.
- Vershynin (2018). *High-Dimensional Probability*. Cambridge University Press.

Added for Part B:

- Dantzig (1957). Discrete-variable extremum problems. *Operations Research* 5(2).
- Zhang et al. (2023). AdaLoRA: Adaptive budget allocation for parameter-efficient fine-tuning. ICLR.

Bibliographic details for Candès–Plan, Dantzig, AdaLoRA, Pajor, Szarek, Tsybakov and Vershynin are from memory and need checking before submission.
