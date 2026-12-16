import Mathlib

/-!
# Named, cited hypotheses

This is the **only** file allowed to introduce unproved ingredients. Each one is a `structure`
with a single `Prop` field. Theorems take it as an explicit argument — never an `axiom` and never
a `sorry` — so `#print axioms` on every main theorem shows only Lean's standard axioms, and the
dependence on an unproved ingredient is visible in the theorem's signature
(`scripts/check_axioms.py` lists it per theorem).

Each hypothesis is stated in its source's generality (not tailored to our use), with the cited
statement quoted verbatim in its docstring. Every deviation from the source is recorded in
`notes/discrepancies.md` (H1–H4).

* `SampleCovBound`      — Vershynin, *HDP*, Thm 4.6.1 (two-sided bound on sub-gaussian matrices).
* `GaussianOpNormBound` — Gordon's theorem + Gaussian concentration (Vershynin 2010, Thm 5.32,
  Prop 5.34, Cor 5.35; Davidson–Szarek 2001, Thm II.13), one-sided form.
* `LowRankNet`          — ε-nets of low-rank unit-Frobenius matrices (Candès–Plan 2011, Lemma 3.1).
* `GaussianMaxBound`    — union bound + Gaussian Chernoff bound for a finite maximum
  (**discharged**: `LoraRank.gaussianMaxBound_holds`).

Planned for Phase 4 (not yet added): `FanoInequality`, `GrassmannPacking`.

Conventions shared by the statements below.
* A random object is a function on a probability space `(Ω, μ)`, `Ω : Type`.
* "Independent `N(0,1)` entries" for a random `m × n` matrix `A` means that the law of `A` is the
  product measure `stdGaussMatrix m n` (`HasLaw A (stdGaussMatrix m n) μ`).
* Singular values are Mathlib's `LinearMap.singularValues` of `Matrix.toEuclideanLin A`
  (0-indexed and non-increasing): the paper's `s₁(A) = ‖A‖` is index `0`, and `sₙ(A)` for an
  `m × n` matrix is index `n − 1`.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace LoraRank.Hyp

/-- The law of a random `m × n` matrix with independent standard normal entries. -/
noncomputable def stdGaussMatrix (m n : Type) [Fintype m] [Fintype n] : Measure (Matrix m n ℝ) :=
  Measure.pi fun _ : m => Measure.pi fun _ : n => gaussianReal 0 1

/-- `s_k(A)`, the singular values of a real matrix, 0-indexed: `sv0 A 0 = ‖A‖_op`. -/
noncomputable def sv0 {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (k : ℕ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues k

/-- **Sample-covariance concentration** (Vershynin, *High-Dimensional Probability*, 1st ed. 2018,
Theorem 4.6.1). Verbatim:

> **Theorem 4.6.1 (Two-sided bound on sub-gaussian matrices).** Let A be an m×n matrix whose rows
> Aᵢ are independent, mean zero, sub-gaussian isotropic random vectors in ℝⁿ. Then for any t ≥ 0
> we have
>   √m − CK²(√n + t) ≤ sₙ(A) ≤ s₁(A) ≤ √m + CK²(√n + t)      (4.21)
> with probability at least 1 − 2 exp(−t²). Here K = maxᵢ ‖Aᵢ‖_ψ₂.

with the definitions (same book)

> **Definition 3.2.1 (Isotropic random vectors).** A random vector X in ℝⁿ is called isotropic if
> Σ(X) = E XXᵀ = Iₙ.
>
> **Definition 3.4.1 (Sub-gaussian random vectors).** … The sub-gaussian norm of X is defined as
> ‖X‖_ψ₂ = sup_{x ∈ S^{n−1}} ‖⟨X, x⟩‖_ψ₂.
>
> (2.13)  ‖X‖_ψ₂ = inf { t > 0 : E exp(X²/t²) ≤ 2 }.

`C` is an absolute constant, quantified existentially as in the source. Formalization
(`notes/discrepancies.md`, H1): row `i` is `fun j => A ω i j`, and `⟨Aᵢ, x⟩ = (A *ᵥ x) i`;
"isotropic" is `E⟨Aᵢ, x⟩² = ‖x‖²` for all `x` (equivalent to `E AᵢAᵢᵀ = I`); "`‖Aᵢ‖_ψ₂ ≤ K`" is
`E exp(⟨Aᵢ, x⟩²/K²) ≤ 2` for unit `x` (equivalent to (2.13), whose infimum is attained by monotone
convergence); the conclusion holds for every `K > 0` bounding all `‖Aᵢ‖_ψ₂`, which is equivalent to
the source's `K = maxᵢ ‖Aᵢ‖_ψ₂`. The column index is nonempty (`[Nonempty n]`, i.e. `n ≥ 1`), as
in the source, where `sₙ(A)` and the sphere `S^{n−1}` presuppose `n ≥ 1`. Without it the statement is
false: with `n = 0` columns, `sₙ(A)` becomes `sv0 A (0 − 1) = sv0 A 0 = 0` (natural subtraction), and
`√m − CK²t > 0` for small `K` (H1; refuted in `final_review/SampleCovBound_is_false.lean`). -/
structure SampleCovBound : Prop where
  bound : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m n : Type} [Fintype m] [Fintype n] [Nonempty n] [DecidableEq n] (A : Ω → Matrix m n ℝ)
      (K : ℝ), 0 < K →
      (∀ i, Measurable fun ω => A ω i) →
      iIndepFun (fun i ω => A ω i) μ →
      (∀ i (x : n → ℝ), ∫ ω, (A ω *ᵥ x) i ∂μ = 0) →
      (∀ i (x : n → ℝ), ∫ ω, (A ω *ᵥ x) i ^ 2 ∂μ = x ⬝ᵥ x) →
      (∀ i (x : n → ℝ), x ⬝ᵥ x = 1 →
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((A ω *ᵥ x) i ^ 2 / K ^ 2)) ∂μ ≤ 2) →
      ∀ t : ℝ, 0 ≤ t →
        1 - ENNReal.ofReal (2 * Real.exp (-t ^ 2)) ≤
          μ {ω | √(Fintype.card m : ℝ) - C * K ^ 2 * (√(Fintype.card n : ℝ) + t) ≤
                sv0 (A ω) (Fintype.card n - 1) ∧
              sv0 (A ω) 0 ≤ √(Fintype.card m : ℝ) + C * K ^ 2 * (√(Fintype.card n : ℝ) + t)}

/-- **Operator norm of a Gaussian matrix, upper tail** (Gordon's theorem + Gaussian
concentration). From Vershynin, *Introduction to the non-asymptotic analysis of random matrices*
(2010, arXiv:1011.3027), verbatim:

> **Theorem 5.32 (Gordon's theorem for Gaussian matrices).** Let A be an N × n matrix whose entries
> are independent standard normal random variables. Then
>   √N − √n ≤ E s_min(A) ≤ E s_max(A) ≤ √N + √n.
>
> **Proposition 5.34 (Concentration in Gauss space, see [43]).** Let f be a real valued Lipschitz
> function on ℝⁿ with Lipschitz constant K, i.e. |f(x) − f(y)| ≤ K‖x − y‖₂ for all x, y ∈ ℝⁿ (such
> functions are also called K-Lipschitz). Let X be the standard normal random vector in ℝⁿ. Then
> for every t ≥ 0 one has
>   P{f(X) − E f(X) > t} ≤ exp(−t²/2K²).
>
> **Corollary 5.35 (Gaussian matrices, deviation; see [21]).** Let A be an N × n matrix whose
> entries are independent standard normal random variables. Then for every t ≥ 0, with probability
> at least 1 − 2 exp(−t²/2) one has
>   √N − √n − t ≤ s_min(A) ≤ s_max(A) ≤ √N + √n + t.
> *Proof.* Note that s_min(A), s_max(A) are 1-Lipschitz functions of matrices A considered as
> vectors in ℝ^{Nn}. The conclusion now follows from the estimates on the expectation
> (Theorem 5.32) and Gaussian concentration (Proposition 5.34).

([21] is Davidson–Szarek, *Local operator theory, random matrices and Banach spaces*, 2001,
Thm II.13, which states the two tails separately, each with `exp(−t²/2)`.)

Stated here is the **upper tail** that the proof of Corollary 5.35 gives (Theorem 5.32 for
`E s_max` and Proposition 5.34 for the 1-Lipschitz `s_max`), not the corollary's two-sided
statement, whose union over both tails costs a factor 2 (`notes/discrepancies.md`, H2). -/
structure GaussianOpNormBound : Prop where
  bound : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (A : Ω → Matrix m n ℝ),
    HasLaw A (stdGaussMatrix m n) μ →
    ∀ t : ℝ, 0 ≤ t →
      μ {ω | √(Fintype.card m : ℝ) + √(Fintype.card n : ℝ) + t < sv0 (A ω) 0} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / 2))

/-- **ε-nets of low-rank matrices** (Candès and Plan, *Tight oracle inequalities for low-rank
matrix recovery from a minimal number of noisy random measurements*, IEEE Trans. Inf. Theory 2011,
arXiv:1001.0339, Lemma 3.1). Verbatim:

> **Lemma 3.1 (Covering number for low-rank matrices)** Let S_r = {X ∈ ℝ^{n₁×n₂} : rank(X) ≤ r,
> ‖X‖_F = 1}. Then there exists an ǫ-net S̄_r for the Frobenius norm obeying
>   |S̄_r| ≤ (9/ǫ)^{(n₁+n₂+1)r}.

Deviations (`notes/discrepancies.md`, H3): the net is required to lie **inside** `S_r` (the source
does not assert this; its proof gives it when the nets of orthonormal-column matrices are taken as
maximal separated subsets, which the same volumetric count allows for `ε ≤ 1`), and `ε ∈ (0, 1]`
(the source leaves the range implicit; for `ε > 9` its bound is below 1). Norms are written
out: `‖X‖_F² = ∑ᵢⱼ Xᵢⱼ²`.

**Discharged**: `LoraRank.lowRankNet_holds` (`LoraRank/Prob/LowRankNet.lean`) proves it, with the
net inside `S_r`, via the factorization `X = (XV)Vᵀ` and an operator-norm net of the
orthonormal-column matrices. -/
structure LowRankNet : Prop where
  net : ∀ {m n : Type} [Fintype m] [Fintype n] (r : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∃ N : Finset (Matrix m n ℝ),
      (∀ Y ∈ N, Y.rank ≤ r ∧ ∑ i, ∑ j, Y i j ^ 2 = 1) ∧
      (∀ X : Matrix m n ℝ, X.rank ≤ r → ∑ i, ∑ j, X i j ^ 2 = 1 →
        ∃ Y ∈ N, ∑ i, ∑ j, (X - Y) i j ^ 2 ≤ ε ^ 2) ∧
      (N.card : ℝ) ≤ (9 / ε) ^ ((Fintype.card m + Fintype.card n + 1) * r)

/-- **Maximum of finitely many centred Gaussians** (union bound + Gaussian Chernoff bound): if
each `X_j` is `N(0, v_j)` with `v_j ≤ v` (no independence assumed), then
`P{maxⱼ X_j ≥ t} ≤ N exp(−t²/(2v))`.

No single cited statement has this form (`notes/discrepancies.md`, H4). It is the union bound
together with the Chernoff bound `P{g ≥ t} ≤ exp(−t²/(2v))` for `g ~ N(0, v)`, which follows from
the Gaussian MGF `E exp(λg) = exp(vλ²/2)`; cf. Vershynin, *HDP*, Proposition 2.1.2, verbatim:

> **Proposition 2.1.2 (Tails of the normal distribution).** Let g ∼ N(0, 1). Then for all t > 0,
> we have (1/t − 1/t³)·(1/√(2π)) e^{−t²/2} ≤ P{g ≥ t} ≤ (1/t)·(1/√(2π)) e^{−t²/2}.

and Proposition 5.34 of Vershynin (2010) quoted under `GaussianOpNormBound`, applied to the
1-Lipschitz linear functions. **Discharged**: `LoraRank.gaussianMaxBound_holds` proves it from
Mathlib's Gaussian MGF and sub-Gaussian Chernoff bound. -/
structure GaussianMaxBound : Prop where
  bound : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type} [Fintype ι] (X : ι → Ω → ℝ) (v : ℝ≥0),
    (∀ j, ∃ vj : ℝ≥0, vj ≤ v ∧ HasLaw (X j) (gaussianReal 0 vj) μ) →
    ∀ t : ℝ, 0 ≤ t →
      μ {ω | ∃ j, t ≤ X j ω} ≤ (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * v)))

/-- **Grassmannian packing** (paper's Lemma 3; Szarek 1982, Pajor 1998). There are absolute
constants `c₀, c₁ > 0` such that for all integers `1 ≤ r ≤ m/2` there exist `U₁, …, U_N ∈ ℝ^{m×r}`
with orthonormal columns, `log N ≥ c₁rm`, and `‖U_jU_jᵀ − U_kU_kᵀ‖_F ≥ c₀√r` for `j ≠ k`.

Source (Pajor, *Metric entropy of the Grassmann manifold*, Convex Geometric Analysis, MSRI Publ.
34, 1998, p. 187), verbatim: "**Proposition 8** (see [S2]). For any integers 1 ≤ k ≤ n such that
k ≤ n − k, for any q such that 1 ≤ q ≤ ∞ and for every ε > 0, we have
(c/ε)^d ≤ N(G_{n,k}, σ_q, εk^{1/q}) ≤ (C/ε)^d, where we set d = k(n − k) and c, C > 0 are
universal constants." Here `N` is the covering number ("the smallest cardinality of an ε-net",
§1) and `σ_q(E, F) = σ_q(P_E − P_F)`. Lemma 3 is its `q = 2` lower bound read through a maximal
separated set (which is a net), with `d = r(m − r) ≥ rm/2`; each subspace is represented by an
orthonormal basis `U_j`, so `P_j = U_jU_jᵀ`. The paper states this derivation and cites rather than
proves it. `c₁ ≤ 8` is included **without loss of generality** (shrinking `c₁` keeps the statement
true; decision D4). The Frobenius norm is written out as `√(∑ₐ∑_b (·)²)`. -/
structure GrassmannianPacking : Prop where
  bound : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ c₁ ≤ 8 ∧ ∀ m r : ℕ, 1 ≤ r → 2 * r ≤ m →
    ∃ (N : ℕ) (U : Fin N → Matrix (Fin m) (Fin r) ℝ),
      (∀ j, (U j)ᵀ * U j = 1) ∧ c₁ * r * m ≤ Real.log N ∧
      ∀ j k, j ≠ k → c₀ * √(r : ℝ) ≤
        √(∑ a, ∑ b, ((U j * (U j)ᵀ - U k * (U k)ᵀ) a b) ^ 2)

/-- **Fano's inequality, standard (testing) form** (Wainwright, *High-Dimensional Statistics*,
2019, Prop. 15.12 with the mutual-information bound (15.34); Yu, *Assouad, Fano, and Le Cam*,
1997, Lemma 3; Cover–Thomas Thm 2.10.1). For probability measures `P₁, …, P_N` (`N ≥ 2`) on a
common space with `KL(P_j ‖ P_k) ≤ b` for all `j, k`, every measurable test `ψ` has average error
`(1/N) ∑_j P_j(ψ ≠ j) ≥ 1 − (b + log 2)/log N`.

Source form (Wainwright Prop. 15.12, as cited in lecture notes; the book's text was not
available to us): for `J` uniform on `[M]` and `Z | J = j ∼ P_j`, any test satisfies
`P[ψ(Z) ≠ J] ≥ 1 − (I(Z; J) + log 2)/log M`, and (15.34) `I(Z; J) ≤ (1/M²) ∑_{j,k} KL(P_j ‖ P_k)`.
Combining the two, and bounding the average KL by its maximum, gives the statement here; `b` is
any upper bound on the maximum (equivalent to using the maximum itself). The guard `0 ≤ b` is
needed: with `b < 0` and all `P_j` equal, the right side would exceed the true value `1 − 1/N`.
KL is Mathlib's `InformationTheory.klDiv`. -/
structure Fano : Prop where
  bound : ∀ {𝒳 : Type} [MeasurableSpace 𝒳] (N : ℕ), 2 ≤ N → ∀ (P : Fin N → Measure 𝒳),
    (∀ j, IsProbabilityMeasure (P j)) → ∀ b : ℝ, 0 ≤ b →
    (∀ j k, InformationTheory.klDiv (P j) (P k) ≤ ENNReal.ofReal b) →
    ∀ ψ : 𝒳 → Fin N, Measurable ψ →
      1 - (b + Real.log 2) / Real.log N ≤
        (1 / (N : ℝ)) * ∑ j, (P j {x | ψ x ≠ j}).toReal

end LoraRank.Hyp
