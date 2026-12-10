# EllipsoidFitting

Given `m` independent Gaussian points `vᵢ ∼ 𝒩(0, I_d/d)` in `ℝᵈ`, when is there an origin-centered
ellipsoid passing through all of them? De la Cerda, Potechin, Tulsiani and Xu showed that the answer
changes at `m = d²/4`: below that sample size an ellipsoid fits with probability tending to one,
above it with probability tending to zero. This repository is a Lean 4 + Mathlib proof of a sharper
form of that phase transition. The window around `d²/4` in which the answer is not determined has
half-width at most

```text
g(d) = d^(31/16),
```

with prefactor one: for every sequence of sample sizes, the fitting probability tends to one if
`m(d) ≤ d²/4 − d^(31/16)` eventually and to zero if `m(d) ≥ d²/4 + d^(31/16)` eventually. The same
holds for every fixed half-width exponent strictly greater than `29/15`. This is a power saving over
the vanishing relative slack `o(d²)` of the original theorem.
[Lean theorems](challenge.lean)

A second, independent proof in [`tighter/`](tighter/main.lean) (Lake library `TighterWindow`)
narrows the window further, to relative width `K'·d^(−1/8)` around `d(d+1)/4` for some constant
`K' > 0`, which is a half-width of order `d^(15/8)`. It follows a different route, the Lindeberg comparison
of Koehler and Sohn, and is described in [The tighter window](#the-tighter-window).

The proof is complete and machine-checked: Lean `v4.36.0`, Mathlib `v4.36.0`, no `sorry`, no
`native_decide`, and the main theorems depend only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. The main library contains only what this proof uses, and it builds without warnings
apart from the two `sorry` placeholders of the challenge statement. The tighter window is checked
the same way, by its own axiom audit.

An informal account of the result and how it was formalized is in the
[accompanying blog post](https://sofia.lc/blog/ellipsoid_sharpened). The
[blueprint](https://sofia.lc/blog/ellipsoid_blueprint/) states the main steps of the proof with
their dependency graph, each linked to its Lean declarations; its source is in `blueprint/src/`.

```bash
lake exe cache get && lake build          # build
lake env lean scripts/check_axioms.lean   # axiom audit
python3 scripts/build.py                  # build, axiom audit and comparator in one step
```

The rest of this file explains the result and its proof:

- [The theorem](#the-theorem): the statements and the model they use.
- [The paper and what is new](#the-paper-and-what-is-new).
- [How the proof works](#how-the-proof-works): from the semidefinite certificates to the two analytic
  estimates.
- [The 31/16 window](#the-3116-window): the schedule and estimates of the `d^(31/16)` proof.
- [Relation to the paper](#relation-to-the-paper): where each source statement enters.
- [The tighter window](#the-tighter-window): the `d^(−1/8)` relative window and its proof.
- [Repository layout and building](#repository-layout-and-building).

## The theorem

[`challenge.lean`](challenge.lean) states two theorems, and [`solution.lean`](solution.lean) proves
them. For every sequence of sample sizes `m(d)`:

- `threshold_positive`: if `m(d) ≤ d²/4 − d^(31/16)` for all large `d`, the
  probability that an ellipsoid fits tends to 1;
- `threshold_negative`: if `m(d) ≥ d²/4 + d^(31/16)` for all large `d`, that
  probability tends to 0.

Both are in the namespace `EllipsoidFittingChallenge` and follow from `thirty_one_sixteenths` in
[`window/critical_thirty_one_sixteenths.lean`](window/critical_thirty_one_sixteenths.lean). There,
`criticalWindow_above_twenty_nine_fifteenths` gives the same two limits for every fixed half-width
exponent strictly greater than `29/15`. The proof is outlined in [The 31/16 window](#the-3116-window).

Neither theorem says anything inside the window, in particular at `m = d²/4`. The statements use
only the fit predicate and the Gaussian model, defined in [`model/basic.lean`](model/basic.lean) on
top of Mathlib alone:

```lean
/-- Λ ⪰ 0 (possibly degenerate) with vᵢᵀ Λ vᵢ = 1 for all i. -/
def IsFittingEllipsoid (Λ : Matrix (Fin d) (Fin d) ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  Λ.PosSemidef ∧ ∀ i, v i ⬝ᵥ (Λ *ᵥ v i) = 1
def HasEllipsoidFit (v : Fin m → Fin d → ℝ) : Prop :=
  ∃ Λ : Matrix (Fin d) (Fin d) ℝ, IsFittingEllipsoid Λ v

-- v₁,…,vₘ i.i.d. 𝒩(0, I_d/d)
def gaussianPoint (d) := Measure.pi fun _ : Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹
def gaussianSample (d m) := Measure.pi fun _ : Fin m => gaussianPoint d
def fitProb (d m) := gaussianSample d m {v | HasEllipsoidFit v}
```

`IsFittingEllipsoid` allows a degenerate (singular) `Λ`, as the paper does, and `Matrix.PosSemidef`
includes symmetry.

The two files form a [`lake comparator`](comparator.json) pair. `challenge.lean` imports only the
model and states the theorems with `sorry`; `solution.lean` imports the project and proves them.
`lake comparator` checks that the solution proves exactly the challenge's statements over the same
definitions, using no axiom beyond `propext`, `Quot.sound` and `Classical.choice`, and replays the
whole proof through Lean's kernel. A reader therefore needs to trust only `challenge.lean`,
`model/basic.lean` and Mathlib.

### Checks on the model

The following facts about the model are proved in `model/` and used by the proof.

- **Scale.** For `d ≥ 1`, a point of `gaussianPoint d` is `d^(−1/2)` times a standard Gaussian
  vector (`model/invariance:gaussianPoint_eq_map_smul`). The constructions themselves are not scale
  invariant (`𝓛(I) ≈ 𝟙`, the semicircle on `[−2, 2]` and the Marchenko–Pastur spectrum all assume
  `I_d/d`), and every probabilistic statement in the proof is made under `gaussianSample`.
- **Measurability.** `{v | HasEllipsoidFit v}` is the projection of a closed set in a σ-compact
  space, hence Borel (`measurableSet_hasEllipsoidFit`), so `noFitProb = 1 − fitProb` (`noFitProb_eq`).
  The failure estimates of the proof are phrased for arbitrary sets and combined by a union bound that
  holds for outer measures (`model/monotone:tendsto_zero_of_subset_iUnion`), so no construction map
  needs to be measurable.
- **Monotonicity in `m`.** Any `Λ` fitting `v₁, …, v_m` fits every prefix, so the fit probability is
  non-increasing in `m` (`model/monotone:fitProb_antitone`). The proof establishes the two
  conclusions at two calibrated integer sample sizes and transfers them to every sequence this way.
  The paper never states this step; on the refutation side it is indispensable.
- **Edge cases.** At `d = 0` the variance `(0 : ℝ≥0)⁻¹ = 0` gives `gaussianReal 0 0 = dirac 0`, which
  is harmless.

## The paper and what is new

The foundation is the paper

> S. de la Cerda, A. Potechin, M. Tulsiani, J. Xu,
> **Sharp Phase Transition for Ellipsoid Fitting**, [arXiv:2608.12415](https://arxiv.org/abs/2608.12415).
> Canonical version: [November 3, 2026 text (STOC 2027 #193)](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/193.pdf).

Its authors identified the threshold `m = d²/4`, reduced fitting and its refutation to an explicit
primal and dual certificate of a semidefinite program, built those certificates from a nonlinear
function of the sample Gram matrix, and developed the graph-matrix machinery that controls them: the
model, the SDP refutation and its weak duality, the Hermite graph-matrix expansion with its norm and
semicircle estimates, and the Marchenko–Pastur inverse analysis all come from it. The canonical
version supersedes arXiv v1; all theorem, section and equation numbers below refer to it.

New in this repository:

- an explicit construction with quantitative control: a polynomial activation with inverse-cubic
  gap, a common hereditary truncation of the graph expansion with explicit branching bounds, and
  integer calibration of the two sample sizes;
- the window `d^(31/16)`, which needs new estimates for the exact certificates: fourth moments of
  the horizontal collision that keep the Gaussian weights of the actual witness, and a vertical
  correction controlled at polynomial degree ([The 31/16 window](#the-3116-window));
- a sharp operator-norm bound `O(d^(−1/2+η))` on the projected identity `Π^⊥I`, which the dual
  positivity step needs at this construction's polynomial degree. The earlier version of the paper
  does not state an operator bound; the STOC 2027 version states one only at its own slower-growing
  degree (Corollary B.4);
- the whole argument machine-checked. Every declaration that formalizes a statement of the paper
  carries a `Paper:` line in its docstring, and every declaration of a construction component beyond
  the paper a `Component:` line naming its row in [Relation to the paper](#relation-to-the-paper), §2;
  `grep -rn "Paper:\|Component:" --include=*.lean .` lists them.

## How the proof works

This section is a map of the proof, from the certificates down to the estimates. The theorems say that
the fitting probability tends to 1 for `m ≤ d²/4 − g(d)` and to 0 for `m ≥ d²/4 + g(d)`, with
`g(d) = d^(31/16)`. Subsection 1 recalls the framework of the paper; the rest describes how this
development uses it. The schedule and the estimates of the `d^(31/16)` proof are in
[The 31/16 window](#the-3116-window). File names are relative to the repository root.

### 1. Fitting and refutation as certificates

Let `𝓛(X)ᵢ = vᵢᵀ X vᵢ`. An ellipsoid fits exactly when some `Λ ⪰ 0` has `𝓛(Λ) = 𝟙`.

- **Fitting** is shown by exhibiting such a `Λ`: the *primal witness*.
- **Refuting** a fit is shown by weak duality: a certificate whose pairing with every feasible `Λ` has
  the wrong sign (`linalg/duality`: `not_hasEllipsoidFit_of_certificate`). This is the *dual witness*.

Both witnesses are built from one nonlinear function of the sample. Let `Π` be the Frobenius
projection onto the span of the matrices `vᵢvᵢᵀ`, and `Π^⊥` the complementary projection. Start from
the affine solution `I − 𝓡` of `𝓛(·) = 𝟙`, where `𝓡` is the correction from the identity. The witness
adds a polynomial of a matrix `W` whose spectrum approaches the semicircle law, followed by an exact
correction (`corrPrimal`, `corrDual`) that restores the linear constraints. Positivity of the primal
witness and of the dual witness then comes down to a spectral floor of the activation on the
spectrum of `W`, and the objective of the dual witness comes down to a scalar calibration. The
model, the witnesses and the duality statements are in `model/` and `linalg/`.

### 2. Activation and the size of the window

The activation is a polynomial `p` of degree at most `D`, nonnegative on the spectrum, with
semicircle Chebyshev coefficient `1` on `U₁`. Put `A = E_sc[p²] − 1`. The two ideal sample sizes are
`d²/[2(1+A)]` (primal) and `A d²/[2(1+A)]` (dual); both sit at distance
`d²(A−1)/[4(1+A)]` from `d²/4`. So the width of the window is governed by the **activation gap**
`A − 1`. The explicit activation of `quantitative/localized_positive` reaches gap `K⁻³` at degree
`12K + 2`.

With `D = 12K + 2` and `δ = K⁻³`, the half-width is a constant multiple of `d²·δ`. The `d^(31/16)`
proof takes `K = ⌈d^(1/45)⌉`, which gives calibrated half-width `O(d^(29/15))`; the gap
`31/16 − 29/15 = 1/240` absorbs its constant, so the theorems state the window with prefactor one.
Integer sample sizes are calibrated in `quantitative/calibration` and
`quantitative/rounding_asymptotics`.

### 3. Truncated witnesses

The matrix `W` is a linear combination of Hermite graph matrices indexed by proper trees (cactus
encodings, `graph/cactus`, `graph/cactus`). The expansion is truncated hereditarily: a tree is dropped
once it first exits a size budget, and the *first-exit cancellation* (`graph/first/exit`) writes the
witness as a retained part plus a residual with small leading variance
(`graph/size_witness`: `primalWitness_split`, `dualWitness_split`). A single cutoff serves both
witnesses (`graph/sharpened_truncation`). Branching-process bounds
(`quantitative/size_recursion`, `quantitative/decorations`) control the total mass of what is omitted.

### 4. The two analytic estimates

Both sides reduce to two estimates, proved for the actual witnesses at the calibrated sample sizes
with probability tending to one:

- **Horizontal estimate.** The collision of the retained expansion with one step of the recurrence
  has operator norm at most `K⁻⁵/2` at every level simultaneously. It is proved by a fourth-moment
  calculation that keeps the Gaussian weights of the actual witness
  (`graph/polynomial/horizontal/`, `window/critical_intermediate_horizontal`).
- **Vertical estimate.** The correction coming from the inverse of the Gram operator `G = 𝓛∘𝓐` (`𝓐`
  the off-diagonal lift) has a deterministic operator radius `o(K⁻³)`. This is the longest part of
  the development: it splits the correction into an initial derivative, a signed collision field, a
  repeated-row response, a Schur-complement diagonal and a mean of a trace-free projected identity,
  and bounds each (`proof/polynomial/vertical/`, and the `window/critical_intermediate_*` modules
  at the `d^(31/16)` schedule).

For the dual side one further input is needed: the projected identity `Π^⊥ I` must have operator norm
`o(δ)`, so that subtracting it does not destroy positivity. The STOC 2027 version of the paper
bounds it by `o(δ)` for its own parameters (Corollary B.4, via the centered lift of Lemma 5.11),
but that argument loses a factor `[Cq(D+1)]^(C(D+1))`. The paper notes this factor is `d^(o(1))`
for its stated parameters; it does not remain small at the degree `D = 12K + 2`,
`K = ⌈d^(1/45)⌉`, used here. The sharp bound `O(d^(−1/2+η))` is proved here instead
([The projected identity](#the-projected-identity)). The
dual objective is then controlled by an exact identity and empirical energies
(`proof/polynomial/dual/objective`).

### 5. Assembly

`window/critical_thirty_one_sixteenths` combines the estimates, at its schedule, into the primal
construction at the lower calibrated sample and the refutation at the upper one
(`criticalWindow_of_fixed_certificates` in `window/critical_window_tasks`). Monotonicity of the
fitting probability in `m` (`model/monotone`) transfers them from the two calibrated integer sample
sizes to every sequence `m(d)`, which is what `challenge.lean` states.

## The 31/16 window

`window/critical_thirty_one_sixteenths.lean` proves the theorems of [`challenge.lean`](challenge.lean). It runs
the construction of [How the proof works](#how-the-proof-works) at internal slack `τ = 13/30`:
`K = ⌈d^(1/45)⌉`, `D = 12K + 2`, `δ = K⁻³`, with the calibrated sample sizes of
[`window/near_optimal_window.lean`](window/near_optimal_window.lean).
`criticalWindow_of_fixed_certificates` turns the primal construction at the lower calibrated sample
and the refutation at the upper one into both limits, and the gap between the window exponent and
`3/2 + τ` absorbs the constant.

**Both fitting-probability limits hold with prefactor one at $d^{31/16}$.**
The same theorem gives the limits for every fixed half-width exponent strictly
greater than $29/15$. [Two-sided theorem](window/critical_thirty_one_sixteenths.lean)

At internal slack $\tau=13/30$, the degree is $K=\lceil d^{1/45}\rceil$.
The calibrated half-width is $O(d^{29/15})$. The difference
$31/16-29/15=1/240$ absorbs its constant and gives prefactor one at the
target exponent. Both horizontal certificates and the three upper-sample
Gram estimates hold at this degree.
[Horizontal estimates](window/critical_intermediate_horizontal.lean) ·
[Upper-sample Gram estimates](window/critical_intermediate_gram.lean)

The centered collision has quadratic-form radius $o(K^{-3})$ on both samples.
Three propagated responses have Frobenius norm $O(d^{-3/40})$. The single-coordinate
image, kernel endpoint and finite defect have operator norm $O(d^{-3/8})$.
The full newest-root response has radius $d^{-3/40}+K^{-4}$, including the
radial term. Replacing the finite derivative with its exact receiver costs
at most $2/d^9$ before trace subtraction.
[Propagated estimates](window/critical_intermediate_propagated.lean) ·
[Single-coordinate estimates](window/critical_intermediate_single_response.lean) ·
[Newest-root bound](window/critical_intermediate_radial_root.lean) ·
[Centered collision](window/critical_intermediate_receiver.lean)

The **full signed creation field** has quadratic-form radius $d^{-3/40}$
with probability tending to one. At the full stem horizon $L$ its operator
fourth moment is $O((L+1)^4 d^{-7/22})$. The worst contribution comes from
deficit two. Its four copies use at most thirty pinned row and column
incidences, so the coefficient sum costs at most fifteen powers of the
source volume $N\le d^{1/22}$. Summing over the actual activation
coefficients costs a constant because their nonlinear absolute mass is at
most four. These estimates include every retained tree and every arity.
[Pinned counts](window/critical_intermediate_pinned_inventory.lean) ·
[Fourth-moment estimate and operator bound](window/critical_intermediate_creation.lean)

Restoring the deleted column gives a uniform $O(d^{-5/72})$ bound on the
actual centered trial pin. After projection, the true inverse diagonal has
quadratic-form radius $O(d^{-67/1000})$. The full projected creation has
radius $O(d^{-3/40})$. Both beat the $d^{-1/15}$ budget.
[Full-column pin](window/critical_intermediate_direct_pin.lean) ·
[Inverse diagonal](window/critical_intermediate_inverse_diagonal.lean) ·
[Projected creation](window/critical_intermediate_projected_creation.lean)

The remaining derivative reduces to two boundary roots. For their positive
stems, split the horizontal words at total cost $d^{1/40}$. Above this
cutoff, exponential tilting gives arbitrarily large inverse powers in the
fourth trace. Below it, the mixed fourth moment is $O(d^{-21/44})$. Keeping
both active columns in the off-diagonal mask leaves four powers of the
cutoff in the mean square. Thus each positive stem has mean square
$O(d^{4/40-21/88})=O(d^{-61/440})$. A union bound over logarithmically
many lengths gives simultaneous radius $d^{-3/44}$. Since $3/44>1/15$,
the logarithmic Jacobi inverse preserves the required strict saving.
[Cost split](window/critical_intermediate_absolute_cost_tail.lean) ·
[Mask estimate](window/critical_intermediate_masked_wrap.lean) ·
[Positive stems](window/critical_intermediate_positive_stems.lean) ·
[Jacobi transfer](window/critical_intermediate_leading_receiver.lean)

### The projected identity

The dual certificate subtracts `Π^⊥I`, so its operator norm must be `o(δ)`. The proof uses the
sharp rate:

**Theorem.** For every fixed `η > 0`, `‖Π^⊥I‖_op = O(d^(−1/2+η))` with probability tending
to one on every admissible sample schedule.
[Moment theorem](window/angular.lean) · [Projection theorem](window/angular_projection_gap.lean)

The proof writes `Π^⊥I = (I − Z)/(1 + uᵀT⁻¹u/d)` by an exact rank-one identity, where `T` is the Gram
matrix of the trace-free sample features, `uᵢ = ‖vᵢ‖²` and `Z` the trace-free lift of `T⁻¹u`; the
Wishart event bounds the inverse denominator by `4096/d`, and at depth `⌈1280 log d⌉` replacing the
inverse by its MP polynomial costs at most `64/d²` [Rank-one identity](window/finite_forcing_energy.lean).
The clipped centered path `X` then satisfies `E tr(X^{2p}) ≤ d (d^(1/2+ξ))^{2p}` for every fixed `p`
and `ξ > 0`. This comes from Lagrange extrapolation of the inverse at finitely many positive ridge
shifts (error `O_n(λ^n)` after `n` shifts on the spectral gate) and dimension-uniform trace moments
of each shifted ridge residual: for `Z_λ = λ√d Ŷ_λ`, `E tr(Z_λ^{2p}) ≤ C_p d` uniformly for `m ≤ d²` and
`0 < λ ≤ 1`, by Efron–Stein applied to `Z^p`, where deleting one row costs `O_p(d^(−2))` times one plus
the preceding even moment. Choosing the moment order after the desired tail exponent gives any fixed
inverse-polynomial failure rate. [Extrapolation](window/ridge.lean) · [Identity and diagonal moments](window/critical_fresh_diagonal.lean)

## Relation to the paper

This section says how each statement of the sources enters the Lean proof and where it is located.

### Conventions

Paths are relative to the repository root. `linalg/duality:not_hasEllipsoidFit_of_certificate`
means the declaration `not_hasEllipsoidFit_of_certificate` in `linalg/duality.lean`. The module prefix
names a file, not an extra Lean namespace. All declarations live in `EllipsoidFitting.*`
namespaces except the `MvPolynomial` lemmas of `random_matrix/poly_null.lean` (`measure_pi_zeroSet_eq_zero`,
`measurableSet_zeroSet` and a private helper). In a list, a name without a prefix
is in the most recently named module.

**Status key**
- **PROVED**: proved with clean axioms.
- **NOT FORMALIZED**: not part of this repository.

### 1. Deterministic results of the paper used by the proof

| Paper result | Lean declaration(s) | Status | Note / deviation |
|---|---|---|---|
| Monotonicity in `m` (never stated in the paper) | `model/monotone:HasEllipsoidFit.comp`, `gaussianSample_map_comp_injective`, `measurePreserving_comp_castLE`, `fitProb_antitone`; `model/monotone:tendsto_one_of_antitone_single` | PROVED | Transfers the statement from `sampleMinus`/ to every admissible `m`. Indispensable on the dual side, since `M` is singular for `m > d(d+1)/2`. |
| `M` invertible w.h.p. (Lemma 2.18, Corollary 4.15) | `random_matrix/hermite_contractions:gaussianSample_gram_singular`, `tendsto_gaussianSample_gram_singular_of_le`; `random_matrix/poly_null:MvPolynomial.measure_pi_zeroSet_eq_zero` | PROVED (almost surely, for `m ≤ d(d+1)/2`) | Replaces the Woodbury/spectral-radius route. The dimension-counting remark of Section 1 (no fit beyond `d(d+1)/2`) is not needed and is not in the current tree. |
| Propositions 3.1 and 3.2 (dual SDP, weak duality) | `linalg/duality:not_hasEllipsoidFit_of_certificate`, `not_hasEllipsoidFit_of_dual` | PROVED (soundness direction) | Generalized to any `X₀` with `𝓛X₀ = 𝟙`. The completeness / strong-duality characterization is NOT FORMALIZED; the paper never uses it. |
| Definition 3.3 and Proposition 3.4 | `linalg/duality:sixTerm`, `frobInner_projS_one_calR`; `linalg/psd:frobInner_projS_one_one` | PROVED (non-asymptotic) | The `o(d)` hypotheses become one explicit inequality. The `−‖Π^⊥I‖²` term is dropped. |
| SDP operators; `Π` projection facts; `𝓛(I − 𝓡) = 𝟙` | `linalg/operators:constraintMap_liftMap`, `frobInner_liftMap_left`, `range_liftMap`, `gramMatrix_isSymm`; `linalg/psd:projS_projS`, `projS_mem`, `projS_of_mem`, `frobInner_projS_comm`, `frobInner_pythagoras`, `constraintMap_projS`, `constraintMap_projPerp`, `constraintMap_one_sub_calR` | PROVED (assuming `M` invertible) | `linalg/operators:calR` follows Section 1, Notation (Section 2.1 writes `𝓛 M⁻¹ η`, where `𝓛` should be `𝓛*`). When `M` is singular, `M⁻¹ = 0` and `Π`, `𝓡` take junk values. |
| Correction primitive corr / corr_dual (Sections 2.1, 3.2; eq. (11)) | `linalg/operators:corrPrimal`, `corrDual`; `linalg/psd:corrPrimal_add_self`, `corrDual_add_self`, `corrDual_eq_neg_dualRatio_smul_corrPrimal` | PROVED | Signs follow Section 2.1. |
| Propositions 2.3 and 3.5 (primal and dual invariants), at height zero | `linalg/duality:primalWitness_eq`, `constraintMap_primalWitness`, `dualWitness_eq_dualZ`, `dualZ_mem`; `linalg/operators:primalWitness`, `dualWitness` | PROVED (height-zero form) | The witnesses take a single matrix `Q` (resp. `W`) and `A` instead of an iteration sequence: the hereditary construction replaces the iteration by one proper step and one first-exit residual. The `Init = Q + C𝓡` (resp. `W − Cc𝓡`) term is the paper's `InitErr` (Appendices A.1, A.2), where `Q` (resp. `W`) is the single matrix the polynomial is applied to (the retained expansion). The general-height iteration identities are not in the current tree. |
| "Weyl step": `p(Q) ⪰ κ I` from a spectral bound on `Q` and a floor of `p` | `linalg/psd:loewnerLB_aeval`, `LoewnerLB.sub_QFBound`, `spectrum_subset_Icc_of_QFBound`, `posSemidef_iff_real` | PROVED | Used in `graph/size_witness:primalWitness_fits` and `dualWitness_posSemidef`. |
| `c_R` computation; Claim 3.6 (`c_R > ρ`) | `quantitative/scalars:cR`, `cR_sq_sub_sq`, `dualRatio_lt_one_iff`; `quantitative/rounding_asymptotics:cR_relative_margin`, `cR_le_two` | PROVED | Stated for a general coefficient mass `A`, i.e. for any activation. For the calibrated `m₊` the margin is explicit: `ρ (1 + ε/400) ≤ c_R`. |
| Definition 2.1; semicircle moments | `random_matrix/trace_method:semicircleDensity`, `outerF`, `chebCoeff`, `integral_chebyshevU_mul_chebyshevU`, `integral_outerF`, `chebCoeff_outerF_zero`, `integral_outerF_sq` | PROVED | `C_F = 8/(3π)`, `E[F²] = 2`, orthonormality of `U_j(x/2)`. `F = 2x₊` is only the comparison target; the witnesses use `positiveLocalizedActivation` (§2). |
| Lemma 2.21 / Theorem 5.21 (algebraic core) | `quantitative/variance_chebyshev:three_term_propagation`, `varianceChebyshev` | Core PROVED | |
| Claim B.10 | `random_matrix/trace_method:pow_lt_trace_of_not_QFBound` | PROVED (symmetric case) | Only symmetric `Y` (the only case used). |

### 2. Components of the construction beyond the paper

These parts of the construction are not in the paper. They are all proved.

| Component | Lean declaration(s) / modules | Status / scope |
|---|---|---|
| Activation gap identity | `quantitative/activation:activation_gap_identity` | PROVED for continuous activations with normalized linear coefficient, using actual semicircle integrals and the explicit leakage term `activationLeakage`. |
| Chebyshev coefficients of `F` and branching contraction | `quantitative/activation:chebCoeff_outerF_even`; `quantitative/contraction:reluBranchingMean_le` | PROVED: the exact even coefficients `(−1)^k · 8 / (π (2k+1)(2k+5))` and the strict weighted contraction `β ≤ 8/π² < 1`. The asymptotically sharp tail constant is not asserted; only the strict contraction is used. |
| Explicit positive activation | `quantitative/localized_activation:localizedKernel`, `localizedActivation`, `localizedActivation_natDegree_le`, `localizedActivation_chebCoeff_one`, `localizedSlope_nonneg`, `localizedSlope_le_two`, `localizedActivation_squaredError_le`, `localizedActivation_leakage_le`, `localizedActivation_gap_le`; `quantitative/localized_positive:localizedFloor`, `positiveLocalizedActivation`, `positiveLocalizedActivation_natDegree_le`, `positiveLocalizedActivation_floor`, `positiveLocalizedActivation_derivative_bound`, `positiveLocalizedActivation_gap_le`; `quantitative/activation:activationMass_add_const` | PROVED. The activation is the normalized double primitive of a sixth power of a centered Dirichlet kernel. It has degree at most `12K+2`, linear coefficient exactly one, slope in `[0, 2]` on `[−2, 2]`, and squared error and leakage `O((2K+1)⁻³)`. Adding the constant `(2K+1)⁻³` keeps the inverse-cube gap and gives a strict positive floor on `[−2, ∞)`. |
| Scalar branching, size tail, decorations | `quantitative/size_recursion:OffspringLaw`, `totalProgenyPolynomial`, `barrier_of_moments`, `decoratedProgeny_tail_of_moments`; `quantitative/decorations:geometricCost`, `geometricDecorated_polynomial_tail`, `eventually_geometricDecorated_linear_cutoff`; `quantitative/size_recursion:retainedSize_mass_defect`; `quantitative/contraction:quadraticCoefficientBound_of_tendsto`; `quantitative/derivative_mass:quadraticCoefficientBound_of_derivative_bound`; `quantitative/localized_positive:positiveLocalizedOffspringCoefficients_quadratic_bound`; `quantitative/calibration:dualOffspringLaw`, `dualOffspringCoefficients_mass`, `dualOffspringLaw_mean_le`, `dualOffspringLaw_secondMoment_le` | PROVED. The generating-function barrier is derived from a strict mean bound and a second-moment bound, not assumed. The decorated tail, with geometric MP path weights, is uniform in depth and in the path cap. The offspring laws of the positive activation are uniformly subcritical with second moment at most `32`. Their quadratic coefficient bound comes from the derivative bound `\|p'\| ≤ 2`, a substitute for the exact Dirichlet identity. The dual laws (positive arities scaled by `ρ`, constant adjusted by `c_R`, squared mass exactly `ρ`) inherit both bounds. One linear cutoff `⌈CK⌉` makes the retained-mass loss at most `3K^{−M}` and every omitted tail at most `K^{−M}`, for all laws with these moments. |
| Common truncation certificate | `graph/sharpened_truncation:SharpenedTruncation`; `residual_leadingVariance_le_omitted`, `residual_squared_mass_le_omitted` | PROVED, with one cutoff constant `C` for primal and dual (the setup uses `M = 16`). `SharpenedTruncation` records only what the construction consumes. (a) The leading variance of the first-exit residual is at most `K^{−M}` (`residual_leadingVariance_le_omitted`), for every path cap and every admissible aspect ratio. It follows from the universal omitted squared mass. (b) The retained leading variance lies in `[1 − 3K^{−M}, 1]` on the dual side, and in `[1 − 3K^{−M} − ⌈CK⌉·2(1+A)/d², 1]` at the integer-calibrated primal sample size. Heredity, first-exit cancellation, size bounds and coefficient budgets are proved lemmas used directly (rows below), not part of the certificate. No Gaussian-variance bound is formalized. Operator-norm transfer goes through the original moment estimate. |
| Graph grammar of the actual construction | `graph/cactus:BipartiteShape`, `matrix`, `Iso.matrix_eq`, `matrix_isPolyFn`; `graph/cactus:encode`, `Proper`, `encode_squares`, `encode_circles`, `encode_matrix_isSymm`; `graph/routes:encode_indexTwoCount`; `graph/separation:ExteriorVertex`, `encode_rootedBoundary`; `graph/parent_pairs:encode_parentPairs`; `graph/square/tree:expand_compress`, `compress_expand`, `encode_compress` | PROVED. Graph matrices sum edge products over vertex-injective labelings (paper Defs. 2.4–2.6) and are actual polynomial functions of the sample. An encoded derivation has exactly `cost` squares and `2·cost+1` circles, one Hermite-two edge per terminal leaf, and intrinsic parent pairs. Proper derivations correspond to ordinary square trees by MP-path compression. |
| Automorphisms and derivation fibers | `graph/orbit_count:Realization.firstPorts_injective`; `graph/outgoing:outgoingAssignment`; `graph/outgoing:card_outgoingProfile_mul_leaf_factor`; `graph/orbit_count:proper_finset_iso_row_bound`; `graph/orbit_equality:exists_singleFlip`, `Realization.profile_surjective_reoriented`, `Realization.reoriented_of_same_graph`, `proper_finset_iso_row_eq`, `retainedCoefficient_eq_of_iso`; `graph/orbit_equality:Reoriented.compress_cost_eq`, `Reoriented.retainedCoefficient_eq`; supporting modules `graph/routes`, `graph/embedded_chain`, `graph/iso_gluing`, `graph/orbit_equality`, `graph/chain_reversal` | PROVED. A rooted graph and one outgoing port per square determine the ordered tree. The number of orientation profiles times `2^leafCount` is `2^cost`. Every isomorphism fiber is exactly one local-reorientation class, so the orbit bound is an equality on complete proper fibers, including the Hermite-two leaf factor. Cost and retained coefficients are constant on fibers. No injectivity assumption on ordered derivations is used. |
| Branching mass | `graph/tree/completeness:BoundedTree`, `retained_sum_weight`, `omitted_sum_weight`, `weight_eq_squared_amplitude`; `graph/tree/completeness:retained_squared_mass_eq`, `residual_apply_of_firstExit`; `graph/universal/mass:omitted_full_squared_mass_le`, `finite_full_squared_mass_le_one`, `retained_squared_mass_le_one` | PROVED. The retained ordered squared mass equals the scalar retained-size mass, which is at most one below criticality. The full omitted squared mass (every derivation above the cutoff, not only the first-exit boundary) is bounded by the scalar tail. First-exit residual coefficients are the original signed coefficients. |
| Leading variance and normalization | `graph/truncation_variance:leadingCovariance`, `leadingVariance`, `leadingVariance_le`, `retained_support_proper`, `residual_support_proper`; `graph/sharpened_truncation:leadingVariance_eq_of_iso_invariant`, `retained_leadingVariance_eq`, `retained_leadingVariance_eq_pgf`, `joint_retained_leadingVariance_of_uniform`; `graph/truncation_variance:primal_retained_mass_rounding_defect` | PROVED for the leading (paired-label) variance. It is at most the ordered squared mass for any proper vector and equal to it for isomorphism-invariant vectors, hence equal to the scalar generating function at criticality. One cutoff serves the primal law and every dual rescaling. Normalizing a retained expansion of variance `σ` near one costs `e⁶ · B · \|1 − σ\| · (D+1)⁴`. The exact finite-dimensional Gaussian covariance and second-moment comparison, including labeling corrections, are PROVED in `graph/size_witness.lean` (`evaluate_second_moment_eq_sum_class_squares`, `evaluate_second_moment_le_leadingVariance`). |
| First-exit cancellation and witness split | `graph/first/exit:retained`, `step`, `residual`, `step_eq_full_of_children`, `residual_support_firstExit`, `evaluate_residual`; `graph/size_witness:primalWitness_split`, `dualWitness_split`, `primalWitness_fits`, `dualWitness_posSemidef`; `graph/proper/correction:evaluate_step_eq_lifted_polynomial`, `primalStepError_eq_seed_vertical`, `dualStepError_eq_seed_vertical` | PROVED. One proper recursion step agrees with the full expansion on every retained derivation, and the residual is supported on first exits. The witnesses are `primalWitness` / `dualWitness` applied to the evaluated retained expansion. Their error is the horizon error, plus the proper-step error, plus one first-exit residual, with no iteration-height factor. The step errors are exact combinations of the proper-cap seed and vertical errors (`seedError`, `verticalError`). These equal the raw seed and vertical records minus two path tails (vertical records row). |
| Vertical records | `graph/horizontal/scaling:properHorizontalChain`, `properHorizontalPolynomial`, `properVerticalLift`, `verticalSeed`; `graph/vertical/raw_evaluation:sum_multiplier`, `rawPathCut_sum`, `rawVerticalLeading`, `rawSeedLeading`; `graph/vertical/tail_variance:sum_pathLevel_apply` | PROVED: the four matching-record multipliers sum to one, and a raw path cap `L+2` recovers the proper cap `L` exactly, up to two explicit tails. The tails have geometric leading variance `≤ 1024 B γ^L`. The leaf and one-wrap Hermite identities, with explicit collision complements, are PROVED in `graph/seed/leaf_bridge.lean` and `graph/wrap.lean`. The global collision, diagonal and MP control of the raw records is proved in `proof/` and `window/`. |
| Uniform MP inverse tails | `graph/mp/inverse:mpInversePolynomial_uniform_eval_error`, `graph/mp/inverse:mpInversePolynomial_matrix_error`, `graph/mp/inverse:eventually_mp_inverse_tail_le_dimension_tenth` | PROVED deterministic scalar and matrix inverse approximation on the specified MP window for `1/4 ≤ γ ≤ 3/4`, with error `200 (L+2) (15/16)^L`, and an eventual `d^(-10)` bound above a logarithmic cutoff. |
| Positivity beyond the semicircle support | `random_matrix/poly_null:chebRatio`, `abs_chebyshevU_eval_le_chebRatio` | PROVED. A polynomial-loss substitute for the Bernstein–Walsh estimate gives the floor `c·ε` on `[−(2+τ), 2+τ]`, where `τ = degreeAdjustedMargin`. No approximation or outer-floor hypothesis is made. |
| Trace order and norm transfer | `quantitative/decorations:momentMargin`, `degreeAdjustedMargin`, `degreeAdjustedOrder`, `graph/construction_parameters:sharpenedTraceOrder`, `graph/unrestricted_wick_pairing_count:sharpenedTraceOrder_isLittleO_log_cube`, `random_matrix/gaussian:IsPolyFn.integrable` | The conversion is PROVED: trace order `q = 4⌈2 log d / τ⌉ = o(log³ d)`, with integrability proved rather than assumed. W.h.p. the retained matrix has norm at most `2 + τ` and the first-exit residual has negligible norm, given the graph-matrix moment inequality, which is proved in `graph/`. |
| Auxiliary parameters | `quantitative/scalars:sharpenedSlack`, `tendsto_sharpenedSlack`, `degreeScale`, `activationDegree` | PROVED. Auxiliary parameter lemmas: a slack `sharpenedSlack`, the degree scale `degreeScale` and its rounding `activationDegree`, and the nonideal envelope. In this repository they supply margins inside the trace-moment and envelope estimates; the window of the main theorems is fixed separately in `window/critical_thirty_one_sixteenths.lean`. |
| Calibration and rounding | `quantitative/calibration:calibratedSampleSize`, `calibratedSampleSize_subcritical`, `quantitative/rounding_asymptotics:dualCalibratedSampleSize`, `dualCalibratedSampleSize_gap`, `graph/truncation_variance:primal_retained_mass_rounding_defect` | PROVED. Integer sample sizes, exactly subcritical on the fitting side and with an explicit dual margin `c_R ≥ ρ(1 + ε/400)` on the refutation side, collected in the predicate . The rounding loss stays negligible after the `(D+1)⁴` normalization loss. No intermediate-value calibration is used. |

## The tighter window

[`tighter/main.lean`](tighter/main.lean) proves, with no hypotheses,

```lean
theorem EllipsoidFitting.TighterWindow.relativeWindow_one_eighth :
    ∃ K' > 0, RelativeWindow fun d => K' * (d : ℝ) ^ (-(1 / 8 : ℝ))
```

`RelativeWindow` is about the same `fitProb` as the main theorems
([`tighter/window_predicate.lean`](tighter/window_predicate.lean),
[`tighter/rounding.lean`](tighter/rounding.lean)):

```lean
def center (d : ℕ) : ℝ := d * (d + 1) / 4
def CenteredWindow (c f : ℕ → ℝ) : Prop :=
  ∀ m : ℕ → ℕ,
    ((∀ᶠ d in atTop, (m d : ℝ) ≤ (1 - f d) * c d) → Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1)) ∧
    ((∀ᶠ d in atTop, (1 + f d) * c d ≤ (m d : ℝ)) → Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0))
def RelativeWindow (f : ℕ → ℝ) : Prop := CenteredWindow center f
```

The center `d(d+1)/4` differs from `d²/4` by `d/4`, which is negligible against this
window. The window is narrower than the main theorems' `d^(29/15+ε)`, but its constant is
existential, and only the two limits are formalized, not the rates.

### How the proof works

The proof follows F. Koehler and Y. Sohn, *Universality and sharp thresholds for ellipsoid
fitting*, [arXiv:2608.27372](https://arxiv.org/abs/2608.27372). The fitting problem is relaxed to a
regularized least-squares value over trace-`d` matrices, with a ridge `β` and a log-barrier of weight
`γ`, and the rank-one features `(g gᵀ − I)/√d` are compared with Gaussian features by Lindeberg
replacement, one row at a time.

- **Gaussian side.** Above the threshold the Gaussian value has a gap `f²/98`, by Gordon's escape
  through a mesh for the PSD cone. Below it there is a Gaussian fit with spectrum in `[f/49, 1225/f]`,
  by Gordon's min-max theorem and convex separation. Gordon's comparison, Stein's identity,
  Kahane's smooth comparison and Lipschitz Gaussian concentration are proved from scratch
  (`gordon_*.lean`, `gaussian_concentration*.lean`, `gaussian_*.lean`).
- **Comparison.** Koehler–Sohn's Theorem 2.9: the mean of the comparison is bounded row by row
  through the leave-one-out minimizer (their Propositions 2.6, 2.14 and 2.16;
  `ks_prop_2_14*.lean`, `ks_prop_2_16*.lean`, `ks_mean_*.lean`, `ks_row_input_*.lean`), the variance by
  Efron–Stein (`efron_stein.lean`, `comparison_variance.lean`), and the ridge is removed with a
  small-ball estimate (`small_ball*.lean`).
- **Exactification.** On the fitting side an approximate fit is made exact. This uses Koehler–Sohn's
  Propositions 3.1, 3.3 and 3.4 (`exact_*.lean`). Proposition 3.1 rests on the restricted-isometry
  estimate of Adamczak, Litvak, Pajor and Tomczak-Jaegermann,
  [arXiv:0904.4723](https://arxiv.org/abs/0904.4723), Theorem 5.1, proved in `alptj_*.lean`.
- **Parameters.** The leave-one-out scale has second moment `O(1 + (βd)⁻²)` instead of Koehler–Sohn's ridge bound,
  which allows `β = d^(−1/4)` (`stretch_*.lean`).

Where the proof departs from the sources:

- Koehler–Sohn's estimate (44) is used with the column bound `C²·d·log² d`. The form `C²·d·log d` fails
  with high probability.
- Proposition 3.1 is derived from Theorem 5.1 of Adamczak et al., with a centering hypothesis on the
  rows, rather than from their Theorem 3.3, whose statement does not hold at every rate. The proof
  of Theorem 5.1 uses different absolute constants and applies their one-sided net lemmas to
  sign-closed nets.
- Koehler–Sohn's Lemma 3.10 (a covering of the nuclear-norm ball) is proved by iterated dual Sudakov
  instead of Urysohn's inequality, and their anticoncentration step (Proposition 2.4) by a direct
  Gaussian small-ball bound.

The blueprint's [chapter on the tighter window](https://sofia.lc/blog/ellipsoid_blueprint/) gives the
main steps with their dependencies, computed from the Lean proof terms.

### Building and checking

```bash
lake build TighterWindow                         # all of tighter/; or lake build tighter.main
lake env lean scripts/check_axioms_tighter.lean  # axiom audit
```

`scripts/check_axioms_tighter.lean` fails unless the theorem and every project declaration it
imports use only `propext`, `Classical.choice` and `Quot.sound`. `TighterWindow` is not a
default target, so `lake build` alone does not build it, and it is not part of the `lake comparator`
pair. Unlike the main library, it builds with linter warnings (unused variables and simp arguments,
deprecations).

`tighter/` also contains intermediate versions that the final theorems do not use. Some of their
hypotheses turned out to be false: `ALPTJ33` (Theorem 3.3 of Adamczak et al. at every rate), and
`KS44Good`, `KS44Hyp` and `KS44Uniform` (estimate (44) with the column bound `C²·d·log d`). The
theorems that assume them remain valid implications but cannot be applied.
[`round_parallel_lean/`](round_parallel_lean) holds the prose proofs, the ledgers of the individual
proof components, and the independent audits made while the proof was written.

## Repository layout and building

| Path | Contents |
|---|---|
| `challenge.lean` | the main theorems, stated with `sorry` on top of `model/basic.lean`, which imports only Mathlib |
| `solution.lean` | their proof; with `challenge.lean` and `comparator.json` a `lake comparator` pair |
| `model/` | the model (`model/basic.lean`: fit predicate, Gaussian model) and basic facts about it: measurability, monotonicity in `m`, scaling |
| `linalg/` | the SDP operators and witnesses, projections, weak duality, refutation objective |
| `random_matrix/` | polynomial statistics of the sample, the trace method, the semicircle law, null sets, dimension counting |
| `quantitative/` | the activation and its Chebyshev geometry, branching and truncation, rates, integer calibration |
| `graph/` | Hermite graph matrices and their combinatorics, truncated witnesses, moment bounds for the actual construction; the construction's parameters (trace order, horizontal inputs, raw vertex budget) are in `graph/construction_parameters.lean` |
| `proof/` | horizontal and vertical estimates for the actual witnesses |
| `window/` | the estimates and assembly at half-width `d^(31/16)` ([The 31/16 window](#the-3116-window)) |
| `tighter/` | the tighter window, a separate Lake library `TighterWindow` ([The tighter window](#the-tighter-window)) |
| `round_parallel_lean/` | prose proofs, component ledgers and audits for `tighter/` |
| `scripts/` | build, axiom audit, Lake setup-file pruner |
| `blueprint/` | the [blueprint](https://sofia.lc/blog/ellipsoid_blueprint/): LaTeX source in `blueprint/src/`, built site in `blueprint/web/`. Rebuild with `blueprint/build.sh` (after `lake build` and `lake build TighterWindow`), which also links each declaration to its source on GitHub |

`graph/` and `proof/` are organized by topic directories (`graph/offdiag/` off-diagonal Gram and
Schur estimates, `graph/vertical/` vertical-correction walks, `graph/polynomial/` horizontal and
vertical words, `proof/polynomial/vertical/` the vertical comparison, and so on). A module's path is its
name: `graph/offdiag/gram/x.lean` is `graph.offdiag.gram.x`. Files hold one topic each, typically
200–800 lines; a file that collects several closely related parts says so in its module docstring
and puts each part in its own `section` under a `## part` heading.

A helper lemma is stated once and imported where it is needed, rather than re-proved in each file
that uses it. Where two parts of the argument need the same fact for different objects, it is
proved once in general form and instantiated, e.g. `graph/finite/mp/logarithmic_ratio:finite_mp_window_implies`
for both finite Marchenko–Pastur windows, and `proof/vertical/long_double_source_transport:contactBranch_moment_le`
for the single- and double-hit coefficient tensors.

The insertion and selection machinery shared by the one- and two-walk sources is also stated once:

- `graph/wick/glue`: gluing two Wick pairings along a slot equivalence (`Wick.Pairing.glue`) and its
  inverse (`Wick.Pairing.unglue`), the setoid generated by a pairing's mates (`MateSetoid`), and the
  transport of such setoids along charts;
- `graph/wick/fresh_class`: an insertion that adds fresh rows or circles extends the generated
  relation by labeled fresh classes (`FreshClass.IsLabeled`), with the quotient and fiber
  equivalences; a collapse onto old elements gives `FreshClass.collapseEquiv`;
- `graph/multi/walk/selected/general`: selecting any set of walks of a multi-walk source
  (`MultiWalkSource.Selection`), of which the one- and two-walk charts are instances;
- `graph/offdiag/gram/numeric/step_kind`: a clean or dirty strip step as one interface
  (`GramNumericStepKind`), from which the numeric primitive, its at-label form, the dynamic strip
  step and their metadata, source-count and weight laws are built once; `gramCleanStepKind` and
  `gramDirtyStepKind` are the instances.

Some parallel structures (square and circle vertices, the actual clean and dirty readers, the open and
two-walk insertion layouts) still carry parallel proofs: what remains in them is layout geometry
that a common abstraction would not shorten.

The main Lake library is `EllipsoidFitting`, with roots `challenge` and `solution`. Every module of
it is in the import closure of `solution`: it contains only what the proof of the main theorems
uses. Two further libraries are not default targets: `TighterWindow` (`tighter/`, the tighter
window) and `GraphMatrices` (`refactor/graph_matrices/`).

### Requirements

* [elan](https://github.com/leanprover/elan). `lean-toolchain` pins `leanprover/lean4:v4.36.0`,
  which elan installs on first use. Mathlib is pinned in `lake-manifest.json` (tag `v4.36.0`).
* About 16 GB of free disk for a full build: about 7.3 GB for Mathlib and the other dependencies,
  1.3 GB of project build output, and up to 7.5 GB of Lake setup files (about 9 GB in total with the
  setup-file pruner below). About 3 GB of RAM per concurrent `lean` process.

### Build

One command does everything below (cache, build with the pruner running, audit, comparator):

```bash
python3 scripts/build.py            # --threads N, --skip-cache, --no-prune, --check-only, --no-comparator
```

The individual steps:

```bash
lake exe cache get                       # Mathlib's prebuilt oleans (about 7 GB)
LEAN_NUM_THREADS=<threads> lake build    # about one thread per 3 GB of RAM
lake env lean scripts/check_axioms.lean
lake comparator                          # needs bubblewrap; see below
```

A cold build of the roughly 1,080 project modules takes under half an hour with 24 threads and
the Mathlib cache; on a laptop with 16 GB of RAM expect a few hours.
Incremental builds only rebuild the modules downstream of an edit.

The build is warning-free except for `declaration uses 'sorry'` on the two statements of
`challenge.lean`, which are stated without proof by design. The project's files do not use Lean's
module system (`module` headers), while Mathlib does; `allowNonModules = true` in `lakefile.toml`
tells Lake this is intended, which silences the advisory it would otherwise print for every Mathlib
import.

### Disk usage: Lake setup files

Before compiling a module, Lake 5.0 writes `.lake/build/ir/<module>.setup.json` (5–7 MB) and
never deletes it. A full build therefore leaves about 7 GB of setup files next to about 1.3 GB of
real build output. If the disk cannot hold that, run the pruner in a second terminal for the
whole build; it deletes each setup file once its module's `.trace` exists:

```bash
python3 scripts/prune_lake_setup_json.py --watch 60
```

Do not run two `lake build` processes in the same checkout, and do not delete `.lake/build`
while a build or a `lake env lean` check runs.

### What the checks guarantee

* `scripts/check_axioms.lean` imports `solution` and fails unless the two main theorems and every
  project declaration depend only on `propext`, `Classical.choice` and `Quot.sound`. This rules out
  `sorry` and `native_decide` everywhere in the project.
* `lake comparator` (configuration in `comparator.json`) checks that `solution.lean` proves exactly
  the two theorems of `challenge.lean`, about the model of `model/basic.lean`, with no axiom
  beyond `propext`, `Quot.sound` and `Classical.choice`, and replays the exported proof through
  Lean's kernel. It runs the export in a [bubblewrap](https://github.com/containers/bubblewrap)
  sandbox, so `bwrap` must be installed and unprivileged user namespaces enabled. The export
  covers all of Mathlib and the project; if `/tmp` is small, point `TMPDIR` at a larger disk.

`scripts/build.py` runs both after the build (`--no-comparator` skips the second). The tighter window
has its own audit, `scripts/check_axioms_tighter.lean` ([Building and checking](#building-and-checking)).

### Module names

Module names follow file paths (`graph/foo.lean` is `graph.foo`); Lake globs
the directories listed in `lakefile.toml`, so a new file is part of the build automatically.

### Checking one file

`python3 scripts/check_file.py graph/foo/bar.lean` compiles a single file with the options from
`lakefile.toml` against the already built imports and prints only its errors (`--warnings` for the rest).
It does not rebuild dependents.

## License

Apache License 2.0; see [`license`](license).
