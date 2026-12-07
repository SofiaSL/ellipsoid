# Graph matrices: a unified definition and library

This note proposes a single definition of graph matrices for this repository and the library
that should be built around it. It records why the current definitions are slightly off, what the
replacement looks like, which identities are exact, what the library cannot simplify, and a
migration plan. Nothing here is implemented yet.

## 1. The current state

The development uses graph matrices in three parallel worlds. Each has its own shape type, its own
overlap pattern, its own bijection between labelings and patterns, and its own dimension deficit.

| World | Shape | Overlap pattern | Deficit | Files |
|---|---|---|---|---|
| Horizontal trace | `BipartiteShape` (`graph/cactus.lean`) | `TraceOverlapPattern` (`graph/trace/overlap.lean`) | `dimensionDeficit` (`graph/dimension_deficit.lean`) | 89 use the pattern, 174 the shape |
| Rooted vertical | `FramedShape` (`graph/cactus.lean`) | `InitialRootedWick.Pattern` (`graph/vertical/initial/rooted/weight_bound.lean`) | `dimensionDeficit` (same file) | 57 |
| Gram (`m × m`) | none; built from trace factors | `GramWickPattern` (`graph/offdiag/gram/wick/label_count.lean`) | `gramDimensionDeficit` (same file) | 177 |

The three deficits are the same quantity, the power of `d` lost against the leading term when
`m ≍ d²`, written as three formulas with different constants:

- horizontal: `2·Σcost − (2·#square classes + #circle classes) + 1`;
- rooted: `1 + 2·Σ(squares+1) − 2·#square classes − #circle classes`;
- Gram: `2k + 2 − (2·#sample classes + #coordinate classes)`.

### What is slightly off

1. **Only coordinate vertices can be boundaries.** `BipartiteShape` has `left right : Fin circles`,
   so every graph matrix is `d × d`. The `m × m` matrices of the proof do not fit: the Gram matrix
   `M` with entries `⟨vᵢ,vⱼ⟩²` (`gramMatrix`, `linalg/operators.lean`) and the off-diagonal Gram
   matrix (`offdiagGram`, `graph/compressed/mp_inverse_identity.lean`). The entire Gram world was
   therefore built separately. It is also the source of two names for one quotient,
   `gramCoordinateSetoid W.val` and `(gramMinimalPattern W).coordinate`, which is why many proofs
   need `change` or `erw`.
2. **`FramedShape` is untyped.** It stores `edge : ℕ → ℕ → ℕ`, padded by a `value` function, with
   the boundaries fixed at circles `0` and `1`. Gluing (`wrap`, `stem`) is done by index arithmetic
   such as `c - 2` and `s - 1` instead of by disjoint unions.
3. **Pattern constraints are written by hand.** Each pattern type states its own constraints:
   `square_injective`, `circle_injective`, `source_square_injective`, `source_circle_injective`,
   `outer_distinct`, `trace_boundary`, `coordinate_distinct`. All are instances of one rule:
   labelings are injective within each copy, and the cyclic trace glues each copy's right boundary
   to the next copy's left boundary. Because the constraints are hand-written, the bijection
   "labelings ≃ Σ pattern, injective class labels" is proved again for each type
   (`traceClassLabelingEquiv` in `graph/trace/overlap.lean`, `classLabelingEquiv` in
   `graph/vertical/initial/rooted/trace_count.lean`).
4. **Gaussian moments are computed at two levels.** Shapes carry Hermite edges, but the Gram world
   pairs raw degree-one slots (`GramWickSlot`). The bridge between the two already exists:
   `gaussianIntegral_hermiteProduct` and `hermite_product_wick_expansion_fintype` in
   `random_matrix/hermite_wick.lean` state
   `E ∏ᵢ h_{kᵢ}(x) = #(pairings of the slots with no pair inside one factor) · d^(−Σkᵢ/2)`.

The near-duplicates found while refactoring are symptoms of the same problem: one idea was
specialized for one situation, then re-specialized for the next instead of generalized. Examples:
`GramCorePathBoundary` and `GramMateEndpointPair` (now sharing `GramSortedEndpointPair`), the pure
and rooted source prefixes, the local and exterior glued sides, and the open-clean and two-walk
stacks.

## 2. The definition

Use the standard notion of graph matrix (Ahn–Medarametla–Potechin) for the two vertex kinds of this
problem: **samples**, labeled in `Fin m`, and **coordinates**, labeled in `Fin d`. Every entry of
the data is `v_{a,i}` for a sample `a` and a coordinate `i`, so edges always join a sample to a
coordinate.

```lean
/-- A graph-matrix shape: sample vertices `S`, coordinate vertices `C`, a multiset of Hermite
degrees on each sample–coordinate pair (empty = no edge), and boundary maps for the row and
column index. -/
structure Shape where
  S : Type
  C : Type
  [fS : Fintype S] [fC : Fintype C] [dS : DecidableEq S] [dC : DecidableEq C]
  deg : S → C → Multiset ℕ
  Bl : Type              -- left boundary index type (`Unit` for one vertex, `Empty` for none)
  Br : Type
  left  : Bl → S ⊕ C     -- a boundary vertex may be a sample or a coordinate,
  right : Br → S ⊕ C     -- and the two boundaries may share vertices (diagonals)
```

**The matrix.** Rows are indexed by labelings of `Bl` and columns by labelings of `Br`, each label
in `Fin m` or `Fin d` according to the kind of its boundary vertex. An entry is the sum, over
injective labelings `s : S ↪ Fin m` and `c : C ↪ Fin d` sending the boundaries to that row and
column, of

`∏_{a,b} ∏_{k ∈ deg a b} h_k(v (s a) (c b))`,

where `h_k` is `sampleHermite d k`, the Hermite polynomial for variance `1/d`. The `MvPolynomial`
version is primary and evaluation is derived, as with `matrixPolynomial` today, so that moments are
computed symbolically.

**Injectivity.** The sum is over injective labelings; §5 explains how this relates to the sum over
all labelings, and recommends having both.

**Multi-edges.** An edge carries a multiset of Hermite degrees, so a product of Hermite factors
on one variable is allowed. *Simple shapes*, with at most one degree per pair, are a subtype; the
current shapes are all simple. The reason for multi-edges is in §4.

**What it covers:**

- a coordinate on each side: today's `d × d` shapes;
- a sample on each side: the `m × m` matrices of the Gram world;
- empty boundaries: vectors, scalars, and the result of taking a trace;
- shared boundary vertices give diagonals exactly. For example, `M` is the shape with two sample
  boundaries, two coordinate vertices and four degree-1 edges, plus a separate diagonal shape
  whose two boundaries are the same sample vertex.

**Gluing uses `Sum` types, not index arithmetic.** `wrap`, `stem` and the cactus encodings become
constructions on `Shape`, with shape isomorphism (an extension of today's `BipartiteShape.Iso`)
as the notion of equality.

## 3. The library, in layers

### Layer 1: shapes

- Isomorphism invariance of the matrix (exists today in a single-kind form,
  `BipartiteShape.Iso.matrix_eq`).
- Transpose (swap the boundaries); vertex, edge and degree counts; connected components.
- Simple shapes and the embedding of `BipartiteShape` and `FramedShape` into `Shape`.

### Layer 2: the algebra of shapes

- **Product:** `M_α · M_β = Σ_γ M_{α ∘_γ β}`, summed over partial matchings `γ` between middle
  vertices of `α` and of `β` of the same kind. Edge multisets of identified pairs are added.
- **Trace:** closing a cyclic word into a scalar shape.
- Linear combinations over `Shape →₀ ℝ`, generalizing today's `FramedCombination`.

### Layer 3: overlap patterns

- One type `OverlapPattern (w : Fin k → Shape)`: a pair of setoids on the sample and coordinate
  occurrences of the word. Its constraints are derived from the word: injective within each copy,
  and boundaries glued cyclically.
- It replaces `TraceOverlapPattern`, `InitialRootedWick.Pattern` and `GramWickPattern`.
- The bijection between labelings and (pattern, injective class labels) is proved once.

### Layer 4: the expectation formula

`E tr(M_{w₁} ⋯ M_{w_k}) = Σ_p (m)_{#S classes} · (d)_{#C classes} · ∏_{edge classes e} #Pairings(e) · d^(−deg(e)/2)`,

where `(n)_r` is the falling factorial and `#Pairings(e)` counts the perfect matchings of the
Hermite slots of the edge class `e` with no pair inside one factor. This is a direct consequence
of `gaussianIntegral_hermiteProduct`. There is no second, raw-slot Wick world, and no Hermite
linearization is needed.

### Layer 5: the deficit and counting

- One definition: `deficit(p) = top(w) − (2·#S classes + #C classes − totalDeg/2)`, where `top(w)`
  is the leading exponent at `m ≍ d²`.
- The three current deficits become instances. **First lemma to prove:** that their constants agree
  with the new definition (not yet checked).
- General counting lemmas:
  - connectivity bounds of Euler type on the number of classes;
  - pinned-incidence bounds, generalizing `fresh_pinned_incidence_bound`
    (`window/critical_intermediate_pinned_inventory.lean`);
  - deficit `0` exactly for tree and noncrossing patterns, which give the semicircle and
    Marchenko–Pastur leading terms (`graph/finite/noncrossing/mp_moments.lean`).

### Layer 6: from moments to norms

- `‖M‖^(2k) ≤ tr((M Mᵀ)^k)`.
- Markov and union-bound wrappers turning moment bounds into high-probability operator radii
  (`QFBound`, `GaussianSampleGood`).
- A coarse general norm bound, for the pieces that can afford a polylogarithmic loss.

## 4. Which identities are exact

**The product identity is exact.** An entry of `M_α M_β` sums over pairs of labelings, one injective
labeling of `α` and one of `β`, that agree on the shared boundary. A middle vertex of `α` and one of
`β` may receive the same label. Grouping the pairs by which vertices coincide, a partial matching
`γ` of same-kind vertices, each group is exactly the set of injective labelings of the glued shape
`α ∘_γ β`. The identity holds term by term as a finite sum. The approximations of the graph-matrix
literature, such as `M_α M_β ≈ M_{α∘β}`, come only later, when the terms with `γ ≠ ∅` are discarded
or bounded.

**Why multi-edges.** If `γ` identifies a sample and a coordinate of `α` with a sample and a
coordinate of `β`, and both shapes have an edge there, the glued shape has two Hermite factors on
one variable, `h_k(x)·h_l(x)`. With one degree per edge, the algebra would need Hermite
linearization,

`h_k h_l = Σ_r c_{k,l,r} h_r`, with `c_{k,l,r} = k! l! / (j! (k−j)! (l−j)!) · d^(−j)` and `j = (k+l−r)/2`.

That is exact too, but turns every product into a linear combination with `d`-dependent
coefficients. With multiset edges the product is exact and coefficient-free (union of the
multisets), and layer 4 computes the expectation of a product of Hermite factors directly.
Linearization is needed only to compare with single-Hermite shapes, for example to prove that
distinct simple shapes are orthogonal.

The only losses in the whole library are in layer 6 and in the estimates built on it.

## 5. Injective and non-injective graph matrices

The definition of §2 sums over injective labelings, as is standard. Dropping injectivity is a
change of basis, not a change in what can be expressed: it makes the algebra easier and the
estimates harder.

**The exact relation.** Write `N_α` for the sum over all labelings and `M_α` for the injective sum.
Grouping the labelings of `N_α` by which vertices of the same kind receive the same label, a
partition `π` of the vertices, each group is the set of injective labelings of the quotient shape
`α/π`, in which merged vertices merge their edges into multi-edges. Hence

`N_α = Σ_π M_{α/π}`, with coefficient `1` on every term.

The inverse is Möbius inversion on the partition lattice, `M_α = Σ_π μ(π) N_{α/π}`, with
alternating coefficients `μ(π) = ∏_{blocks B} (−1)^(|B|−1) (|B|−1)!`.

**What improves without injectivity:**

- **Products are a single shape.** `N_α N_β = N_{α∘β}`: glue the boundary, with no intersection
  terms, because a sum over all labelings is just matrix multiplication. Traces are single closed
  shapes.
- **The natural objects of the proof are non-injective.** `gramMatrix` has entries
  `⟨vᵢ,vⱼ⟩² = Σ_{a,b} vᵢₐvᵢᵦvⱼₐvⱼᵦ`, a sum over all labelings including `a = b`. Its injective part
  is exactly `offdiagGram` (`a ≠ b`), a split the repository carries by hand as the off-diagonal
  world. The witness `p(Q)` is a polynomial in matrices, so products are the native operation.
- **Counting is simpler.** Sums over all labelings give exact powers `d^(#classes)` instead of
  falling factorials.

**What gets worse:**

- **Centering and orthogonality are lost.** Injectivity together with Hermite edges is what makes
  graph matrices nearly orthogonal and mean zero: every edge sits on its own Gaussian variable, so
  `E[h_k(x)] = 0` and distinct shapes do not correlate. Once vertices may coincide, two edges can land
  on one variable, giving factors such as `h_k(x)h_l(x)` with nonzero mean. Hermite polynomials stop
  doing their job, and raw monomials with Wick's formula become the natural choice.
- **Norm bounds do not hold shape by shape.** The bound `‖M_α‖ ≈ n^((|V|−|separator|)/2)` relies on
  injectivity. `N_α` contains its collapsed shapes `α/π`, which have fewer vertices but stacked,
  uncentered edges and can dominate; merging the vertices of an `h₁h₁` path, for example, produces a
  mean-`1/d` diagonal term. Bounding `N_α` requires expanding it into the injective `M_{α/π}` anyway.
- **The Möbius direction is expensive.** For shapes of the size used here (degree about
  `d^(1/45)`), there are about Bell-number many partitions and factorially large Möbius
  coefficients. An argument that needs `M = Σ μ N` would lose far more than the `K⁻³` budget allows.

**Consequence for the proof.** The horizontal estimate exists because products of injective graph
matrices have intersection terms: `horizonErr` measures how far the retained injective expansion is
from satisfying the recurrence exactly. With non-injective definitions this error would vanish by
construction, and the cost would move into showing that the uncentered collapsed terms are small,
which is the same estimate in a different place.

**Recommendation.** Use both definitions:

- the non-injective `N_α` as the definition, since it matches the algebra of the construction
  (`𝓛`, `𝓛*`, `M`, `p(Q)`);
- the injective `M_α` as the basis for estimates;
- the coefficient-free identity `N_α = Σ_π M_{α/π}` as the bridge.

The proof only ever needs that direction ("expand the natural object into injective pieces, then
bound each piece"), so the Möbius blow-up never arises, and the number of partitions is the counting
the proof already does. The split of the Gram world into diagonal and off-diagonal parts then comes
for free.

## 6. The two conventions as dual bases

The relation between the injective and the non-injective conventions is a change of basis of the
same kind as the Fourier transform: a structured, invertible transform that exchanges which
operations are simple. It is not unitary, and the two directions do not cost the same.

**A zeta transform.** The identity `N_α = Σ_π M_{α/π}` of §5 (`allMatrix_eq_sum_quotients` in the
library) is the zeta transform of the partition lattice, and its inverse
`M_α = Σ_π μ(π) N_{α/π}` is the Möbius transform. For the shape with `n` sample vertices and no
edges, `N = mⁿ` and `M_{α/π} = (m)_{#blocks}`, and the identity reads

`mⁿ = Σ_k S(n,k)·(m)_k`,

with `S(n,k)` the Stirling numbers of the second kind. So the non-injective convention is the power
basis and the injective one the falling-factorial basis; the general identity is the shape-valued
version of this. It is the same transform that relates moments and cumulants,
`E[xⁿ] = Σ_π ∏_B κ_{|B|}`.

**The same duality on edges.** Hermite polynomials are this change of basis one level down, over
matchings of slots instead of partitions of vertices: `xⁿ = Σ_{partial matchings} d^(−#pairs)·
h_{n−2·#pairs}(x)` is the Wick formula, and `h_n` is the Wick-ordered monomial `:xⁿ:`. An injective
Hermite graph matrix is the fully normal-ordered object at both levels; a non-injective graph
matrix with monomial edges is the raw object at both.

**Where the Fourier analogy is real.** The Fourier transform exchanges convolution and
multiplication. Here:

- in the non-injective basis, products are simple: `N_α N_β = N_{α∘β}` is a single glued shape,
  because a sum over all labelings is ordinary matrix multiplication. The natural objects of the
  construction live in this basis: `𝓛`, `𝓛*`, the Gram matrix `M`, the witness `p(Q)`;
- in the injective basis, products are a convolution, `M_α M_β = Σ_γ M_{(α⊔β)/γ}`, but analysis is
  simple: shapes are centered and nearly orthogonal under the Gaussian measure, and norms are bounded
  shape by shape. This plays the role of Plancherel.

For the Möbius algebra of a finite lattice (Solomon), this is a theorem: the zeta transform turns
join-multiplication into a product of orthogonal idempotents. Graph-matrix multiplication is not the
lattice join, so for graph matrices it is an analogy, not a theorem.

**Where it breaks.** The Fourier transform is unitary and symmetric. Zeta and Möbius are triangular:
the zeta direction has coefficient one, the Möbius direction factorially large alternating
coefficients. This asymmetry is why the proof only goes from the natural, non-injective objects to
the injective basis and never back. The closest genuine Fourier analogue is the Boolean lattice,
where the zeta transform and the Walsh–Hadamard transform are both tensor powers of a `2 × 2`
matrix, `[[1,1],[0,1]]` against `[[1,1],[1,−1]]`.

**Consequence.** Non-injective is the algebraic side, where compositions are trivial; injective is
the analytic side, where estimates are local. The horizontal error `horizonErr` is what the proof
pays for doing algebra in the analytic basis.

## 7. What the library does not simplify

- **Sharp estimates.** The general norm bound, `‖M_α‖ ≲ n^((|V(α)|−|S_min|)/2)` times a
  combinatorial factor, loses factors like `(|V|·q)^(O(|V|))`. This is the kind of loss behind the
  paper's `[Cq(D+1)]^(C(D+1))`, which is too large at the degree `D = 12K+2`, `K = ⌈d^(1/45)⌉`, used
  here. The 31/16 proof needs exact fourth-moment counts with the exact constant in front of the
  deficit (for example `2·pinnedRows + pinnedCols ≤ 6·deficit + 7K − 6`). The library would make
  each such estimate "expand with layer 4, bound with layer 5", but the estimates themselves stay
  delicate.
- **The structure of the argument.** The split of the vertical correction into pieces, the
  inverse transfers (Neumann and Jacobi expansions, Schur complements) and the power budgets all
  remain.

The gain is mostly less repetition and clearer statements. Combinatorial files are about 65% of
the roughly 302,000 Lean lines, and much of that restates the same machinery for each world.

## 8. Migration plan

1. Build layers 1–5 next to the current code, in a new namespace.
2. Prove that `TraceOverlapPattern`, `InitialRootedWick.Pattern` and `GramWickPattern` are
   equivalent to `OverlapPattern` of the corresponding words, and that the three current deficits
   agree with the new one.
3. Migrate one world at a time, deleting the specialized copies as they become unused:
   1. the horizontal world, closest to the new definition;
   2. the rooted world;
   3. the Gram world, which gains most from sample boundaries but is the largest (177 files).

A good pilot is the shared core of `TraceOverlapPattern` and the rooted `Pattern`: two developments
already use them almost verbatim, so the equivalence of step 2 is cheap and the payoff is visible
immediately.

## 9. Open questions

- Do the three current deficits agree, up to the choice of leading exponent, with the single
  definition of layer 5?
- Is a general boundary type (`Bl`, `Br`) needed, or do single vertices and empty boundaries
  suffice? Every matrix found so far has a boundary of at most one vertex per side.
- How should cactus encodings (`graph/cactus`) and derivation trees map to `Shape`: as a function
  `DerivationTree → Shape`, or as a predicate on shapes?
