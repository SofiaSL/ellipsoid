# Graph-matrix library

A self-contained Lean library of graph matrices for this repository, following the design in
[`refactor/graph_matrices.md`](../graph_matrices.md). It does not change or replace any existing
code; it is a separate Lake library.

```
lake build GraphMatrices        # builds every module below
```

It depends on Mathlib and three foundational files of the project, none of which it modifies:
`model/basic.lean` (the Gaussian sample), `random_matrix/gaussian.lean` (the sample as a product
measure, integrability of polynomials) and `random_matrix/hermite_wick.lean` (Hermite polynomials
and the Wick formula). Every theorem uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry`.

## Definitions

A **shape** (`Shape`, in `shape.lean`) is a small bipartite multigraph:

| Field | Meaning |
|---|---|
| `S`, `C` | sample vertices (labeled in `Fin m`) and coordinate vertices (labeled in `Fin d`) |
| `deg a b : Multiset ℕ` | the Hermite degrees on the pair `(a, b)`; empty means no edge |
| `L`, `R` | left and right boundary points (row and column index) |
| `left`, `right` | the vertex, sample or coordinate, at each boundary point; boundaries may share vertices |

For the sample `v : Fin m → Fin d → ℝ`, a labeling `s : S → Fin m`, `c : C → Fin d` has weight
`∏_{a,b} ∏_{k ∈ deg a b} h_k(v (s a) (c b))`, with `h_k` the Hermite polynomials of variance `1/d`.

* `Shape.matrix τ v`: the **graph matrix**, the sum of weights over injective labelings with given
  boundary labels. Rows and columns are indexed by `L → Fin m ⊕ Fin d` and `R → Fin m ⊕ Fin d`.
* `Shape.allMatrix τ v`: the same sum over all labelings.
* `Shape.value`, `Shape.allValue`: the sums of all entries (the scalar of a shape without boundary).
* `Shape.matrixPoly`, `Shape.allMatrixPoly`: the same matrices with polynomial entries.
* `Shape.transpose`, `Shape.Iso`, `Shape.join` (disjoint union), `Shape.quotient` (identify vertices
  of the same kind, adding the degree multisets of merged edges).

## Theorems

| File | Content |
|---|---|
| `gaussian.lean` | Independence of coordinates; the moment of one edge, `edgeMoment`, and its Wick formula `edgeMoment_eq_pairings` (number of pairings of the Hermite slots with no pair inside one factor, times `d^(−Σk/2)`); `edgeMoment_singleton` (mean zero), `edgeMoment_of_odd`, `edgeMoment_nonneg` |
| `shape.lean` | `eval_matrixPoly`, `matrix_transpose`, `Iso.matrix_eq` and `Iso.value_eq` (isomorphism invariance), `weight_join`, `Shape.sigma` and `weight_sigma` (disjoint union of a family), `weight_quotient`, `sum_matrix` |
| `partition.lean` | **All labelings are sums of injective ones:** `allMatrix_eq_sum_quotients` (`allMatrix τ = Σ_{πS,πC} matrix (τ.quotient πS πC)`, every coefficient one) and `allValue_eq_sum_quotients`; `sum_fun_eq_sum_setoid` |
| `overlap_core.lean` | The generic overlap patterns, depending only on Mathlib; the main development's trace and rooted patterns (`graph/trace/overlap.lean`, `graph/vertical/initial/rooted/`) are instances of it |
| `overlap.lean` | Overlap patterns with distinctness and gluing constraints; `classLabelingEquiv` (a labeling is its pattern plus injective class labels), `sum_overlapLabelings`, `sum_overlapLabelings_pattern` (descending factorials), `Shape.sum_overlapLabelings_matrix` |
| `product.lean` | **Exact product:** `matrix_mul_eq_sum` (`M_α · M_β = Σ_γ M_{(α ⊔ β)/γ}` over the overlap patterns gluing the matched boundary); **exact trace:** `trace_matrix_eq_sum` (the trace is the sum of the values of the closures); compatibility lemmas to iterate both |
| `moments.lean` | `integral_weight` (an injective labeling factors into edge moments), `integral_value` (`E[value] = (m)_{|S|}(d)_{|C|} ∏ edgeMoment`), `integral_matrix`, `integral_value_eq_zero_of_singleton`, `integral_value_eq_zero_of_odd`, `integral_allValue`, `integral_trace` |
| `norm.lean` | `opNorm_sq_le_frobSq`, `frobSq_eq_trace`, **trace method** `opNorm_pow_le_trace` (`‖A‖^(2·2^j) ≤ tr((AᵀA)^(2^j))`), **Markov** `measure_opNorm_ge_le`, `isPolyFn_trace_pow`, and `Shape.measure_opNorm_ge_le` for graph matrices |
| `deficit.lean` | `totalDegree`, `dimensionExponent` (`2|S| + |C| − totalDegree/2`), `pairingCount`, power counting `integral_value_le` and `integral_value_le_rpow` (`E[value] ≤ pairingCount · γ^{|S|} · d^{dimensionExponent}` when `m ≤ γd²`), `card_pairing_le` |
| `bookkeeping.lean` | Simp lemmas for `transpose`, `join`, `quotient` and boundary labels; `quotientBotIso` (the trivial quotient is the shape itself); `quotientQuotientIso` (a quotient of a quotient is a quotient); `sum_by_class` |
| `combination.lean` | **Linear combinations:** `Term`, `Comb`, `Comb.matrix_mul` (exact products of combinations), `Comb.trace_matrix`, `Comb.integral_trace`, `Comb.transpose`; `Comb.CoordinateBoundary` makes every product and trace compatible, so **words** of any length expand by iterating `Comb.mul` (`coordinateBoundary_mul`); `Comb.measure_opNorm_ge_le` |
| `counting.lean` | `card_setoid_le` (at most `n^n` partitions), `card_overlapPattern_le`; pinned labelings `card_pinned`, fibers `sum_card_fiber`, `card_le_mul_of_fiber_le`; the graph `Shape.graph`, **Euler** `card_le_card_support_add_one`, `isTree_iff`, `dimensionExponent_le` (`≤ |S| + 1` for connected shapes with edges of degree at least two) and `dimensionExponent_eq_of_isTree` (equality for trees with degree-two edges) |
| `separator.lean` | **Vertex separators** (`IsVertexSeparator`, `Shape.IsSeparator`); **threshold rounding** `pow_le_prod_pow_of_walks` (no max-flow or Menger); the trace closure of `tr((AᵀA)^q)` (`IsClosure`, `IsPaired`); the **walk bound** `sum_labelCount_le` (`Σ n_v ≤ q·length + 1` along any walk between the boundaries) and the **separator bound** `separator_bound` on the label count: `w₀^{q−1} ∏ N_v^{n_v} ≤ (∏ N_v)^q (∏_{Iso} N_v)^q` |
| `examples.lean` | `ofBipartite_matrix` (every `BipartiteShape` of `graph/cactus.lean` is a shape with the same matrix); `allMatrix_gramShape` (the Gram matrix `⟨vᵢ,vⱼ⟩²` is the all-labelings matrix of the four-cycle shape, so its split into off-diagonal and diagonal parts is an instance of `allMatrix_eq_sum_quotients`) |

| `bridges.lean` | `ofFramed` (a `FramedShape` is a shape), `Iso.refl`, `Iso.trans`, `Shape.wrap` and `wrapIso` (the cactus wrap is the shape wrap), `stemShape` and `stemIso` (the cactus stem is the iterated wrap) |
| `linear_maps.lean` | The constraint map `𝓛` as a shape operation (`constraintMap_allMatrix`), its adjoint `𝓛*` (`liftMap_sampleVector`), and the off-diagonal Gram matrix as a sample-all-labelings matrix of the four-cycle (`offdiagGram_eq`) |

| `test_trace_word.lean` | **Test against the existing code:** `integral_matrixProduct_trace_overlap'` re-proves the horizontal trace-moment formula `integral_matrixProduct_trace_overlap` of `graph/trace/overlap.lean`, with the same statement, from `sum_overlapLabelings_value` and `integral_value`; `overlapMoment_eq` identifies the existing pattern moment with the library's edge-moment product of the quotient shape |

| `norm_bound.lean` | **The separator norm bound** (Ahn–Medarametla–Potechin): `trace_pow_labelMatrix` (trace of `(AᵀA)^q` as a sum over closures), `integral_prod_edgeProduct` and `prod_edgeMoment_le` (moments at arbitrary labels), **color coding** `Shape.sum_coloredMatrix`, `Shape.isPaired_of_prod_ne_zero`, `Shape.closureCount_le`, and `Shape.measure_opNorm_ge_le_separator` / `measure_opNorm_ge_le_minSeparator`: `P(‖M_τ‖ ≥ t) ≤ separatorMomentBound / t^{2q}`, which is `polylog · √(m^{|S|−|X_S|+|Iso_S|} d^{|C|−|X_C|+|Iso_C|} d^{−totalDegree})` to the power `2q`; `isProper_ofBipartite` |
| `parity.lean` | **Parity** (Potechin–Turner–Venkat–Wein): `vertexDegree`, degrees add under quotients, the handshake `even_sum_vertexDegree_component`, `reachable_of_odd`, and `min_le_separator_weight` (connected boundaries give `w₀ = min m d`) |
| `bipartite_norm.lean` | `opNorm_submatrix_le`, `opNorm_bipartite_le`, and `measure_opNorm_ge_le_bipartite`: the separator norm bound for the `d × d` matrices `BipartiteShape.matrix` of the proof |

`library.lean` imports everything except `examples`, `bridges`, `linear_maps`, `test_trace_word`, and `norm_bound`, `parity`, `bipartite_norm` (which import `examples`), which connect the
library to the main development.

## How the pieces fit

Every identity of the library is exact; the only inequalities are in `norm.lean` and `deficit.lean`.

1. A product or a trace of graph matrices is a sum of graph matrices of quotient shapes
   (`product.lean`), by grouping labelings by their overlap pattern (`overlap.lean`).
2. A non-injective sum is a sum of injective ones (`partition.lean`), with coefficient one.
3. The expectation of an injective shape is a product of edge moments times two descending
   factorials (`moments.lean`), and each edge moment is a Wick count (`gaussian.lean`).
4. Power counting turns this into `d^{dimensionExponent}` (`deficit.lean`), and the trace method
   with Markov turns trace moments into high-probability operator-norm bounds (`norm.lean`).

## Relation to the existing code

| Existing | In this library |
|---|---|
| `BipartiteShape`, `BipartiteShape.matrix` (`graph/cactus.lean`) | `ofBipartite`, `ofBipartite_matrix` |
| `TraceOverlapPattern`, `InitialRootedWick.Pattern` (now instances of `overlap_core.lean`), `GramWickPattern` | `OverlapPattern` of the matching constraints (`traceConstraints`, `productConstraints`, or custom ones) |
| `traceClassLabelingEquiv`, `classLabelingEquiv` (rooted) | `classLabelingEquiv` |
| `sum_traceOccurrenceLabelings`, `sum_labelings_eq_class_labels` | `sum_overlapLabelings_pattern` |
| `integral_partitioned_product`, `integral_weight_ofClassLabels` | `integral_partitioned_product`, `Shape.integral_weight` |
| `gramMatrix` and `offdiagGram` (`linalg/operators.lean`, `graph/compressed/mp_inverse_identity.lean`) | `gramShape`, `allMatrix_gramShape`, `allMatrix_eq_sum_quotients` |
| The three `dimensionDeficit` definitions | `Shape.dimensionExponent` |
| `FramedShape`, `FramedShape.wrap`, `FramedShape.stem` (`graph/cactus.lean`) | `ofFramed`, `wrapIso`, `stemIso` |
| `constraintMap`, `liftMap` (`𝓛`, `𝓛*`) | `constraintMap_allMatrix`, `liftMap_sampleVector` |

## Not included

* Hermite linearization (`h_k h_l = Σ_r c_{k,l,r} h_r`): not needed, because edges carry multisets
  and the Wick formula handles products directly.
* The Möbius inverse of `allMatrix_eq_sum_quotients`: the proof only ever needs the direction
  proved here.
