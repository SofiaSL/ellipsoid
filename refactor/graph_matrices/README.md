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
| `shape.lean` | `eval_matrixPoly`, `matrix_transpose`, `Iso.matrix_eq` and `Iso.value_eq` (isomorphism invariance), `weight_join`, `weight_quotient`, `sum_matrix` |
| `partition.lean` | **All labelings are sums of injective ones:** `allMatrix_eq_sum_quotients` (`allMatrix τ = Σ_{πS,πC} matrix (τ.quotient πS πC)`, every coefficient one) and `allValue_eq_sum_quotients`; `sum_fun_eq_sum_setoid` |
| `overlap.lean` | Overlap patterns with distinctness and gluing constraints; `classLabelingEquiv` (a labeling is its pattern plus injective class labels), `sum_overlapLabelings`, `sum_overlapLabelings_pattern` (descending factorials), `Shape.sum_overlapLabelings_matrix` |
| `product.lean` | **Exact product:** `matrix_mul_eq_sum` (`M_α · M_β = Σ_γ M_{(α ⊔ β)/γ}` over the overlap patterns gluing the matched boundary); **exact trace:** `trace_matrix_eq_sum` (the trace is the sum of the values of the closures); compatibility lemmas to iterate both |
| `moments.lean` | `integral_weight` (an injective labeling factors into edge moments), `integral_value` (`E[value] = (m)_{|S|}(d)_{|C|} ∏ edgeMoment`), `integral_matrix`, `integral_value_eq_zero_of_singleton`, `integral_value_eq_zero_of_odd`, `integral_allValue`, `integral_trace` |
| `norm.lean` | `opNorm_sq_le_frobSq`, `frobSq_eq_trace`, **trace method** `opNorm_pow_le_trace` (`‖A‖^(2·2^j) ≤ tr((AᵀA)^(2^j))`), **Markov** `measure_opNorm_ge_le`, `isPolyFn_trace_pow`, and `Shape.measure_opNorm_ge_le` for graph matrices |
| `deficit.lean` | `totalDegree`, `dimensionExponent` (`2|S| + |C| − totalDegree/2`), `pairingCount`, power counting `integral_value_le` and `integral_value_le_rpow` (`E[value] ≤ pairingCount · γ^{|S|} · d^{dimensionExponent}` when `m ≤ γd²`), `card_pairing_le` |
| `examples.lean` | `ofBipartite_matrix` (every `BipartiteShape` of `graph/cactus.lean` is a shape with the same matrix); `allMatrix_gramShape` (the Gram matrix `⟨vᵢ,vⱼ⟩²` is the all-labelings matrix of the four-cycle shape, so its split into off-diagonal and diagonal parts is an instance of `allMatrix_eq_sum_quotients`) |

`library.lean` imports everything except the examples.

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
| `TraceOverlapPattern`, `InitialRootedWick.Pattern`, `GramWickPattern` | `OverlapPattern` of the matching constraints (`traceConstraints`, `productConstraints`, or custom ones) |
| `traceClassLabelingEquiv`, `classLabelingEquiv` (rooted) | `classLabelingEquiv` |
| `sum_traceOccurrenceLabelings`, `sum_labelings_eq_class_labels` | `sum_overlapLabelings_pattern` |
| `integral_partitioned_product`, `integral_weight_ofClassLabels` | `integral_partitioned_product`, `Shape.integral_weight` |
| `gramMatrix` and `offdiagGram` (`linalg/operators.lean`, `graph/compressed/mp_inverse_identity.lean`) | `gramShape`, `allMatrix_gramShape`, `allMatrix_eq_sum_quotients` |
| The three `dimensionDeficit` definitions | `Shape.dimensionExponent` |

## Not included

* Hermite linearization (`h_k h_l = Σ_r c_{k,l,r} h_r`): not needed, because edges carry multisets
  and the Wick formula handles products directly.
* The Möbius inverse of `allMatrix_eq_sum_quotients`: the proof only ever needs the direction
  proved here.
* Traces of words of more than two factors as a single statement: they follow by iterating
  `matrix_mul_eq_sum` and closing with `trace_matrix_eq_sum`, using the compatibility lemmas of
  `product.lean`.
* General graph-matrix norm bounds in terms of separators: the trace method here applies to any
  shape, but the combinatorial bound on its trace moments is left to each use, as in the proof.
