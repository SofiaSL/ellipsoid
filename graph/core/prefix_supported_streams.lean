import graph.core.square
import graph.cycle_ownership
import graph.core.circle
import graph.cut.partition
import graph.regular.wick_partition
import graph.square.endpoint_balance
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.core.exceptional_encoding
import Mathlib.Data.Fintype.Vector
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.unrestricted_wick_pairing_count
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.finite.exceptional_count
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import graph.variance.seminorm
import Mathlib.Data.Finset.Sort
import graph.counting
import Mathlib.Algebra.Order.Chebyshev
import graph.critical.repeated_circle_completion
import graph.critical.zero_circle_root
import graph.parent_pairs
import Mathlib.Algebra.CharP.Two
import graph.block.closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import graph.defect_port_cut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import graph.exceptional.square_excess
import graph.minimal
import graph.critical.boundary
import graph.overlap.reflection_steps
import graph.proper.correction
import graph.sparse

/-!
# Prefix supported streams

Actual single-Wick weight allocated to the extracted streams
-/

/-! ## `prefix_wick_weight` -/

section

/-!
# Actual single-Wick weight allocated to the extracted streams

The finite-label factor is separated from Wick multiplicity. Exact clean
and unmatched tree conservation transfer the original coefficient product
to the actual streams. The only aspect correction is 8^deficit. Clean
payloads are normalized to one orientation alphabet; their weight contains
no independent automorphism or Hermite factor. Those choices already live
in the payload. Ordinary primary symbols are counted later, at their actual
unmatched cost, before replacing gamma/2 by gamma.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def actualWickLabelFactor {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d m : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) : ℝ :=
  (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
    (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) *
      (d : ℝ)⁻¹ ^ (2 * ∑ i, (ts i).cost)

theorem actualWickLabelFactor_nonneg {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d m : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) : 0 ≤ actualWickLabelFactor ts d m p := by
  unfold actualWickLabelFactor
  positivity

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
