import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.block.peak_existence
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.cycle_ownership
import graph.square.endpoint_balance
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.unrestricted_wick_pairing_count
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.cut.partition
import graph.finite.exceptional_count
import graph.partial_matching_contraction
import graph.regular.wick_partition
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import graph.defect_port_cut

/-!
# Physical circle

This module collects the following parts, each in its own section:

- `trace_glue_cuts`: Actual trace-glue cuts in the greedy residual core
- `physical_circle`: Actual physical circle nodes of the trace core
-/

/-! ## `trace_glue_cuts` -/

section

/-!
# Actual trace-glue cuts in the greedy residual core

An outgoing trace node represents a block's right circle and its successor's
left circle. Cut the cyclic root, every node incident to S, and every R/F
branch transition. In a core with no adjacent F/R, retained nodes are F/F
or R/R. A circle class labels at most one F/F node and at most one R/R
node, by its actual first and last appearances respectively.

The cut has at most one plus twice the S count plus the F-run-start count,
hence at most six times the original deficit plus two on the actual greedy
core. This does not assert a global mate decoder or a common block partner.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem traceNextIndex_injective {k : ℕ} :
    Function.Injective (nextIndex : Fin k → Fin k) := by
  intro i j hij
  have hv : (i.val + 1) % k = (j.val + 1) % k := congrArg Fin.val hij
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  by_cases hie : i.val + 1 = k
  · by_cases hje : j.val + 1 = k
    · omega
    · have hjl : j.val + 1 < k := by omega
      rw [hie, Nat.mod_self, Nat.mod_eq_of_lt hjl] at hv
      omega
  · have hil : i.val + 1 < k := by omega
    by_cases hje : j.val + 1 = k
    · rw [hje, Nat.mod_self, Nat.mod_eq_of_lt hil] at hv
      omega
    · have hjl : j.val + 1 < k := by omega
      rw [Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt hjl] at hv
      omega

theorem traceNextIndex_successor_of_ne_zero {k : ℕ} (i : Fin k)
    (hn : (nextIndex i).val ≠ 0) : (nextIndex i).val = i.val + 1 := by
  have hi := i.isLt
  by_cases hie : i.val + 1 = k
  · have hz : (nextIndex i).val = 0 := by
      change (i.val + 1) % k = 0
      rw [hie, Nat.mod_self]
    exact False.elim (hn hz)
  · have hil : i.val + 1 < k := by omega
    exact Nat.mod_eq_of_lt hil

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `physical_circle` -/

section

/-!
# Actual physical circle nodes of the trace core

An internal circle occurrence is one physical node. An outgoing trace node
joins one block's right boundary to its successor's left boundary. After the
actual trace cuts and S-middle internal-circle cuts, every retained node
contains a first or last class occurrence. Distinct nodes have distinct
occurrence representatives. Consequently each actual circle class has at
most two retained physical nodes, even when it has many block occurrences.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev Shapes {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :=
  fun i => (Cactus.encode (ts i)).toShape

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
