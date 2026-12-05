import graph.reference.actual
import graph.reference.joint_degree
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
import graph.actual.local_middle_support
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.unrestricted_wick_pairing_count
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.finite.exceptional_count
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import graph.exceptional.square_excess
import graph.critical.boundary
import graph.critical.zero_circle_root
import graph.parent_pairs
import Mathlib.Algebra.CharP.Two
import graph.block.closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import graph.critical.repeated_circle_completion
import graph.defect_port_cut
import graph.variance.seminorm
import Mathlib.Data.Finset.Sort
import graph.counting
import Mathlib.Algebra.Order.Chebyshev
import graph.minimal
import graph.core.prefix_supported_streams

/-!
# Global weighted mass

Actual finite arity ranges and the shared sharp address degree
-/

/-! ## `arity_budgets` -/

section

/-! # Actual finite arity ranges and the shared sharp address degree -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

namespace ActualReferenceCoreInput

theorem middle_count_le {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) :
    (middleOccurrences X.pattern.square Sigma.fst).card ≤ 2*δ := by
  have hh := middleSquares_total_le_twice_deficit X.trees d X.pattern X.nonzero
  rw [X.deficit_eq] at hh
  rw [exceptionalExcess_middle_occurrence_card]
  exact_mod_cast hh

theorem reference_count_le {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : (criticalReferenceSlots X.pattern).card ≤ 8*δ := by
  have hc := middleStepCircleOccurrences_card_le_four_deficit X.trees d X.pattern X.nonzero
  have hw := middleStepWeight_le_four_deficit X.trees d X.pattern X.nonzero
  have hr := referenceSlots_card_le_middle_surplus X.trees d X.pattern X.nonzero
  rw [X.deficit_eq] at hc hw
  omega

theorem joint_address_degree_le {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word)
    (q : ℕ) (hS : 2*q ≤ middleStepCount X.pattern) :
    2*(middleOccurrences X.pattern.square Sigma.fst).card+(criticalReferenceSlots X.pattern).card ≤
      4*q+8*(δ-q) := by
  have hh := joint_row_reference_degree_le X.trees d q X.pattern X.nonzero hS
  rw [X.deficit_eq,←exceptionalExcess_middle_occurrence_card] at hh
  have hs := middleStepCount_le_twice_deficit X.trees d X.pattern X.nonzero
  rw [X.deficit_eq] at hs
  have hq : q ≤ δ := by omega
  have hr : ((2*(middleOccurrences X.pattern.square Sigma.fst).card+
      (criticalReferenceSlots X.pattern).card : ℕ) : ℤ) ≤ ((4*q+8*(δ-q) : ℕ) : ℤ) := by omega
  exact_mod_cast hr

end ActualReferenceCoreInput
end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
