import graph.core.prefix_supported_streams
import graph.cycle_ownership
import graph.square.endpoint_balance
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.overlap.dimension_bound
import graph.overlap.rough_count
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.unrestricted_wick_pairing_count
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.cut.partition
import graph.finite.exceptional_count
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.regular.wick_partition
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import graph.core.square
import graph.core.circle
import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.trace.overlap
import graph.exact_covariance
import graph.core.exceptional_encoding
import Mathlib.Data.Fintype.Vector
import graph.variance.seminorm
import Mathlib.Data.Finset.Sort
import graph.counting
import Mathlib.Algebra.Order.Chebyshev
import graph.proper.correction
import graph.sparse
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
import graph.reference.joint_degree
import graph.actual.local_middle_support

/-!
# Actual

General actual supported reference inputs without an FR stopping restriction
-/

/-! ## `actual_core_input` -/

section

/-! # General actual supported reference inputs without an FR stopping restriction

The LAST parser and its unmatched-cost allocation work before greedy FR
cancellation. Its input therefore records every actual nonzero pattern/Wick
pair of a fixed step word and deficit, including adjacent F/R positions.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

abbrev ActualReferenceCoreInput (f : DerivationTree →₀ ℝ) (k d δ : ℕ)
    (word : Fin k → Bool × Bool) :=
  Σ ts : Fin k → f.support,
    {P : PatternWickWitness (Shapes (fun i => (ts i).val)) //
      overlapMoment d P.1 ≠ 0 ∧ word = blockFRWord P.1 ∧
        dimensionDeficit (fun i => (ts i).val) P.1 = (δ : ℤ)}

noncomputable instance actualReferenceCoreInputFintype (f : DerivationTree →₀ ℝ)
    (k d δ : ℕ) (word : Fin k → Bool × Bool) : Fintype (ActualReferenceCoreInput f k d δ word) :=
  Fintype.ofFinite _

namespace ActualReferenceCoreInput
abbrev trees {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : Fin k → DerivationTree := fun i => (X.1 i).val
abbrev pattern {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : TraceOverlapPattern (Shapes X.trees) := X.2.val.1

abbrev nonzero {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : overlapMoment d X.pattern ≠ 0 := X.2.property.1

abbrev deficit_eq {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : dimensionDeficit X.trees X.pattern = (δ : ℤ) :=
  X.2.property.2.2

end ActualReferenceCoreInput

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
