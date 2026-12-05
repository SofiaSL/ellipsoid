import graph.rectangular_collision_intervals
import graph.exceptional.zero
import quantitative.decorations
import graph.overlap.dimension_bound
import graph.overlap.rough_count
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.unrestricted_wick_pairing_count
import graph.semicircle.recurrence
import graph.backtrack_leading_covariance
import graph.overlap.reflection_steps
import graph.core.prefix_supported_streams
import graph.core.circle
import graph.sparse
import graph.core.exceptional_encoding
import graph.core.square
import graph.cycle_ownership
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
import graph.trace.overlap
import graph.exact_covariance
import Mathlib.Data.Fintype.Vector
import graph.proper.correction
import graph.coefficient_contraction
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.gaussian.fourier
import graph.first.reuse
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.finite.exceptional_count
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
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
import graph.positive.rank_one_inverse_error
import graph.norm.weighted_tail
import graph.supported_wick_deficit_partition
import graph.reference.oriented_marked_aggregation
import graph.low

/-!
# Sector eventual mass

Actual forward or reflected interval labels at a known copy orientation
-/

/-! ## `interval_layout` -/

section

/-! # Actual forward or reflected interval labels at a known copy orientation -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualOrientedIntervals
open Quantitative HorizontalInterval TraceReflection
variable {c n K d m : ℕ}

def trees (ts : Fin K → DerivationTree) (flip : Bool) : Fin K → DerivationTree :=
  if flip then reverseTrees ts else ts

noncomputable def labels (ts : Fin K → DerivationTree)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) (flip : Bool) :
    TraceOccurrenceLabeling (CorePhysical.Shapes (trees ts flip)) d m := by
  cases flip
  · exact l
  · exact labeling ts l

def copyStart (i : Fin c) (flip : Bool) : ℕ :=
  RectangularCollision.start (n := n) (if flip then i.rev else i)

theorem copyEnd (i : Fin c) (flip : Bool) : copyStart (n := n) i flip+n+1 < c*(n+2) :=
  RectangularCollision.end_lt (if flip then i.rev else i)

def nativeBlock {K : ℕ} (flip : Bool) (a : Fin K) : Fin K := if flip then a.rev else a

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualOrientedIntervals

end
