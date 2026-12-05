import graph.reference.global_weighted_mass
import graph.horizontal.global_tail_tag_alphabet
import graph.actual.copy_support_excess
import graph.minimal
import graph.finite.surjection_anchors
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
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import Mathlib.Data.Fintype.Vector
import graph.unrestricted_wick_pairing_count
import graph.proper.correction
import graph.coefficient_contraction
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.gaussian.fourier
import graph.rectangular_collision_intervals
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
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
import graph.critical.boundary
import graph.positive.rank_one_inverse_error

/-!
# Quotient extension weight

A counted global word alphabet for the actual minimal marked copies
-/

/-! ## `marked_word_alphabet` -/

section

/-! # A counted global word alphabet for the actual minimal marked copies

Each copy contributes one local S address. Only S positions beyond those
2q addresses use the global position pool, and tail tags use one threshold
per S-free run. This alphabet contains no unconstrained binary trace word.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MarkedCopyWords SegmentedTailTags

def referenceRectangularCopy (q n : ℕ) (i : Fin (2*q*(n+2))) : Fin (2*q) :=
  (finProdFinEquiv.symm i).1

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
