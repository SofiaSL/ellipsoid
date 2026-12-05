import graph.finite.exceptional_count
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.diagonal_mixed_root_wick
import graph.vertical.initial.local.source
import graph.vertical.initial.source.row_pruning
import graph.wick.copy_partition
import Mathlib.Data.ZMod.Basic
import graph.matching.fiber_uncut_row_label
import graph.finite.quotient.boundary_merge
import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import graph.stationary.one_walk_clean_raw
import graph.offdiag.schur.stationary.source
import graph.multi.walk.source_model
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.schur.projected_deficit_decomposition
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.polynomial.matrix_norm_moments
import graph.projected.identity
import graph.middle.tail_envelope
import graph.wick.matching_edge_chart
import graph.two.slot_row_mate_recovery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import graph.coefficient_contraction
import Mathlib.Data.Fintype.Pi
import graph.finite.incidence
import graph.vertical.stem.row_depth_split
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.linear_interval_one_gap
import graph.vertical.root.pair.generated.continuation_ledger
import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.finite.uniform_coordinate_restriction
import graph.cycle_ownership
import graph.three
import graph.horizontal.source
import Mathlib.Algebra.Order.Ring.Pow
import graph.vertical.initial.mp_defect
import graph.finite.partition.opened_kernel
import graph.offdiag.schur.root.h2_angular_receiver
import graph.seeded_quartic_row_map_count
import graph.two.matching
import graph.stationary.source_singleton
import graph.stationary.source_singleton_circle_kernel
import graph.stationary.source_terminal_singleton_labels
import graph.finite.quotient.singleton_sector_counts
import graph.multi.walk.clean.ends
import graph.offdiag.schur.clean.partner_transport
import graph.multi.walk.selected.one_walk
import graph.multi.walk.selected.two_walk
import graph.stationary.open_clean
import graph.stationary.open_clean_row_fibers
import Mathlib.Data.Fintype.CardEmbedding
import graph.offdiag.schur.two.walk
import graph.offdiag.schur.two.walk_clean
import graph.stationary.two_walk_clean_row_fibers
import graph.offdiag.schur.open.clean_pendant_mate
import graph.finite.open.adjacent_boundary
import graph.offdiag.schur.gram.chronological_exit
import graph.finite.marked_gap_orientation_fibers
import graph.finite.row_slot_substitution_no_return
import graph.finite.involution
import graph.offdiag.schur.open.clean_row_fibers
import graph.stationary.open_clean_no_leading_iff
import graph.offdiag.schur.singleton.forest_signed_sum
import graph.offdiag.schur.leading
import graph.vertical.root.pair.free.interval_local_pattern
import graph.stationary.source_singleton_no_leading
import graph.stationary.source_native_forest_family
import graph.stationary.source_maximal_forest_gap_arrays
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.native.leading_label_weights
import graph.finite.native
import graph.finite.singleton_forest_transform
import graph.offdiag.schur.singleton.row_exclusion
import graph.offdiag.schur.two.walk_clean_edge_partition
import graph.offdiag.gram.core.path
import graph.stationary.two_walk_clean
import graph.offdiag.gram.core.path_finite_weight
import graph.multi.walk.clean.full_signed_family
import graph.offdiag.gram.two.trace_flat_clean_numeric

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean
open InitialWrapHermite HorizontalSpaceSupport MultiWalkSource
open MultiWalkSource.RawCleanUnitState
open Stationary (setLength)
open TwoWalk (setLengths)
variable {I : Type} [Fintype I] {N d m : ℕ}

section SignedMass
variable (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀j,ProperHorizontalShape (τ j))

noncomputable def orientedUnitMass (d m : ℕ) : ℝ :=
  (m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4

end SignedMass

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean
