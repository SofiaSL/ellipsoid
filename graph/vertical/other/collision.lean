import graph.vertical.normal.occupied
import graph.vertical.normal.vector_moment_tools
import graph.vertical.tail_variance
import graph.vertical.finite.forcing_eventual
import graph.vertical.newest_root_derivative
import graph.vertical.fresh.boundary
import graph.offdiag.tracefree.diagonal
import graph.vertical.diagonal_mixed_root_wick
import graph.mp.marked_scalar_absorption
import graph.vertical.offdiag.witness
import graph.offdiag.schur.source.paired_root
import graph.offdiag.schur.leading
import graph.linear_interval_one_gap
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import graph.coefficient_contraction
import Mathlib.Data.Fintype.Pi
import graph.multi.walk.source_model
import graph.wick.copy_partition
import graph.vertical.initial.local.source
import graph.vertical.initial.source.row_pruning
import Mathlib.Data.ZMod.Basic
import graph.matching.fiber_uncut_row_label
import graph.finite.quotient.boundary_merge
import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.schur.projected_deficit_decomposition
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.two.slot_row_mate_recovery
import graph.finite.incidence
import graph.vertical.stem.row_depth_split
import graph.polynomial.matrix_norm_moments
import graph.projected.identity
import graph.middle.tail_envelope
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.finite.exceptional_count
import graph.offdiag.schur.singleton.forest_signed_sum
import graph.stationary.source_terminal_singleton_labels
import graph.stationary.source_singleton_circle_kernel
import graph.offdiag.schur.stationary.source
import graph.cycle_ownership
import graph.three
import graph.offdiag.schur.root.h2_angular_receiver
import graph.vertical.root.pair.generated.continuation_ledger
import graph.wick.matching_edge_chart
import graph.horizontal.source
import Mathlib.Algebra.Order.Ring.Pow
import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.finite.uniform_coordinate_restriction
import graph.vertical.initial.mp_defect
import graph.finite.partition.opened_kernel
import graph.two.matching
import graph.vertical.root.pair.free.interval_local_pattern
import graph.seeded_quartic_row_map_count
import graph.stationary.source_singleton
import graph.stationary.one_walk_clean_raw
import graph.stationary.source_singleton_no_leading
import graph.stationary.source_native_forest_family
import graph.stationary.source_maximal_forest_gap_arrays
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.native.leading_label_weights
import graph.finite.native
import graph.finite.singleton_forest_transform
import graph.offdiag.schur.singleton.row_exclusion
import graph.mp.series_coefficient_support
import graph.finite.allocation_composition_count
import graph.trace.free
import graph.centered.hermite_copy_moments
import graph.offdiag.schur.tracefree_lift_energy
import graph.horizontal.initial_collision_decomposition
import graph.offdiag.gram.finite.window_remainder
import graph.offdiag.schur.root.inverse
import graph.offdiag.schur.tensor_bessel_norm
import graph.multi.walk.clean.full_signed_family
import graph.multi.walk.clean.marked
import graph.offdiag.schur.source.clean_numeric_state
import graph.multi.walk.two.walk_clean_pendant_mate
import graph.multi.walk.open.raw_index_naturality
import graph.multi.walk.clean.distinct_raw_reassembly
import graph.finite.strip
import graph.offdiag.gram.two.trace_reduced_flat_residual_mass
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.vertical.initial.hermite_wick
import graph.finite.paired
import graph.mp.rescaled_root_coefficient_bessel
import graph.quartic.row_cycle_splice
import graph.offdiag.schur.original.root_receiver_alphabet
import graph.finite.quotient.singleton_sector_counts
import graph.multi.walk.clean.ends
import graph.offdiag.schur.clean.partner_transport
import graph.multi.walk.clean.terminal_size_bound
import graph.multi.walk.clean.open_writer_boundary
import graph.projected.identity_source_feedback_probability
import graph.offdiag.schur.original.source
import Mathlib.Data.Fintype.Perm
import graph.offdiag.gram.core.path
import graph.offdiag.schur.two.walk_clean
import graph.stationary.two_walk_clean

/-!
# Collision

This module collects the following parts, each in its own section:

- `collision_comparison_reduction`
- `collision_sector_split`
-/

/-! ## `collision_sector_split` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion CompressedLiftGram VerticalRepeatedRowSplit
  VerticalLongFiniteCoefficients MPForcedRecurrence FreshBoundaryPairContractions
  FreshBoundaryCovariance

variable {d m : ℕ}

noncomputable def sourceDerivativeInitial (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  boundaryInitialOf H (fun τ => offdiagLift v (sourceDerivativeWeight τ v))

noncomputable def sourceDerivativeInitialRawResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive (sourceDerivativeInitial H v) (fun _ => 0)) T

noncomputable def rootSingleCombinedForcing (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : ℕ → Mat d
  | 0 => -(∑τ ∈ H.support, H τ • rootSingleBoundaryCollision τ v)
  | r+1 => -(∑τ ∈ H.support, H τ •
      rootSingleBoundaryCollision (FramedShape.stem r τ.wrap) v)

noncomputable def rootSingleCombinedRawResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive 0 (rootSingleCombinedForcing H v)) T

noncomputable def otherFreshInitial (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  boundaryInitialOf H (fun τ => otherFreshCoordinateCollision τ v)

noncomputable def otherFreshForcing (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : ℕ → Mat d :=
  boundaryForcingOf H (fun τ => otherFreshCoordinateCollision τ v)

noncomputable def otherFreshRawResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive (otherFreshInitial H v) (otherFreshForcing H v)) T

theorem otherInitial_eq_derivative_boundary_fresh (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    otherInitial H v = sourceDerivativeInitial H v +
      boundaryPairInitial H v + otherFreshInitial H v := by
  simp only [otherInitial, initialOtherCollision, sourceDerivativeInitial,
    boundaryPairInitial, otherFreshInitial, boundaryInitialOf,
    smul_add, Finset.sum_add_distrib]
  abel

/-- The newest-root return cancels before the later forcing is split.
The root term here contains exactly the two selected single-Hermite marks. -/
theorem otherForcing_eq_single_boundary_fresh (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (n : ℕ) :
    otherForcing H v n = rootSingleCombinedForcing H v n +
      boundaryPairForcing H v n + otherFreshForcing H v n := by
  cases n <;>
    simp only [otherForcing, verticalOtherCollision_eq_single_and_fresh,
      rootSingleCombinedForcing, boundaryPairForcing, otherFreshForcing, boundaryForcingOf,
      smul_add, Finset.sum_add_distrib] <;> abel

/-- An exact four-sector decomposition of the actual remaining raw
response. Every sector has its original initial value and forcing profile. -/
theorem otherCollisionRawResponse_eq_four_sectors (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    otherCollisionRawResponse H v γ T = sourceDerivativeInitialRawResponse H v γ T +
      rootSingleCombinedRawResponse H v γ T + boundaryPairRawResponse H v γ T +
        otherFreshRawResponse H v γ T := by
  have hp (n : ℕ) : forcingPrimitive (otherInitial H v) (otherForcing H v) n =
      forcingPrimitive (sourceDerivativeInitial H v) (fun _ => 0) n +
        forcingPrimitive 0 (rootSingleCombinedForcing H v) n +
        forcingPrimitive (boundaryPairInitial H v) (boundaryPairForcing H v) n +
        forcingPrimitive (otherFreshInitial H v) (otherFreshForcing H v) n := by
    induction n with
    | zero =>
      simp only [forcingPrimitive_zero, add_zero]
      exact otherInitial_eq_derivative_boundary_fresh H v
    | succ n ih =>
      simp only [forcingPrimitive_succ, otherForcing_eq_single_boundary_fresh, ih]
      abel
  simp only [otherCollisionRawResponse, sourceDerivativeInitialRawResponse,
    rootSingleCombinedRawResponse, boundaryPairRawResponse, otherFreshRawResponse,
    rawPrimitiveConvolution, hp, map_add, smul_add, Finset.sum_add_distrib]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
