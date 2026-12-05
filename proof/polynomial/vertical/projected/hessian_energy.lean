import proof.polynomial.vertical.single
import graph.vertical.initial.derivative.divergence
import proof.vertical.long_single_initial_used_source_moment
import proof.vertical.long_single_normal
import proof.vertical.long_single_defect_moment
import proof.polynomial.vertical.derivative
import graph.vertical.signed_normal_occupied_high_moment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module
import proof.lift.pattern_expansion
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
import proof.shape.iso
import proof.lift.pattern_wrap
import proof.lift.pattern_order
import proof.shape.surgery
import proof.geometric.word_traversal
import proof.wrap_traversal
import proof.lift.pattern_traversal
import proof.boundary_parity
import proof.horizontal_source
import graph.offdiag.graph_terminal_decay
import proof.family_events
import proof.geometric.word_combination
import proof.framed_family
import proof.jacobi_kernel_events
import graph.vertical.tail_variance
import graph.vertical.finite.forcing_eventual
import graph.vertical.physical.feature_moments
import graph.vertical.receiver_leave_one_row
import graph.vertical.fresh.split_coefficient_measurable
import graph.offdiag.schur.inverse.polynomial
import proof.offdiag_jacobi_series
import graph.vertical.full.fresh
import proof.vertical.long_single_created
import graph.vertical.newest_root_derivative
import graph.vertical.finite.coefficient_initial
import proof.vertical.long_double_decomposition
import proof.vertical.long_single_initial_root_moment
import graph.vertical.fresh.boundary_unrestricted_response
import proof.polynomial.angular
import graph.polynomial.vertical.recurrent_normal

/-!
# Hessian energy

This module collects the following parts, each in its own section:

- `creation`: Mixed contractions of the signed single-coordinate creation
- `fresh`: The normalized Hessian as a genuinely fresh quadratic measurement
- `hessian_energy`: Squared energy of the pure annihilation branch on the signed exclusive source
-/

/-! ## `creation` -/

section

/-! # Mixed contractions of the signed single-coordinate creation

The two- and four-creation sectors have different Hermite degrees. Their
orthogonality lets the mixed contraction use the energy of their signed sum.
-/

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open GaussianPolynomialEnergy GaussianGraphEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  VerticalLongNormalOccupied DoubleHitMoments SingleHitMoments DoubleHit UsedBoundaryMoments

variable {d m : ℕ}

noncomputable def mixedCoordinates (K : PolyMat (Fin m × Fin d) d) : Fin m → SamplePoly d m :=
  initialDerivativeCoordinatesPolynomial (fun ij => K ij.1 ij.2)

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `fresh` -/

section

/-! # The normalized Hessian as a genuinely fresh quadratic measurement -/
open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening FreshQuadraticGate
  VerticalLongFiniteCoefficients VerticalTailVariance HorizontalSpaceSupport
variable {d n m : ℕ}

/-- Delete exactly the measured row before evaluating the same signed matrix.
At variance 1/d, its unconditional second moment is 2/d² times the passive
Frobenius energy. -/
theorem deleted_quadratic_energy
    (Y : (Fin n → Fin d → ℝ) → Mat d) (hY : Measurable Y) (hs : ∀v,(Y v).IsSymm)
    (ht : ∀v,(Y v).trace=0) (r : Fin (n+1))
    (hi : Integrable (fun v => (freshQuadratic Y r v)^2) (gaussianSample d (n+1))) :
    (∫v,(freshQuadratic Y r v)^2 ∂gaussianSample d (n+1)) =
      (2/(d:ℝ)^2)*(∫t,frobInner (Y t) (Y t) ∂gaussianSample d n) := by
  let f := fun v => (freshQuadratic Y r v)^2
  have hf : Measurable f := (measurable_freshQuadratic Y hY r).pow_const 2
  have hmp := ProductVariance.insertNth_measurePreserving (μ:=gaussianPoint d) r
  have hi' := hmp.integrable_comp_of_integrable hi
  have h := integral_map (μ := (gaussianPoint d).prod (gaussianSample d n))
    hmp.measurable.aemeasurable hf.aestronglyMeasurable
  change MeasurePreserving _ ((gaussianPoint d).prod (gaussianSample d n)) (gaussianSample d (n+1)) at hmp
  rw [hmp.map_eq] at h
  change (∫v,f v ∂gaussianSample d (n+1))=_
  change Integrable (fun p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) => f (r.insertNth p.1 p.2)) ((gaussianPoint d).prod (gaussianSample d n)) at hi'
  rw [h,integral_prod_symm _ hi']
  change (∫t,∫z,(freshQuadratic Y r (r.insertNth z t))^2 ∂gaussianPoint d ∂gaussianSample d n)=_
  simp_rw [freshQuadratic_insertNth,integral_gaussianPoint_quadratic_sq _ (hs _),ht,zero_pow (by decide : 2≠0),add_zero,
    show ∀ x : ℝ,2*x/(d:ℝ)^2=(2/(d:ℝ)^2)*x by intro x;ring,integral_const_mul]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `hessian_energy` -/

section

/-! # Squared energy of the pure annihilation branch on the signed exclusive source -/

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP
  VerticalLongNormalOccupied FreshBoundaryCovariance VerticalLongFiniteCoefficients VerticalTailVariance
  HorizontalSpaceSupport
variable {d m n : ℕ}

private theorem stem_succ_right (τ : FramedShape) (j : ℕ) :
    FramedShape.stem (j+1) τ=FramedShape.stem j τ.wrap := by
  induction j with
  | zero => rfl
  | succ j ih => change (FramedShape.stem (j+1) τ).wrap=(FramedShape.stem j τ.wrap).wrap;rw [ih]

theorem stem_eq_frame (j : ℕ) (τ : FramedShape) : frameOf (boundarySourceDepth j) τ=FramedShape.stem j τ := by
  cases j with
  | zero => rfl
  | succ j => exact (stem_succ_right τ j).symm

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
