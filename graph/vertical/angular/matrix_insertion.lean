import graph.vertical.original_source_ibp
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
import graph.vertical.gaussian.gradient_smoothing

/-!
# Matrix insertion

This module collects the following parts, each in its own section:

- `gram_identity`
- `ibp`
- `matrix_insertion`
-/

/-! ## `gram_identity` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram GramRankOne

variable {d m : ℕ}

noncomputable def squareCoordinatePolynomial (r : Fin m) (a : Fin d) :
    MvPolynomial (Fin m × Fin d) ℝ := MvPolynomial.X (r,a)^2

noncomputable def innerProductPolynomial (r s : Fin m) :
    MvPolynomial (Fin m × Fin d) ℝ :=
  ∑c : Fin d,MvPolynomial.X (r,c)*MvPolynomial.X (s,c)

noncomputable def diagonalGramPolynomial (r s : Fin m) :
    MvPolynomial (Fin m × Fin d) ℝ :=
  ∑c : Fin d,squareCoordinatePolynomial r c*squareCoordinatePolynomial s c

theorem offdiagGramPolynomial_eq_inner_sq_sub_diagonal (r s : Fin m) :
    offdiagGramPolynomial d m r s=
      innerProductPolynomial r s^2-diagonalGramPolynomial r s := by
  have htotal : innerProductPolynomial r s^2=
      ∑a : Fin d,∑b : Fin d,
        MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*
          MvPolynomial.X (s,a)*MvPolynomial.X (s,b) := by
    simp only [innerProductPolynomial,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [htotal]
  apply eq_sub_iff_add_eq.mpr
  rw [offdiagGramPolynomial,diagonalGramPolynomial,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hdg : squareCoordinatePolynomial r a*squareCoordinatePolynomial s a=
      ∑b : Fin d,if a=b then
        MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*
          MvPolynomial.X (s,a)*MvPolynomial.X (s,b) else 0 := by
    simp [squareCoordinatePolynomial,pow_two]
    ring
  rw [hdg,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> ring

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
