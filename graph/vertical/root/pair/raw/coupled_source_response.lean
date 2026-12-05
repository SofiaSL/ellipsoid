import graph.vertical.root.pair.native.leading_label_weights
import graph.vertical.root.pair.native.gap
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.linear.interval
import graph.offdiag.gram.linear_leading
import graph.vertical.root.pair.linear.interval_maximal
import graph.vertical.root.pair.chronological
import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.pointed_label_gluing
import graph.wick.copy_partition
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.fresh.sample_restriction
import graph.vertical.root.pair.generated.continuation_ledger
import graph.offdiag.gram.one_edge_loop
import graph.vertical.root.pair.deleted.row_paths
import graph.vertical.stem.row_depth_split
import graph.vertical.initial.entry_count
import graph.compressed.mp_inverse_identity
import graph.vertical.initial.trace.moment
import graph.norm.weighted_tail
import graph.polynomial.matrix_norm_moments
import graph.vertical.initial.structural_inflation
import graph.vertical.initial.root.skeleton_sample
import graph.vertical.initial.source.row_pruning
import graph.vertical.initial.local.source
import graph.core.physical_circle
import graph.vertical.initial.rooted.mate_directions
import graph.cyclic_bipartite_incidence_count
import graph.finite.quotient.boundary_merge
import graph.linear_interval_one_gap
import graph.coefficient_contraction
import graph.projected.identity
import graph.middle.tail_envelope
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import graph.three
import graph.matching.fiber_uncut_row_label
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.diagonal_mixed_root_wick
import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.OfFn
import graph.vertical.root.pair.free.interval_chronology
import graph.quartic.paired_cover_code_injective
import graph.finite.exceptional_count
import graph.multi.walk.source_model
import graph.multi.walk.clean.ends
import graph.vertical.root.pair.reduced_continuation_charge
import graph.offdiag.gram.pattern_eq_segment_metadata
import graph.finite.uniform_coordinate_restriction
import Mathlib.GroupTheory.Perm.ViaEmbedding
import graph.stationary.source_singleton_circle_kernel
import graph.vertical.root.pair.free.squeeze_primitive_mass
import graph.offdiag.schur.stationary.source
import graph.stationary.source_singleton
import graph.stationary.source_leading
import graph.stationary.source
import graph.stationary.source_singleton_no_leading
import graph.stationary.source_terminal_singleton_labels
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.offdiag.schur.projected_deficit_decomposition
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.cycle_ownership
import graph.offdiag.schur.root.h2_angular_receiver
import graph.two.slot_row_mate_recovery
import graph.finite.incidence
import graph.wick.matching_edge_chart
import graph.horizontal.source
import Mathlib.Algebra.Order.Ring.Pow
import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.vertical.initial.mp_defect
import graph.finite.partition.opened_kernel
import graph.two.matching
import graph.vertical.root.pair.free.interval_local_pattern
import graph.seeded_quartic_row_map_count
import graph.stationary.one_walk_clean_raw
import graph.offdiag.schur.leading
import graph.vertical.root.pair.clean.terminal_source_resources
import graph.wick.slot_color_relation_equiv
import graph.alternating.matching_sharp_profile_count
import graph.alternating.matching
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic
import graph.exact_horizontal_chain_labels
import graph.alternating.matching_slot_frontier
import Mathlib.Basic.Finite.Sigma
import graph.multi.walk.clean.edge_cast_algebra
import graph.vertical.root.pair.fixed.source_walk_no_leading
import graph.multi.walk.selected.two_walk
import graph.stationary.two_walk_clean
import graph.multi.walk.two.walk_clean
import graph.multi.walk.selected.one_walk
import graph.multi.walk.gap_no_leading
import graph.multi.walk.open.clean_extrema
import graph.stationary.open_clean_no_leading_iff
import graph.stationary.open_clean
import graph.multi.walk.open.clean_slot_rows
import graph.multi.walk.clean.stopped_last
import Mathlib.Data.List.Forall2
import Mathlib.Order.Setoid.Basic
import graph.multi.walk.clean.unit_equiv
import graph.multi.walk.clean.hit_index
import graph.multi.walk.clean.full_signed_family
import graph.finite.row_slot_substitution_no_return
import graph.vertical.root.pair.single.edge_mate_exclusion
import graph.finite.native
import graph.finite.singleton_forest_transform
import graph.mp.series_coefficient_support
import graph.finite.allocation_composition_count
import graph.horizontal.mp_signed_graph_telescope
import graph.multi.walk.clean.distinct_unit_equiv
import graph.multi.walk.two.walk_clean_end_guards
import graph.finite.strip
import graph.finite.clean_endpoint_recovery
import graph.finite.quotient.singleton_sector_counts
import graph.finite.marked_gap_orientation_fibers
import graph.multi.walk.clean.terminal_size_bound
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Nat.Choose.Bounds
import graph.multi.walk.stopped_clean_row_charge
import graph.offdiag.schur.tensor_bessel_norm

/-! The actual triangular raw primitive response of the root-pair source.
Every signed source depth and both original endpoint multiplier levels are
retained in one exact clean-stream moment at the original source. -/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInverse

theorem mpOrthogonal_natDegree_le (γ : ℝ) (n : ℕ) : (mpOrthogonal γ n).natDegree ≤ n := by
  have hx : (X - C (1 + γ) : ℝ[X]).natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (by simp)
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [mpOrthogonal_one] using hx
  | more n ih ih1 =>
    rw [mpOrthogonal_add_two]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_mul_le.trans (Nat.add_le_add hx ih1)).trans (by omega)
    · exact (natDegree_mul_le.trans (Nat.add_le_add (show (C γ : ℝ[X]).natDegree ≤ 0 by simp) ih)).trans (by omega)

end EllipsoidFitting.Graph.MPInverse
