import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.diagonal_mixed_root_wick
import graph.vertical.initial.local.source
import graph.vertical.initial.source.row_pruning
import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import graph.vertical.root.pair.generated.continuation_ledger
import graph.vertical.root.pair.free.interval_chronology
import graph.matching.fiber_uncut_row_label
import graph.vertical.stem.row_depth_split
import graph.vertical.initial.entry_count
import graph.compressed.mp_inverse_identity
import graph.vertical.initial.trace.moment
import graph.norm.weighted_tail
import graph.polynomial.matrix_norm_moments
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.vertical.initial.structural_inflation
import graph.vertical.initial.root.skeleton_sample
import graph.core.physical_circle
import graph.vertical.initial.rooted.mate_directions
import graph.cyclic_bipartite_incidence_count
import graph.finite.quotient.boundary_merge
import graph.linear_interval_one_gap
import graph.coefficient_contraction
import graph.vertical.root.pair.chronological
import graph.pointed_label_gluing
import graph.wick.copy_partition
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.fresh.sample_restriction
import graph.offdiag.gram.one_edge_loop
import graph.vertical.root.pair.deleted.row_paths
import graph.projected.identity
import graph.middle.tail_envelope
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import graph.three
import graph.quartic.paired_cover_code_injective
import graph.offdiag.schur.projected_deficit_decomposition
import graph.vertical.root.pair.fixed.source_walk_no_leading
import graph.multi.walk.source_model
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.cycle_ownership
import graph.vertical.root.pair.native.leading_label_weights
import graph.vertical.root.pair.native.gap
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.linear.interval
import graph.offdiag.gram.linear_leading
import graph.vertical.root.pair.linear.interval_maximal
import graph.two.slot_row_mate_recovery
import graph.two.matching
import graph.multi.walk.clean.ends
import graph.wick.slot_color_relation_equiv
import graph.alternating.matching_sharp_profile_count
import graph.alternating.matching
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic
import graph.exact_horizontal_chain_labels
import graph.finite.partition.opened_kernel
import graph.finite.incidence
import graph.alternating.matching_slot_frontier
import Mathlib.Basic.Finite.Sigma
import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.selected.two_walk
import graph.stationary.two_walk_clean
import graph.multi.walk.two.walk_clean
import graph.multi.walk.clean.stopped_last
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.List.Forall2
import Mathlib.Order.Setoid.Basic
import graph.multi.walk.clean.hit_index
import graph.multi.walk.clean.full_signed_family
import graph.multi.walk.gap_no_leading
import graph.multi.walk.selected.one_walk
import graph.stationary.source
import graph.stationary.source_leading
import graph.multi.walk.open.clean_extrema
import graph.stationary.open_clean_no_leading_iff
import graph.stationary.open_clean
import graph.multi.walk.open.clean_slot_rows
import graph.multi.walk.clean.unit_equiv

/-!
# Full no leading domain

The full compact no-leading domain is exactly the original residual one. Source-walk intervals are excluded by actual protected source-row injection; they are never treated as independent free Gram in
-/

/-! ## `full_no_leading_domain` -/

section

/-! The full compact no-leading domain is exactly the original residual
one. Source-walk intervals are excluded by actual protected source-row
injection; they are never treated as independent free Gram intervals. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F I : Type}
noncomputable def AllNoLeading (r : F→ℕ) (l : I→ℕ) (P : RawPairing r l) : Prop:=
  ∀b : I,NoLeadingWalk r l P b

theorem allNoLeading_lengthCast_iff [Fintype I] (r : F→ℕ) {l k : I→ℕ}
    (h : l=k) (P : RawPairing r l) : AllNoLeading r k (rawLengthCast r h P)↔AllNoLeading r l P := by
  cases h
  rfl

end EllipsoidFitting.Graph.MultiWalkSource

end
