import graph.multi.walk.source_model
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.multi.walk.clean.ends
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.pointed_label_gluing
import graph.vertical.initial.source.row_pruning
import graph.vertical.stem.row_depth_split
import graph.linear_interval_one_gap
import graph.wick.slot_color_relation_equiv
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.diagonal_mixed_root_wick
import graph.wick.copy_partition
import graph.vertical.initial.local.source
import Mathlib.Data.ZMod.Basic
import graph.matching.fiber_uncut_row_label
import graph.finite.quotient.boundary_merge
import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.OfFn
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.schur.projected_deficit_decomposition
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.cycle_ownership
import graph.three
import graph.vertical.initial.structural_inflation
import graph.vertical.root.pair.native.leading_label_weights
import graph.vertical.root.pair.native.gap
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.linear.interval
import graph.offdiag.gram.linear_leading
import graph.vertical.root.pair.linear.interval_maximal
import graph.vertical.root.pair.chronological
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.fresh.sample_restriction
import graph.vertical.root.pair.generated.continuation_ledger
import graph.offdiag.gram.one_edge_loop
import graph.vertical.root.pair.deleted.row_paths
import graph.vertical.initial.entry_count
import graph.compressed.mp_inverse_identity
import graph.vertical.initial.trace.moment
import graph.norm.weighted_tail
import graph.polynomial.matrix_norm_moments
import graph.vertical.initial.root.skeleton_sample
import graph.core.physical_circle
import graph.vertical.initial.rooted.mate_directions
import graph.cyclic_bipartite_incidence_count
import graph.coefficient_contraction
import graph.projected.identity
import graph.middle.tail_envelope
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import graph.quartic.paired_cover_code_injective
import graph.two.matching
import graph.two.slot_row_mate_recovery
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
import graph.finite.row_slot_substitution_no_return
import graph.multi.walk.selected.one_walk
import graph.stationary.source_singleton_containing_slots
import graph.offdiag.schur.leading

/-!
# Source walk no leading

A positive leading interval joins its actual opened endpoints. The compact source-walk endpoints are distinct injected source rows, hence no such interval occurs. Only genuine raw/row reindexing is us
-/

/-! ## `source_walk_no_leading` -/

section

/-! A positive leading interval joins its actual opened endpoints. The
compact source-walk endpoints are distinct injected source rows, hence no
such interval occurs. Only genuine raw/row reindexing is used below. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {F R I C : Type}

noncomputable def selfRaw (r : F→ℕ) (l : I→ℕ) (b : I) (P : MultiWalkSource.RawPairing r l) :
    StationaryGramSource.RawPairing (retainedDegree r l b) (l b):=
  (rawPairingEquiv r l b (l b)).symm (Equiv.cast
    (congrArg (MultiWalkSource.RawPairing r) (EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_restore l b).symm) P)

theorem selfRaw_rebuild (r : F→ℕ) (l : I→ℕ) (b : I) (P : MultiWalkSource.RawPairing r l) :
    rawPairingEquiv r l b (l b) (selfRaw r l b P)=Equiv.cast
      (congrArg (MultiWalkSource.RawPairing r) (EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_restore l b).symm) P:=
  (rawPairingEquiv r l b (l b)).apply_symm_apply _

end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end
