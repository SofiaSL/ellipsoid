import graph.vertical.root.pair.full_no_leading_domain
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.diagonal_mixed_root_wick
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
import graph.cycle_ownership
import graph.three
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.vertical.stem.row_depth_split
import graph.vertical.initial.structural_inflation
import graph.vertical.root.pair.native.leading_label_weights
import graph.vertical.root.pair.native.gap
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.linear.interval
import graph.offdiag.gram.linear_leading
import graph.vertical.root.pair.linear.interval_maximal
import graph.vertical.root.pair.chronological
import graph.pointed_label_gluing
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
import graph.linear_interval_one_gap
import graph.coefficient_contraction
import graph.projected.identity
import graph.middle.tail_envelope
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import graph.quartic.paired_cover_code_injective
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
import graph.vertical.root.pair.fixed.source_walk_no_leading
import graph.multi.walk.selected.one_walk
import graph.stationary.source
import graph.stationary.source_leading
import graph.multi.walk.gap_no_leading
import graph.multi.walk.open.clean_extrema
import graph.stationary.open_clean_no_leading_iff
import graph.multi.walk.open.other_no_leading
import graph.multi.walk.two.walk_other_no_leading
import graph.multi.walk.selected.two_walk
import graph.stationary.two_walk_clean
import graph.multi.walk.two.walk_clean
import graph.stationary.open_clean
import graph.multi.walk.open.clean_slot_rows
import graph.multi.walk.clean.stopped_last
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.List.Forall2
import Mathlib.Order.Setoid.Basic
import graph.multi.walk.clean.unit_equiv
import graph.multi.walk.clean.hit_index
import graph.multi.walk.clean.full_signed_family
import graph.finite.quotient.singleton_sector_counts
import graph.finite.marked_gap_orientation_fibers

/-!
# Terminal source resources

Every actual walk, selected or retained, preserves its exact leading condition under a genuine clean primitive. Structural properness is derived on the actual OPEN domain; no State field or leading or
-/

/-! ## `no_leading_primitives` -/

section

/-! Every actual walk, selected or retained, preserves its exact leading
condition under a genuine clean primitive. Structural properness is
derived on the actual OPEN domain; no State field or leading oracle is added. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {F I : Type} [Fintype I] {n k : ℕ}

omit [Fintype I] in
theorem clean_allNoLeading_iff (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree r L b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree r L b c) e f side P) :
    MultiWalkSource.AllNoLeading r (setLengths L b c (n+1) (k+1))
      (rawPairingEquiv r L b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree r L b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) ↔
      MultiWalkSource.AllNoLeading r (setLengths L b c n k) (rawPairingEquiv r L b c hbc n k P) := by
  let p:=StationaryTwoWalkSource.endpointIndex e (side 0)
  let q:=StationaryTwoWalkSource.endpointIndex f (side 1)
  let Q:=rawPairingEquiv r L b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert (retainedDegree r L b c) p q side π P)
  let R:=rawPairingEquiv r L b c hbc n k P
  have heach (j : I) : MultiWalkSource.NoLeadingWalk r (setLengths L b c (n+1) (k+1)) Q j ↔
      MultiWalkSource.NoLeadingWalk r (setLengths L b c n k) R j := by
    by_cases hjb : j=b
    · subst j
      exact clean_left_noLeadingWalk_iff r L b c hbc e f side π P hP
    · by_cases hjc : j=c
      · subst j
        exact clean_right_noLeadingWalk_iff r L b c hbc e f side π P hP
      · simpa only [rawInsert,R,Equiv.symm_apply_apply] using
          (clean_other_noLeadingWalk_iff r L b c hbc p q j hjb hjc side π R)
  constructor
  · intro h j
    exact (heach j).mp (h j)
  · intro h j
    exact (heach j).mpr (h j)
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end
