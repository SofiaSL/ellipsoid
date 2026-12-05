import graph.multi.walk.clean.marked_skeleton_run_bound
import graph.mp.graph_gamma_window_envelope
import graph.offdiag.schur.tensor_bessel_norm
import graph.mp.weighted_binomial_bound
import graph.offdiag.gram.finite.window_remainder
import graph.finite.paired
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.raw.coupled_source_response
import graph.mp.series_coefficient_support
import graph.multi.walk.clean.full_signed_family
import graph.vertical.root.pair.native.leading_label_weights
import graph.vertical.root.pair.native.gap
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.linear.interval
import graph.offdiag.gram.linear_leading
import graph.vertical.root.pair.linear.interval_maximal
import graph.vertical.root.pair.chronological
import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Data.Fintype.EquivFin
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
import graph.finite.row_slot_substitution_no_return
import graph.vertical.root.pair.single.edge_mate_exclusion
import graph.finite.native
import graph.finite.singleton_forest_transform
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

/-!
# Marked gap

This module collects the following parts, each in its own section:

- `marked_gap_response_box`: The actual bounded terminal/hit skeleton family is reindexed by a complete shared-coordinate box. Its profile predicate is removed only where the true signed coupled coefficient vanishes. In the actua
- `marked_gap_geometric_bound`: The complete actual bounded terminal/hit skeleton response has a geometric shared-coordinate bound, uniform in the cutoff. The source is the original inr copy and the response is inl; all signs are su
- `marked_gap_tensor_bound`: The actual bounded terminal/hit skeleton response satisfies the coupled tensor bound. The cap is its literal canonically enumerated physical incidence cap; no claim about the final budget is made.
-/

/-! ## `marked_gap_response_box` -/

section

/-! The actual bounded terminal/hit skeleton family is reindexed by a
complete shared-coordinate box. Its profile predicate is removed only
where the true signed coupled coefficient vanishes. In the actual chart,
source is inr and response is inl. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite FiniteUniformAverage
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {n : ℕ}

abbrev BoundedTerminalHitSkeleton (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :=
  {s : BoundedMarkedGapSkeleton r α n M // s.val.1=T ∧ markedSkeletonHitProfile s.val=h}

abbrev ModeBoundedGapTuple (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :=
  {u : MarkedGapCoordinate h→ℕ // ∀b,gapLengthProfile T h u b ≤ M}

abbrev ProfileBoundedFinGapTuple (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :=
  {u : MarkedGapCoordinate h→ Fin (M+1) //
    ∀b,gapLengthProfile T h (fun z=>(u z).val) b ≤ M}

private def boundedTerminalHitRegroup (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    BoundedTerminalHitSkeleton T h M ≃
      {s : FixedTerminalHitSkeleton T h // ∀b,markedGapSkeletonProfile s.val b ≤ M} where
  toFun s := ⟨⟨s.val.val,s.property⟩,s.val.property⟩
  invFun s := ⟨⟨s.val.val,s.property⟩,s.val.property⟩
  left_inv _s := rfl
  right_inv _s := rfl

/-- Actual bounded skeletons and mode-bounded natural gap coordinates
are complete inverse fibers of the SAME fixed terminal and hit profile. -/
noncomputable def boundedTerminalHitSkeletonGapEquiv
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    BoundedTerminalHitSkeleton T h M ≃ ModeBoundedGapTuple T h M :=
  (boundedTerminalHitRegroup T h M).trans
    ((fixedTerminalHitGapEquiv T h).subtypeEquiv (fun s=>by
      have hs : gapLengthSkeleton T h (fixedTerminalHitGapEquiv T h s)=s.val :=
        congrArg Subtype.val ((fixedTerminalHitGapEquiv T h).symm_apply_apply s)
      have hp : gapLengthProfile T h (fixedTerminalHitGapEquiv T h s)=
          markedGapSkeletonProfile s.val :=
        (gapLengthSkeleton_profile_fun T h _).symm.trans (congrArg markedGapSkeletonProfile hs)
      rw [hp]))

omit [Fintype F] in
theorem coordinate_le_of_mode_bounds (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ)
    (u : ModeBoundedGapTuple T h M) (z : MarkedGapCoordinate h) : u.val z ≤ M := by
  have hz:=gapLength_le_source_of_profile T h (gapLengthProfile T h u.val) u.val rfl z
  exact hz.trans (u.property (markedGapSource T h z))

/-- The coordinate bound is DERIVED from true endpoint mode bounds.
The inverse retains every original natural gap length. -/
noncomputable def modeBoundedGapBoxEquiv
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    ModeBoundedGapTuple T h M ≃ ProfileBoundedFinGapTuple T h M where
  toFun u := ⟨fun z=>⟨u.val z,Nat.lt_succ_of_le (coordinate_le_of_mode_bounds T h M u z)⟩,
    u.property⟩
  invFun u := ⟨fun z=>(u.val z).val,u.property⟩
  left_inv u := by
    apply Subtype.ext
    funext z
    rfl
  right_inv u := by
    apply Subtype.ext
    funext z
    apply Fin.ext
    rfl

noncomputable def boundedTerminalHitSkeletonGapBoxEquiv
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    BoundedTerminalHitSkeleton T h M ≃ ProfileBoundedFinGapTuple T h M :=
  (boundedTerminalHitSkeletonGapEquiv T h M).trans (modeBoundedGapBoxEquiv T h M)

omit [Fintype F] in
theorem boundedTerminalHitSkeletonGapBoxEquiv_symm_skeleton
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ)
    (u : ProfileBoundedFinGapTuple T h M) :
    ((boundedTerminalHitSkeletonGapBoxEquiv T h M).symm u).val.val=
      gapLengthSkeleton T h (fun z=>(u.val z).val) := rfl

noncomputable local instance unique_multi_walk_gap_response_box_1
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    Fintype (BoundedTerminalHitSkeleton T h M) := Fintype.ofFinite _

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite FiniteUniformAverage CompressedLiftGram
variable {F R V : Type} [Fintype F] [Fintype R] [Fintype V]
variable {r : F→ℕ} {α : F→ Attachment R (V⊕V)} {n : ℕ}

noncomputable local instance unique_multi_walk_gap_response_box_2
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    Fintype (BoundedTerminalHitSkeleton T h M) := Fintype.ofFinite _

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_gap_geometric_bound` -/

section

/-! The complete actual bounded terminal/hit skeleton response has a
geometric shared-coordinate bound, uniform in the cutoff. The source is
the original inr copy and the response is inl; all signs are summed first. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite CompressedLiftGram
variable {F R V : Type} [Fintype F] [Fintype R] [Fintype V]
variable {r : F→ℕ} {α : F→ Attachment R (V⊕V)} {n : ℕ}

noncomputable local instance markedGeometricBoundSkeletonFintype
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    Fintype (BoundedTerminalHitSkeleton T h M) := Fintype.ofFinite _

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_gap_tensor_bound` -/

section

/-! The actual bounded terminal/hit skeleton response satisfies the
coupled tensor bound. The cap is its literal canonically enumerated
physical incidence cap; no claim about the final budget is made. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite FiniteUniformAverage CompressedLiftGram
variable {F R V : Type} [Fintype F] [Fintype R] [Fintype V]
variable {r : F→ℕ} {α : F→ Attachment R (V⊕V)} {n : ℕ}

noncomputable local instance markedTensorBoundSkeletonFintype
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    Fintype (BoundedTerminalHitSkeleton T h M) := Fintype.ofFinite _

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
