import graph.multi.walk.stopped_clean_row_charge
import graph.multi.walk.clean.length_profile
import graph.multi.walk.clean.full_signed_family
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
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.linear.interval
import graph.offdiag.gram.linear_leading
import graph.vertical.root.pair.linear.interval_maximal
import graph.vertical.root.pair.chronological
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.pointed_label_gluing
import graph.wick.copy_partition
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.fresh.sample_restriction
import graph.offdiag.gram.one_edge_loop
import graph.vertical.root.pair.deleted.row_paths
import graph.vertical.root.pair.native.leading_label_weights
import graph.vertical.root.pair.native.gap
import graph.finite.exceptional_count
import graph.multi.walk.source_model
import graph.multi.walk.clean.ends
import graph.vertical.stem.row_depth_split
import graph.vertical.initial.entry_count
import graph.compressed.mp_inverse_identity
import graph.vertical.initial.trace.moment
import graph.norm.weighted_tail
import graph.polynomial.matrix_norm_moments
import graph.vertical.initial.structural_inflation
import graph.vertical.initial.root.skeleton_sample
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
import graph.quartic.paired_cover_code_injective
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
import graph.finite.row_slot_substitution_no_return
import graph.vertical.root.pair.single.edge_mate_exclusion
import graph.finite.native
import graph.finite.singleton_forest_transform
import graph.mp.series_coefficient_support
import graph.finite.allocation_composition_count

/-!
# Terminal size bound

This module collects the following parts, each in its own section:

- `strand_start_code`: The least ORIGINAL edge of each actual clean strand is recovered from one genuine walk start, dirty predecessor, or stopped clean-clean adjacency. The code is constructed from the raw diagram, with no
- `terminal_size_bound`: Genuine maximal-strand counting from the original least-edge code. The complete actual terminal is bounded by dirty cells, original walk boundaries and physical row continuation. No terminal-size prem
-/

/-! ## `strand_start_code` -/

section

/-! The least ORIGINAL edge of each actual clean strand is recovered from
one genuine walk start, dirty predecessor, or stopped clean-clean adjacency.
The code is constructed from the raw diagram, with no component-count premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
variable {F R I : Type} [Fintype R] [Fintype I]
section Code
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
noncomputable local instance unique_multi_walk_clean_strand_start_code_1  : Fintype (CleanEdge r l P):=Fintype.ofFinite _

noncomputable def cleanStrandFirstEdge (q : CleanStrandClass r α l P) : CleanEdge r l P:=
  (AdjacentComponent.lowerVertex (CleanStrandStep r α l P) (cleanStrandPosition r l P) q.out).val

theorem cleanStrandFirstEdge_class (q : CleanStrandClass r α l P) :
    Quotient.mk (cleanStrandSetoid r α l P) (cleanStrandFirstEdge r α l P q)=q := by
  have hp:=(AdjacentComponent.lowerVertex (CleanStrandStep r α l P)
    (cleanStrandPosition r l P) q.out).property
  exact (Quotient.sound hp).symm.trans (Quotient.out_eq q)

theorem cleanStrandFirstEdge_min (q : CleanStrandClass r α l P)
    (a : CleanEdge r l P) (ha : Quotient.mk (cleanStrandSetoid r α l P) a=q) :
    (cleanStrandFirstEdge r α l P q).val.2.val≤ a.val.2.val := by
  have hr : (cleanStrandSetoid r α l P).r q.out a:=
    Quotient.exact ((Quotient.out_eq q).trans ha.symm)
  exact AdjacentComponent.lowerPosition_le (CleanStrandStep r α l P)
    (cleanStrandPosition r l P) q.out ⟨a,hr⟩

theorem cleanStrandFirstEdge_injective : Function.Injective (cleanStrandFirstEdge r α l P) := by
  intro q s h
  exact (cleanStrandFirstEdge_class r α l P q).symm.trans
    ((congrArg (Quotient.mk (cleanStrandSetoid r α l P)) h).trans
      (cleanStrandFirstEdge_class r α l P s))

omit [Fintype I] in
private theorem edge_ext_copy_index {a b : Edge l} (hc : a.1=b.1)
    (hp : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨i,e⟩
  rcases b with ⟨j,f⟩
  change i=j at hc
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hp)

noncomputable def originalPredecessor (a : Edge l) (_ha : a.2.val≠0) : Edge l:=
  ⟨a.1,⟨a.2.val-1,by have hi:=a.2.isLt;omega⟩⟩

omit [Fintype I] in
theorem originalPredecessor_neighbor (a : Edge l) (ha : a.2.val≠0) :
    gramChronologicalNeighbor l (originalPredecessor l a ha) 1=some a := by
  let b:=originalPredecessor l a ha
  have hp : b.2.val+1=a.2.val:=by change a.2.val-1+1=a.2.val;omega
  have hlt : b.2.val+1< l b.1:=by rw [hp];exact a.2.isLt
  simp only [gramChronologicalNeighbor,show (1 : Fin 2)≠0 by decide,ite_false]
  split_ifs with h
  · apply congrArg some
    apply edge_ext_copy_index l
    · rfl
    · exact hp
  · exact (h hlt).elim

theorem cleanStrandFirstEdge_predecessor_stopped (q : CleanStrandClass r α l P)
    (h0 : (cleanStrandFirstEdge r α l P q).val.2.val≠0)
    (hp : ∃b,CleanPartner r l P (originalPredecessor l (cleanStrandFirstEdge r α l P q).val h0) b) :
    ¬CleanStrandStep r α l P
      ⟨originalPredecessor l (cleanStrandFirstEdge r α l P q).val h0,hp⟩
      (cleanStrandFirstEdge r α l P q) := by
  intro hs
  let a : CleanEdge r l P:=⟨originalPredecessor l (cleanStrandFirstEdge r α l P q).val h0,hp⟩
  have hq : Quotient.mk (cleanStrandSetoid r α l P) a=q:=
    (Quotient.sound (Relation.EqvGen.rel _ _ hs)).trans (cleanStrandFirstEdge_class r α l P q)
  have hm:=cleanStrandFirstEdge_min r α l P q a hq
  change (cleanStrandFirstEdge r α l P q).val.2.val≤
    (cleanStrandFirstEdge r α l P q).val.2.val-1 at hm
  omega

abbrev CleanStrandStartCode:=I⊕(DirtyEdge r l P⊕ForwardStoppedClean r α l P)

noncomputable def cleanStrandStartCode (q : CleanStrandClass r α l P) : CleanStrandStartCode r α l P:=
  let a:=cleanStrandFirstEdge r α l P q
  if h0 : a.val.2.val=0 then Sum.inl a.val.1 else
    let b:=originalPredecessor l a.val h0
    if hp : ∃c,CleanPartner r l P b c then
      Sum.inr (Sum.inr ⟨⟨b,hp⟩,⟨a,originalPredecessor_neighbor l a.val h0,
        cleanStrandFirstEdge_predecessor_stopped r α l P q h0 hp⟩⟩)
    else Sum.inr (Sum.inl ⟨b,hp⟩)

def cleanStartCodeCoordinates : CleanStrandStartCode r α l P→ I×ℕ
  | .inl b=>(b,0)
  | .inr (.inl b)=>(b.val.1,b.val.2.val+1)
  | .inr (.inr b)=>(b.val.val.1,b.val.val.2.val+1)

theorem cleanStrandStartCode_coordinates (q : CleanStrandClass r α l P) :
    ((cleanStrandFirstEdge r α l P q).val.1,(cleanStrandFirstEdge r α l P q).val.2.val)=
      cleanStartCodeCoordinates r α l P (cleanStrandStartCode r α l P q) := by
  unfold cleanStrandStartCode
  dsimp only
  split_ifs with h0 hp
  · exact Prod.ext rfl h0
  · apply Prod.ext
    · rfl
    · change (cleanStrandFirstEdge r α l P q).val.2.val=
        (cleanStrandFirstEdge r α l P q).val.2.val-1+1
      omega
  · apply Prod.ext
    · rfl
    · change (cleanStrandFirstEdge r α l P q).val.2.val=
        (cleanStrandFirstEdge r α l P q).val.2.val-1+1
      omega

theorem cleanStrandStartCode_injective : Function.Injective (cleanStrandStartCode r α l P) := by
  intro q s hs
  have hq:=cleanStrandStartCode_coordinates r α l P q
  have ht:=cleanStrandStartCode_coordinates r α l P s
  have he : ((cleanStrandFirstEdge r α l P q).val.1,(cleanStrandFirstEdge r α l P q).val.2.val)=
      ((cleanStrandFirstEdge r α l P s).val.1,(cleanStrandFirstEdge r α l P s).val.2.val):=
    hq.trans ((congrArg (cleanStartCodeCoordinates r α l P) hs).trans ht.symm)
  apply cleanStrandFirstEdge_injective r α l P
  apply Subtype.ext
  exact edge_ext_copy_index l (congrArg Prod.fst he) (congrArg Prod.snd he)

end Code
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `terminal_size_bound` -/

section

/-! Genuine maximal-strand counting from the original least-edge code.
The complete actual terminal is bounded by dirty cells, original walk
boundaries and physical row continuation. No terminal-size premise or
independent source-label family is introduced. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]

theorem cleanStrandClass_card_le_dirty_row_charge (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (hrows : NoSingletonRows r α l P) :
    Nat.card (CleanStrandClass r α l P)≤ Fintype.card I+Nat.card (DirtyEdge r l P)+
      3*quotientContinuationCost (rowSetoid r α l P) := by
  have hb:=Nat.card_le_card_of_injective (cleanStrandStartCode r α l P)
    (cleanStrandStartCode_injective r α l P)
  simp only [CleanStrandStartCode,Nat.card_sum] at hb
  have hi : Nat.card I=Fintype.card I:=Nat.card_eq_fintype_card
  have hs:=forwardStoppedClean_card_le r α l P hrows
  omega

theorem two_mul_cleanRunLabels_le_dirty_row_charge (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (hrows : NoSingletonRows r α l P)
    {N : ℕ} (E : CleanRunLabels r α l P N) :
    2*N≤ Fintype.card I+Nat.card (DirtyEdge r l P)+
      3*quotientContinuationCost (rowSetoid r α l P) := by
  have h:=cleanStrandClass_card_le_dirty_row_charge r α l P hrows
  have hc : Nat.card (CleanStrandClass r α l P)=2*N:=
    (Nat.card_congr E.val).trans (by simp only [Nat.card_prod,Nat.card_fin];omega)
  rw [hc] at h
  exact h

namespace RawCleanUnitState
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem no_units_total_le_dirty_row_charge (X : RawCleanUnitState r α N)
    (hz : ∀i,X.units i=0) :
    (∑b,X.length b)≤2*Nat.card (DirtyEdge r X.length X.raw)+Fintype.card I+
      3*quotientContinuationCost (rowSetoid r α X.length X.raw) := by
  have ht:=original_total_length_eq_dirty_base_units r α X.length X.raw X.labels
  have hu (i : Fin N) : cleanRunUnits r α X.length X.raw X.labels i=0:=hz i
  simp only [hu,Finset.sum_const_zero,Nat.mul_zero,Nat.add_zero] at ht
  have hn:=two_mul_cleanRunLabels_le_dirty_row_charge r α X.length X.raw X.rows X.labels
  omega

end RawCleanUnitState
end EllipsoidFitting.Graph.MultiWalkSource

end
