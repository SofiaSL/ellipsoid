import graph.offdiag.schur.two.walk_clean_edge_partition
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
import graph.multi.walk.source_model
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.schur.projected_deficit_decomposition
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.two.slot_row_mate_recovery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import graph.coefficient_contraction
import Mathlib.Data.Fintype.Pi
import graph.finite.incidence
import graph.vertical.stem.row_depth_split
import graph.polynomial.matrix_norm_moments
import graph.projected.identity
import graph.middle.tail_envelope
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.linear_interval_one_gap
import graph.finite.exceptional_count
import graph.vertical.root.pair.generated.continuation_ledger
import graph.wick.matching_edge_chart
import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.finite.uniform_coordinate_restriction
import graph.cycle_ownership
import graph.three
import graph.vertical.initial.mp_defect
import graph.horizontal.source
import Mathlib.Algebra.Order.Ring.Pow
import graph.finite.partition.opened_kernel
import graph.two.matching
import graph.offdiag.schur.root.h2_angular_receiver
import graph.seeded_quartic_row_map_count
import graph.stationary.source_singleton
import graph.stationary.source_singleton_circle_kernel
import graph.offdiag.schur.stationary.source
import graph.stationary.source_terminal_singleton_labels
import graph.finite.quotient.singleton_sector_counts
import graph.offdiag.gram.core.path
import graph.offdiag.schur.two.walk_clean
import graph.stationary.two_walk_clean
import graph.offdiag.schur.clean.partner_transport
import graph.offdiag.schur.two.walk
import graph.stationary.open_clean
import graph.stationary.open_clean_row_fibers
import Mathlib.Data.Fintype.CardEmbedding
import graph.stationary.one_walk_clean_raw
import graph.multi.walk.clean.ends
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
import graph.offdiag.gram.core.path_finite_weight
import graph.offdiag.schur.gram.chronological_exit
import graph.finite.marked_gap_orientation_fibers
import graph.finite.row_slot_substitution_no_return
import graph.finite.involution

/-!
# Walk clean pendant components

This module collects the following parts, each in its own section:

- `walk_clean_end_guards`: Actual continuation guards on the physical old/fresh row coproduct. All source slots remain in NoReturn, and every physical support is read from the generated row quotient.
- `walk_clean_selected_ends`: Literal selected original endpoints and exact membership in the four selected slots. These addresses are computed from the original walk indices; they are not an assumed endpoint decoder.
-/

/-! ## `walk_clean_end_guards` -/

section

/-! Actual continuation guards on the physical old/fresh row coproduct.
All source slots remain in NoReturn, and every physical support is read
from the generated row quotient. -/
open scoped Classical
namespace EllipsoidFitting.Graph
theorem physicalSupport_natCard {V : Type*} [Fintype V] (r : Setoid V) (v : V) :
    Nat.card {w : V // r.r w v}=(quotientPhysicalSupport r (Quotient.mk _ v)).card := by
  let E : {w : V // r.r w v}≃{w : V // Quotient.mk r w=Quotient.mk r v}:=
    Equiv.subtypeEquivRight (fun _=>⟨Quotient.sound,Quotient.exact⟩)
  calc
    Nat.card {w : V // r.r w v}=Nat.card {w : V // Quotient.mk r w=Quotient.mk r v}:=Nat.card_congr E
    _=(quotientPhysicalSupport r (Quotient.mk _ v)).card:=by
      simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,quotientPhysicalSupport,Finset.card_filter]

end EllipsoidFitting.Graph

end

/-! ## `walk_clean_selected_ends` -/

section

/-! Literal selected original endpoints and exact membership in the
four selected slots. These addresses are computed from the original
walk indices; they are not an assumed endpoint decoder. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}

noncomputable def cleanSelectedOriginalEdge (l : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) (j : Fin 2) : OriginalGramEdge (setLengths l b c n k):=
  if j=0 then ⟨b,⟨e.val,by simpa only [setLengths_left l b c hbc] using e.isLt⟩⟩
  else ⟨c,⟨f.val,by simpa only [setLengths_right] using f.isLt⟩⟩

omit [Fintype I] in
@[simp] theorem cleanSelectedOriginalEdge_zero (l : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) : cleanSelectedOriginalEdge l b c hbc e f 0=
      ⟨b,⟨e.val,by simpa only [setLengths_left l b c hbc] using e.isLt⟩⟩:=by
  simp only [cleanSelectedOriginalEdge,ite_true]
omit [Fintype I] in
@[simp] theorem cleanSelectedOriginalEdge_one (l : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) : cleanSelectedOriginalEdge l b c hbc e f 1=
      ⟨c,⟨f.val,by simpa only [setLengths_right] using f.isLt⟩⟩:=by
  simp only [cleanSelectedOriginalEdge,show (1 : Fin 2)≠0 by decide,ite_false]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end
