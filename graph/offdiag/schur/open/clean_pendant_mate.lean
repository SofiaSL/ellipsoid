import graph.offdiag.schur.open.clean_row_fibers
import graph.offdiag.schur.two.walk_clean_pendant_components
import graph.offdiag.schur.clean.partner_transport
import graph.offdiag.schur.gram.chronological_exit
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.diagonal_mixed_root_wick
import graph.finite.exceptional_count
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
import graph.stationary.one_walk_clean_raw
import graph.offdiag.schur.stationary.source
import graph.multi.walk.source_model
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.schur.projected_deficit_decomposition
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.polynomial.matrix_norm_moments
import graph.projected.identity
import graph.middle.tail_envelope
import graph.wick.matching_edge_chart
import graph.two.slot_row_mate_recovery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import graph.coefficient_contraction
import Mathlib.Data.Fintype.Pi
import graph.finite.incidence
import graph.vertical.stem.row_depth_split
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.linear_interval_one_gap
import graph.vertical.root.pair.generated.continuation_ledger
import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.finite.uniform_coordinate_restriction
import graph.cycle_ownership
import graph.three
import graph.horizontal.source
import Mathlib.Algebra.Order.Ring.Pow
import graph.vertical.initial.mp_defect
import graph.finite.partition.opened_kernel
import graph.offdiag.schur.root.h2_angular_receiver
import graph.seeded_quartic_row_map_count
import graph.two.matching
import graph.stationary.source_singleton
import graph.stationary.source_singleton_circle_kernel
import graph.stationary.source_terminal_singleton_labels
import graph.finite.quotient.singleton_sector_counts
import graph.multi.walk.clean.ends
import graph.finite.marked_gap_orientation_fibers
import graph.finite.row_slot_substitution_no_return
import graph.finite.involution

/-!
# Clean pendant mate

Literal selected-end decoder for a same-copy OPEN insertion. The original edge and its physical endpoint are read directly from the chronologically ordered Boundary, with all old source colors retaine
-/

/-! ## `clean_selected_ends` -/

section

/-! Literal selected-end decoder for a same-copy OPEN insertion. The
original edge and its physical endpoint are read directly from the
chronologically ordered Boundary, with all old source colors retained. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def openCleanSelectedOriginalEdge (l : I→ℕ) (b : I)
    (B : FiniteOpenDoubleGap.Boundary n) (j : Fin 2) : OriginalGramEdge (setLength l b n):=
  ⟨b,⟨(B.endpoint j).1.val,by simpa only [setLength_same] using (B.endpoint j).1.isLt⟩⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
