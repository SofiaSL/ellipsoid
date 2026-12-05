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

/-!
# Partner transport

This module collects the following parts, each in its own section:

- `gram_partner`: The actual two-edge cells underlying a paired-run parser. The receiver edge is read from an original mate, both port and endpoint permutations are uniquely determined, and exchanging the two original 
- `partner_transport`: Exact original-slot transport of paired-cell data. The shared pointwise statement is independent of source degrees, row/circle kernels and numerical labels. Actual source charts supply the literal slo
-/

/-! ## `gram_partner` -/

section

/-! The actual two-edge cells underlying a paired-run parser. The
receiver edge is read from an original mate, both port and endpoint
permutations are uniquely determined, and exchanging the two original
edges is a genuine fixed-point-free involution. This is local cell
structure, not a claim of maximal-run coverage or independent fibers. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

abbrev OriginalGramEdge (l : I→ℕ) := Σb : I,Fin (l b)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `partner_transport` -/

section

/-! Exact original-slot transport of paired-cell data. The shared
pointwise statement is independent of source degrees, row/circle
kernels and numerical labels. Actual source charts supply the literal
slot and mate identities when the parser is instantiated. -/
namespace EllipsoidFitting.Graph

theorem eightMates_transport_iff {A B E F : Type}
    (P : A→ A) (Q : B→ B) (slot : E→ Fin 2→ Fin 2→ A) (slot' : F→ Fin 2→ Fin 2→ B)
    (H : A↪B) (edge : E→ F)
    (hslot : ∀a u t,H (slot a u t)=slot' (edge a) u t)
    (hmate : ∀z,Q (H z)=H (P z)) (a b : E) (π η : Equiv.Perm (Fin 2)) :
    (∀u t,Q (slot' (edge a) u t)=slot' (edge b) (π u) (η t))↔
      (∀u t,P (slot a u t)=slot b (π u) (η t)) := by
  constructor
  · intro h u t
    apply H.injective
    calc
      H (P (slot a u t))=Q (H (slot a u t)):=(hmate _).symm
      _=Q (slot' (edge a) u t):=congrArg Q (hslot a u t)
      _=slot' (edge b) (π u) (η t):=h u t
      _=H (slot b (π u) (η t)):=(hslot b (π u) (η t)).symm
  · intro h u t
    calc
      Q (slot' (edge a) u t)=Q (H (slot a u t)):=congrArg Q (hslot a u t).symm
      _=H (P (slot a u t)):=hmate _
      _=H (slot b (π u) (η t)):=congrArg H (h u t)
      _=slot' (edge b) (π u) (η t):=hslot b (π u) (η t)

end EllipsoidFitting.Graph

end
