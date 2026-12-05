import graph.vertical.initial.entry_count
import graph.offdiag.lift
import graph.offdiag.schur.leading
import graph.linear_interval_one_gap
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.diagonal_mixed_root_wick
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
import graph.offdiag.graph_terminal_decay
import graph.offdiag.schur.original.root_receiver_alphabet

/-!
# Head

This module collects the following parts, each in its own section:

- `head_consolidation`
- `head_gaussian_mean`: The exact Gaussian mean of the actual four-H1 head. The two original source boundary coordinates are distinct; numerical coincidences with all other factors remain allowed.
- `head_path_family`
-/

/-! ## `head_consolidation` -/

section

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead
open InitialWrapHermite ProperRecursion WrapProductBridge FreshBoundaryPairContractions VerticalMPCollision
variable {d m : ℕ}

theorem boundary_coordinates_ne (τ : FramedShape)
    (C : Fin (τ.interior+2) ↪ Fin d) : C τ.toShape.left  ≠  C τ.toShape.right := by
  intro h
  have he:=congrArg Fin.val (C.injective h)
  change 0=1%(τ.interior+2) at he
  rw [Nat.mod_eq_of_lt (by omega)] at he
  omega

theorem boundaryPairMatch_has_coordinates (τ : FramedShape)
    (C : Fin (τ.interior+2) ↪ Fin d) (q r : Fin d)
    (h : boundaryPairMatch τ C q r) : q ∈ Set.range C ∧ r ∈ Set.range C := by
  rcases h with h|h
  · exact ⟨⟨τ.toShape.left,h.1⟩,⟨τ.toShape.right,h.2⟩⟩
  · exact ⟨⟨τ.toShape.right,h.2⟩,⟨τ.toShape.left,h.1⟩⟩

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead

end
