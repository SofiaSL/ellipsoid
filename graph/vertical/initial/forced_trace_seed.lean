import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic
import graph.vertical.initial.rooted.trace_directions
import graph.vertical.initial.root.skeleton_sample
import graph.vertical.initial.source.row_pruning
import graph.vertical.initial.local.source
import graph.core.physical_circle
import graph.vertical.initial.rooted.mate_directions
import graph.vertical.initial.rooted.weight_bound

/-!
# Forced trace seed

Internal copies with external outer root mates have positive middle mass
-/

/-! ## `repeated_internal_middle` -/

section

/-! # Internal copies with external outer root mates have positive middle mass -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival

/-- Either chronological direction of the root meets the opposite trace
endpoint. This argument uses actual outer root mates and requires no cactus
separator or row-repetition estimate. -/
theorem weightedMiddle_pos_of_external_outer_root_ports
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (r0 : Fin (extraDegree (k b) 0)) (r1 : Fin (extraDegree (k b) 1))
    (hin : (W.val.val (rootSlot τ k b 0 r0)).1.1 ≠ b)
    (hout : (W.val.val (rootSlot τ k b 1 r1)).1.1 ≠ b)
    (hb0 : 0 < b.val) (hb1 : b.val+1 < K) : 1 ≤ weightedMiddle p b := by
  by_contra h
  have hz : weightedMiddle p b=0 := by omega
  have hrows : middleRowClasses p b=∅ := by
    apply Finset.card_eq_zero.mp
    unfold weightedMiddle at hz
    omega
  have hroot : Quotient.mk p.square (Sum.inr b)∈squareAt p b :=
    Finset.mem_insert_self _ _
  rcases rowClass_first_or_last_of_no_middle p b hrows _ hroot with hf | hl
  · have hpositive := incoming_external_root_first_gives_middle p k W b r0 hb0 hin hf
    omega
  · have hpositive := outgoing_external_root_last_gives_middle p k W b r1 hb1 hout hl
    omega

/-- In the four-unit-factor sectors, absence of source/outer collisions
forces both endpoint factors to contract outside this copy. -/
theorem weightedMiddle_pos_of_no_outer_collision_internal
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (hk : k b=0 ∨ k b=4) (hzero : ¬OuterSourceCollision p b)
    (hb0 : 0 < b.val) (hb1 : b.val+1 < K) : 1 ≤ weightedMiddle p b := by
  let r0 : Fin (extraDegree (k b) 0) :=
    ⟨0,by rw [rootDegree_eq_one (k b) hk 0];decide⟩
  let r1 : Fin (extraDegree (k b) 1) :=
    ⟨0,by rw [rootDegree_eq_one (k b) hk 1];decide⟩
  exact weightedMiddle_pos_of_external_outer_root_ports p k W b r0 r1
    (root_outer_mate_external_of_no_collision p k W b hzero 0 r0)
    (root_outer_mate_external_of_no_collision p k W b hzero 1 r1) hb0 hb1

/-- The repeated zero-loss exception is impossible at a chronological
internal copy: the actual trace ports force positive middle mass. -/
theorem weightedMiddle_pos_of_repeated_zero_loss_internal
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (hk0 : k b=0) (hL : circleLoss p b=0)
    (hb0 : 0 < b.val) (hb1 : b.val+1 < K) : 1 ≤ weightedMiddle p b :=
  weightedMiddle_pos_of_no_outer_collision_internal p k W b (Or.inl hk0)
    ((circleLoss_eq_zero_iff p b).mp hL) hb0 hb1

end EllipsoidFitting.Graph.InitialRootedWick

end
