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
import proof.wrap_traversal
import proof.lift.pattern_traversal
import proof.geometric.word_traversal
import proof.lift.pattern_order

/-!
# Horizontal source

This module collects the following parts, each in its own section:

- `horizontal_source_geometry`
- `horizontal_source_branch_weight`
-/

/-! ## `horizontal_source_geometry` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord

/-- Translate the active-graph notion of connectivity into the circle walk used by word bounds. -/
theorem reach_of_connected {τ : BipartiteShape}
    (hc : ∀x,Relation.ReflTransGen τ.Adjacent (Sum.inr τ.left) x)
    (c : Fin τ.circles) : Reach τ c := by
  have hi (x : τ.Vertex) (hx : Relation.ReflTransGen τ.Adjacent (Sum.inr τ.left) x) :
      Sum.elim (fun s => ∃c,Reach τ c ∧ 0<τ.index s c) (Reach τ) x := by
    induction hx with
    | refl => exact Reach.base
    | @tail x y hx hxy ih =>
      rcases x with s | c <;> rcases y with t | e
      · exact hxy.elim
      · obtain ⟨c,hc,hsc⟩ := ih; exact Reach.step s hc hsc (Nat.pos_of_ne_zero hxy)
      · exact ⟨c,ih,Nat.pos_of_ne_zero hxy⟩
      · exact hxy.elim
  exact hi (.inr c) (hc _)

theorem activeDegree_inl_le (τ : BipartiteShape) (s : Fin τ.squares) :
    activeDegree τ (.inl s) ≤ ∑ c,τ.index s c := by
  classical
  unfold activeDegree
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_sum_type]
  have hz : (∑ a : Fin τ.squares,if τ.Adjacent (.inl s) (.inl a) then (1:ℕ) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (by exact fun h => h)
  rw [hz,zero_add]
  apply Finset.sum_le_sum
  intro c _
  split_ifs with hc
  · exact Nat.pos_of_ne_zero hc
  · exact Nat.zero_le _

theorem activeDegree_inr_le (τ : BipartiteShape) (c : Fin τ.circles) :
    activeDegree τ (.inr c) ≤ ∑ s,τ.index s c := by
  classical
  unfold activeDegree
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_sum_type]
  have hz : (∑ a : Fin τ.circles,if τ.Adjacent (.inr c) (.inr a) then (1:ℕ) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (by exact fun h => h)
  rw [hz,add_zero]
  apply Finset.sum_le_sum
  intro s _
  split_ifs with hs
  · exact Nat.pos_of_ne_zero hs
  · exact Nat.zero_le _

end EllipsoidFitting.Graph.GeometricWord

namespace EllipsoidFitting.Graph.HorizontalSpaceSupport
open GeometricWord

/-- Every horizontal source retains the original first/second Hermite modes. -/
theorem ProperHorizontalShape.boundedIndex {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    τ.BoundedIndex := by
  obtain ⟨j,hj,ts,hp,rfl⟩ := hτ
  apply FramedShape.chain_boundedIndex
  intro σ hσ
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hσ
  exact Cactus.encode_boundedIndex _

theorem ProperHorizontalShape.row_sum {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (s : Fin τ.toShape.squares) : (∑c,τ.toShape.index s c)=4 :=
  InitialWrapHermite.degreeFourRows_of_horizontalShape hτ s s.isLt

theorem ProperHorizontalShape.column_sum {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (c : Fin τ.toShape.circles) :
    (∑s,τ.toShape.index s c)=if c.val<2 then 1 else 2 := by
  calc
    (∑s,τ.toShape.index s c)=τ.column c.val := by
      apply Finset.sum_congr rfl
      intro s _
      exact (ite_eq_left (show s.val<τ.squares ∧ c.val<τ.interior+2 from ⟨s.isLt,c.isLt⟩)).symm
    _ = _ := by
      rw [InitialRootedWick.horizontal_source_regularColumns hτ c]
      rw [ite_eq_left (show c.val<τ.interior+2 from c.isLt)]

theorem ProperHorizontalShape.admissible {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    GeometricWord.Admissible τ.toShape := by
  refine ⟨?_,?_,reach_of_connected (InitialRootedWick.horizontal_source_connected hτ) _⟩
  · intro s
    have hpos : 0<∑c,τ.toShape.index s c := by rw [hτ.row_sum]; omega
    obtain ⟨c,_,hc⟩ := Finset.sum_pos_iff.mp hpos
    exact ⟨c,hc.ne'⟩
  · intro c
    have hpos : 0<∑s,τ.toShape.index s c := by rw [hτ.column_sum]; split_ifs <;> omega
    obtain ⟨s,_,hs⟩ := Finset.sum_pos_iff.mp hpos
    exact ⟨s,hs.ne'⟩

theorem ProperHorizontalShape.activeDegree_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (x : τ.toShape.Vertex) : activeDegree τ.toShape x≤4 := by
  rcases x with s | c
  · exact (activeDegree_inl_le _ _).trans_eq (hτ.row_sum s)
  · apply (activeDegree_inr_le _ _).trans
    rw [hτ.column_sum]
    split_ifs <;> omega

end EllipsoidFitting.Graph.HorizontalSpaceSupport

end

/-! ## `horizontal_source_branch_weight` -/

section

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.FramedShape
open GeometricWord

theorem row_activeDegree_le {τ : FramedShape} (hrow : τ.DegreeFourRows)
    (s : Fin τ.toShape.squares) : activeDegree τ.toShape (.inl s)≤4 :=
  (activeDegree_inl_le _ _).trans_eq (hrow s s.isLt)

theorem column_activeDegree_le {τ : FramedShape} (hcol : τ.RegularColumns)
    (c : Fin τ.toShape.circles) : activeDegree τ.toShape (.inr c)≤2 := by
  apply (activeDegree_inr_le _ _).trans
  have he : (∑s,τ.toShape.index s c)=τ.column c.val := by
    apply Finset.sum_congr rfl
    intro s _
    exact (ite_eq_left (show s.val<τ.squares ∧ c.val<τ.interior+2 from ⟨s.isLt,c.isLt⟩)).symm
  rw [he,hcol]
  split_ifs <;> omega

end EllipsoidFitting.Graph.FramedShape

end
