import graph.critical.zero_circle_root
import graph.cycle_ownership
import graph.parent_pairs
import Mathlib.Algebra.CharP.Two
import graph.core.circle
import graph.core.square
import graph.block.closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import graph.exceptional.zero
import graph.cut.partition
import graph.regular.wick_partition
import graph.square.endpoint_balance
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.core.exceptional_encoding
import graph.defect_port_cut

/-!
# Repeated circle completion

This module collects the following parts, each in its own section:

- `middle_circle_ports`: Literal ports of middle circles
- `internal_circle_budget`: Half of the critical middle-circle budget is internal
-/

/-! ## `middle_circle_ports` -/

section

/-!
# Literal ports of middle circles

Middle circles need not be internal or meet both row directions, even at
critical deficit. This file keeps the degree-one boundary case and both
degree-two internal cases. A FIRST/LAST mixed column is necessarily the
two-distinct-rows case and has exactly one slot on its LAST side.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The original column sum retains the literal degree-one boundary case. -/
theorem encoded_circle_column_sum {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (c : Fin (Shapes ts i).circles) :
    (∑ a : Fin (Shapes ts i).squares, (Shapes ts i).index a c) =
      if c = (Shapes ts i).left ∨ c = (Shapes ts i).right then 1 else 2 := by
  have hh := columnSlot_card ts ⟨i,c⟩
  simpa only [ColumnSlot, Nat.card_sigma, Nat.card_fin] using hh

/-- Both original boundary columns contain just the root's index-one slot. -/
theorem encoded_boundary_circle_index {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (c : Fin (Shapes ts i).circles)
    (hc : c = (Shapes ts i).left ∨ c = (Shapes ts i).right)
    (a : Fin (Shapes ts i).squares) :
    (Shapes ts i).index a c = if a = encodedRootRow ts i then 1 else 0 := by
  have ha : a = encodedRootRow ts i ↔ a.val = 0 := by
    constructor
    · intro hh
      exact congrArg Fin.val hh
    · intro hh
      exact Fin.ext hh
  rcases hc with rfl | rfl
  · have hh := (Cactus.encode_rootedBoundary (ts i) a.val).1
    change (Shapes ts i).index a (Shapes ts i).left = if a.val = 0 then 1 else 0 at hh
    simpa only [ha] using hh
  · have hh := (Cactus.encode_rootedBoundary (ts i) a.val).2
    change (Shapes ts i).index a (Shapes ts i).right = if a.val = 0 then 1 else 0 at hh
    simpa only [ha] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `internal_circle_budget` -/

section

/-!
# Half of the critical middle-circle budget is internal

At a zero-middle-square S step the actual root row is FIRST or LAST.
The incoming trace circle is already past and the outgoing one still
future. Consequently a FIRST root forces the left boundary to be middle;
a LAST root forces the right boundary to be middle. A critical circle
step has just two middle circles, leaving at most one internal circle.

This is an actual source-port budget. It does not assert that boundary
mate references have already been recovered by a global decoder.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def internalMiddleCircles {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) (i : Fin k) :=
  (middleCircles p i).filter (fun c => c ≠ (τ i).left ∧ c ≠ (τ i).right)

theorem internalMiddleCircles_subset {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) (i : Fin k) :
    internalMiddleCircles p i ⊆ middleCircles p i := Finset.filter_subset _ _

/-- This direction-dependent boundary is a literal actual middle circle,
including in the pure-FIRST and pure-LAST counterexamples. -/
theorem S_root_direction_forces_middle_boundary {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hS : MiddleBlockStep p i) (hM : (middleSquares p i).card = 0) :
    (squareFirst p ⟨i,encodedRootRow ts i⟩ = i ∧
      BlockMiddleCircle p i (Shapes ts i).left) ∨
    (squareLast p ⟨i,encodedRootRow ts i⟩ = i ∧
      BlockMiddleCircle p i (Shapes ts i).right) := by
  have hn : ¬BlockMiddleSquare p i (encodedRootRow ts i) := by
    intro hm
    have hp : 0 < (middleSquares p i).card := Finset.card_pos.mpr
      ⟨encodedRootRow ts i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
    omega
  have hleft : (Shapes ts i).index (encodedRootRow ts i) (Shapes ts i).left = 1 := by
    simpa only [ite_true] using encoded_boundary_circle_index ts i (Shapes ts i).left
      (Or.inl rfl) (encodedRootRow ts i)
  have hright : (Shapes ts i).index (encodedRootRow ts i) (Shapes ts i).right = 1 := by
    simpa only [ite_true] using encoded_boundary_circle_index ts i (Shapes ts i).right
      (Or.inr rfl) (encodedRootRow ts i)
  obtain ⟨hpast,hfuture⟩ := S_boundary_circle_past_future ts p i hS
  rcases square_first_or_last_of_not_middle p i (encodedRootRow ts i) hn with hf | hl
  · exact Or.inl ⟨hf,hpast,first_square_forces_circle_future d p
      (fun j => Cactus.encode_index_le_two (ts j)) h i (encodedRootRow ts i)
      (Shapes ts i).left (by rw [hleft]; decide) hf⟩
  · exact Or.inr ⟨hl,last_square_forces_circle_past d p
      (fun j => Cactus.encode_index_le_two (ts j)) h i (encodedRootRow ts i)
      (Shapes ts i).right (by rw [hright]; decide) hl,hfuture⟩

/-- A zero-square S block has a middle boundary outside its internal set. -/
theorem internalMiddleCircles_card_add_one_le_of_no_middle_squares {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hS : MiddleBlockStep p i) (hM : (middleSquares p i).card = 0) :
    (internalMiddleCircles p i).card + 1 ≤ (middleCircles p i).card := by
  classical
  have hex : ∃ c : Fin (Shapes ts i).circles,
      c ∈ middleCircles p i ∧ c ∉ internalMiddleCircles p i := by
    rcases S_root_direction_forces_middle_boundary ts d p h i hS hM with
      ⟨_,hc⟩ | ⟨_,hc⟩
    · refine ⟨(Shapes ts i).left,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,?_⟩
      intro hi
      exact (Finset.mem_filter.mp hi).2.1 rfl
    · refine ⟨(Shapes ts i).right,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,?_⟩
      intro hi
      exact (Finset.mem_filter.mp hi).2.2 rfl
  obtain ⟨c,hc,hci⟩ := hex
  have hsub : insert c (internalMiddleCircles p i) ⊆ middleCircles p i := by
    intro e he
    rcases Finset.mem_insert.mp he with he | he
    · exact he.symm ▸ hc
    · exact internalMiddleCircles_subset p i he
  have hh := Finset.card_le_card hsub
  simpa only [Finset.card_insert_of_notMem hci] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
