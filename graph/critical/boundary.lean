import graph.critical.repeated_circle_completion
import graph.core.circle
import graph.core.square
import graph.block.closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import graph.exceptional.zero
import graph.cut.partition
import graph.cycle_ownership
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

/-!
# Boundary

Actual critical saved circle slots
-/

/-! ## `boundary_reference_ports` -/

section

/-!
# Actual critical saved circle slots

Keep every slot at an internal S-middle circle. At an S block with both
boundaries middle, keep its two boundary slots as well. Critical saturation
makes these alternatives disjoint at the budget level: either one internal
circle costs two slots, or both boundaries cost two slots. Their total is
at most the actual S-middle-circle count C.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def DoubleMiddleBoundary {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Prop :=
  BlockMiddleCircle p i (τ i).left ∧ BlockMiddleCircle p i (τ i).right

noncomputable def criticalBoundaryCircles {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Finset (Fin (τ i).circles) :=
  if DoubleMiddleBoundary p i then {(τ i).left,(τ i).right} else ∅

noncomputable def criticalReferenceCircles {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Finset (Fin (τ i).circles) :=
  internalMiddleCircles p i ∪ criticalBoundaryCircles p i

noncomputable def criticalReferenceSlots {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (FourierSlotOccurrence τ) :=
  Finset.univ.filter (fun s => MiddleBlockStep p s.1.1 ∧
    s.1.2.2 ∈ criticalReferenceCircles p s.1.1)

theorem internalMiddleCircles_card_add_two_le_of_double {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k)
    (hd : DoubleMiddleBoundary p i) :
    (internalMiddleCircles p i).card + 2 ≤ (middleCircles p i).card := by
  classical
  have hl : (Shapes ts i).left ∉ internalMiddleCircles p i := by
    intro hh
    exact (Finset.mem_filter.mp hh).2.1 rfl
  have hr : (Shapes ts i).right ∉ internalMiddleCircles p i := by
    intro hh
    exact (Finset.mem_filter.mp hh).2.2 rfl
  have hrl : (Shapes ts i).right ≠ (Shapes ts i).left :=
    (Cactus.encode (ts i)).boundary_distinct.symm
  have hr' : (Shapes ts i).right ∉ insert (Shapes ts i).left (internalMiddleCircles p i) := by
    simpa only [Finset.mem_insert,not_or] using And.intro hrl hr
  have hsub : insert (Shapes ts i).right
      (insert (Shapes ts i).left (internalMiddleCircles p i)) ⊆ middleCircles p i := by
    intro c hc
    rcases Finset.mem_insert.mp hc with hc | hc
    · exact hc.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.2⟩
    · rcases Finset.mem_insert.mp hc with hc | hc
      · exact hc.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.1⟩
      · exact internalMiddleCircles_subset p i hc
  have hh := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hr',Finset.card_insert_of_notMem hl] at hh
  omega

abbrev CriticalLocalReferencePort {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k) :=
  Σ c : criticalReferenceCircles p i, ColumnSlot ts ⟨i,c.val⟩

theorem criticalLocalReferencePort_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k) :
    Nat.card (CriticalLocalReferencePort ts p i) =
      2*(internalMiddleCircles p i).card + if DoubleMiddleBoundary p i then 2 else 0 := by
  classical
  let w := fun c : Fin (Shapes ts i).circles => Nat.card (ColumnSlot ts ⟨i,c⟩)
  have hd : Disjoint (internalMiddleCircles p i) (criticalBoundaryCircles p i) := by
    apply Finset.disjoint_left.mpr
    intro c hc hb
    have hi := (Finset.mem_filter.mp hc).2
    by_cases hD : DoubleMiddleBoundary p i
    · rw [criticalBoundaryCircles,ite_eq_left hD] at hb
      rcases Finset.mem_insert.mp hb with hb | hb
      · exact hi.1 hb
      · exact hi.2 (Finset.mem_singleton.mp hb)
    · simp only [criticalBoundaryCircles,hD,ite_false,Finset.notMem_empty] at hb
  have hI : (∑ c ∈ internalMiddleCircles p i, w c) =
      2*(internalMiddleCircles p i).card := by
    calc
      _ = ∑ _c ∈ internalMiddleCircles p i, 2 := by
        apply Finset.sum_congr rfl
        intro c hc
        have hci := (Finset.mem_filter.mp hc).2
        simp only [w,columnSlot_card,hci.1,hci.2,or_self,ite_false]
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
        omega
  have hB : (∑ c ∈ criticalBoundaryCircles p i, w c) =
      if DoubleMiddleBoundary p i then 2 else 0 := by
    by_cases hD : DoubleMiddleBoundary p i
    · rw [criticalBoundaryCircles,ite_eq_left hD,ite_eq_left hD]
      have hne := (Cactus.encode (ts i)).boundary_distinct
      rw [Finset.sum_pair hne]
      dsimp only [w]
      rw [columnSlot_card,columnSlot_card]
      simp only [true_or,or_true,ite_true]
    · simp only [criticalBoundaryCircles,hD,ite_false,Finset.sum_empty]
  calc
    _ = ∑ c : criticalReferenceCircles p i, w c.val := by
      simp only [CriticalLocalReferencePort,Nat.card_sigma,w]
    _ = ∑ c ∈ criticalReferenceCircles p i, w c :=
      Finset.sum_coe_sort (criticalReferenceCircles p i) w
    _ = _ := by rw [criticalReferenceCircles,Finset.sum_union hd,hI,hB]

abbrev CriticalGlobalReferencePort {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) :=
  Σ i : Finset.univ.filter (MiddleBlockStep p), CriticalLocalReferencePort ts p i.val

noncomputable def criticalReferenceSlotEquiv {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) :
    criticalReferenceSlots p ≃ CriticalGlobalReferencePort ts p where
  toFun s := by
    rcases s with ⟨⟨⟨i,b,c⟩,n⟩,hs⟩
    exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2.1⟩⟩,
      ⟨⟨c,(Finset.mem_filter.mp hs).2.2⟩,b,n⟩⟩
  invFun x := by
    rcases x with ⟨⟨i,hi⟩,⟨⟨c,hc⟩,b,n⟩⟩
    exact ⟨⟨⟨i,b,c⟩,n⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2,hc⟩⟩
  left_inv s := by rcases s with ⟨⟨⟨i,b,c⟩,n⟩,hs⟩; rfl
  right_inv x := by rcases x with ⟨⟨i,hi⟩,⟨⟨c,hc⟩,b,n⟩⟩; rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
