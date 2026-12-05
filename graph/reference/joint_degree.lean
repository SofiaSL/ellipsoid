import graph.critical.boundary
import graph.exceptional.zero

/-!
# Joint degree

This module collects the following parts, each in its own section:

- `excess_budget`: Saved-reference capacity away from exact critical deficit
- `joint_degree`: Joint endpoint/Wick and saved-reference address degree
-/

/-! ## `excess_budget` -/

section

/-! # Saved-reference capacity away from exact critical deficit -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The extra reference cost is bounded by the local middle-weight surplus. -/
theorem local_reference_budget_with_surplus {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hS : MiddleBlockStep p i) :
    (Nat.card (CriticalLocalReferencePort ts p i) : ℤ) ≤
      (middleCircles p i).card +
        (2 * (middleSquares p i).card + (middleCircles p i).card - 2 : ℤ) := by
  classical
  rw [criticalLocalReferencePort_card]
  have hsub := Finset.card_le_card (internalMiddleCircles_subset p i)
  by_cases hD : DoubleMiddleBoundary p i
  · have hb := internalMiddleCircles_card_add_two_le_of_double ts p i hD
    simp only [hD,ite_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    omega
  · simp only [hD,ite_false,Nat.add_zero,Nat.cast_mul,Nat.cast_ofNat]
    by_cases hM : (middleSquares p i).card = 0
    · have hb := internalMiddleCircles_card_add_one_le_of_no_middle_squares ts d p h i hS hM
      omega
    · omega

/-- All saved original slots fit in C plus the total S-weight surplus. -/
theorem referenceSlots_card_le_middle_surplus {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0) :
    ((criticalReferenceSlots p).card : ℤ) ≤
      (middleStepCircleOccurrences p).card + (middleStepWeight p : ℤ) -
        2 * (middleStepCount p : ℤ) := by
  classical
  have hc : (criticalReferenceSlots p).card =
      ∑ i : Finset.univ.filter (MiddleBlockStep p), Nat.card (CriticalLocalReferencePort ts p i.val) := by
    calc
      _ = Nat.card (criticalReferenceSlots p) := by
        simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
      _ = Nat.card (CriticalGlobalReferencePort ts p) := Nat.card_congr (criticalReferenceSlotEquiv ts p)
      _ = _ := Nat.card_sigma
  rw [hc]
  have hb := Finset.sum_le_sum (s := Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset (Finset.univ.filter (MiddleBlockStep p)))) =>
      local_reference_budget_with_surplus ts d p h i.val (Finset.mem_filter.mp i.property).2)
  have hC : (∑ i : Finset.univ.filter (MiddleBlockStep p),
      ((middleCircles p i.val).card : ℤ)) = (middleStepCircleOccurrences p).card := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (MiddleBlockStep p), ((middleCircles p i).card : ℤ) :=
        Finset.sum_coe_sort _ _
      _ = _ := by
        rw [middleStepCircleOccurrences_card,Finset.sum_filter]
        push_cast
        rfl
  have hW : (∑ i : Finset.univ.filter (MiddleBlockStep p),
      (2 * ((middleSquares p i.val).card : ℤ) + (middleCircles p i.val).card)) =
        (middleStepWeight p : ℤ) := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (MiddleBlockStep p),
          (2 * ((middleSquares p i).card : ℤ) + (middleCircles p i).card) :=
        Finset.sum_coe_sort _ _
      _ = _ := by
        rw [middleStepWeight,Finset.sum_filter]
        push_cast
        rfl
  have hN : (∑ _i : Finset.univ.filter (MiddleBlockStep p), (2 : ℤ)) =
      2 * (middleStepCount p : ℤ) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,middleStepCount]
    ring
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hC,hW,hN] at hb
  push_cast
  linarith only [hb]

theorem referenceSlots_card_le_deficit_excess {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d q : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hS : 2 * q ≤ middleStepCount p) :
    ((criticalReferenceSlots p).card : ℤ) ≤
      (middleStepCircleOccurrences p).card + 4 * (dimensionDeficit ts p - q) := by
  have hr := referenceSlots_card_le_middle_surplus ts d p h
  have hw := middleStepWeight_le_four_deficit ts d p h
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `joint_degree` -/

section

/-! # Joint endpoint/Wick and saved-reference address degree -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Square middles occur only at S steps, so the actual local capacities
have this exact global decomposition. -/
theorem middleStepWeight_eq_square_circle_capacity {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    middleStepWeight p = 2*(∑ i, (middleSquares p i).card) +
      (middleStepCircleOccurrences p).card := by
  classical
  rw [middleStepWeight,middleStepCircleOccurrences_card,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hS : MiddleBlockStep p i
  · simp only [hS,ite_true]
  · have hz : middleSquares p i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hS (middleSquare_forces_middleBlock p i b (Finset.mem_filter.mp hb).2)
    simp only [hS,ite_false,hz,Finset.card_empty,Nat.mul_zero,Nat.add_zero]

/-- The degree-two joint square-class/Wick packet and all saved circle
references share degree 4q; each excess deficit costs only eight more. -/
theorem joint_row_reference_degree_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d q : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hS : 2*q ≤ middleStepCount p) :
    ((2*(∑ i, (middleSquares p i).card) + (criticalReferenceSlots p).card : ℕ) : ℤ) ≤
      (4*q : ℤ) + 8*(dimensionDeficit ts p - q) := by
  have hr := referenceSlots_card_le_deficit_excess ts d q p h hS
  have hw := middleStepWeight_le_four_deficit ts d p h
  rw [middleStepWeight_eq_square_circle_capacity] at hw
  push_cast at hw ⊢
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
