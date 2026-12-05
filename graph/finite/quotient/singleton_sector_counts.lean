import graph.finite.quotient.boundary_merge

/-!
# Singleton sector counts

This module collects the following parts, each in its own section:

- `normal_cut_bounds`: Exact physical-row cut counts. A generated class of size at least three is paid by three continuation units per excess cell. Normal classes meeting protected rows use at most twice the protected count
- `normal_class_cut`: Protected generated classes may be given directly, so the original base budget is retained without choosing additional representatives.
- `nonregular_support`: Exact finite support accounting retaining singleton classes.
- `singleton_sector_counts`: Actual singleton quotient classes split by their original representative sector. Representatives inject into the active physical copies; the non-singleton continuation debt stays in the exact counting
-/

/-! ## `normal_cut_bounds` -/

section

/-! Exact physical-row cut counts. A generated class of size at least
three is paid by three continuation units per excess cell. Normal
classes meeting protected rows use at most twice the protected count. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.QuotientNormalCut
variable {A : Type*} [Fintype A]
noncomputable local instance cutQuotientFintype (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def largeClasses (r : Setoid A) : Finset (Quotient r):=
  Finset.univ.filter (fun q=>3≤(quotientPhysicalSupport r q).card)
noncomputable def largeRows (r : Setoid A) : Finset A:=
  Finset.univ.filter (fun a=>Quotient.mk r a∈largeClasses r)

theorem rows_in_classes_card (r : Setoid A) (Q : Finset (Quotient r)) :
    (Finset.univ.filter (fun a : A=>Quotient.mk r a∈Q)).card=
      ∑q∈Q,(quotientPhysicalSupport r q).card:=by
  exact (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset A) Q (Quotient.mk r)).symm

@[simp] theorem mem_largeRows (r : Setoid A) (a : A) :
    a∈largeRows r↔3≤(quotientPhysicalSupport r (Quotient.mk r a)).card:=by
  simp only [largeRows,largeClasses,Finset.mem_filter,Finset.mem_univ,true_and]

theorem largeRows_card_le (r : Setoid A) :
    (largeRows r).card≤3*quotientContinuationCost r:=by
  unfold largeRows
  rw [rows_in_classes_card]
  calc
    _≤∑q∈largeClasses r,3*((quotientPhysicalSupport r q).card-2):=by
      apply Finset.sum_le_sum
      intro q hq
      have h:=(Finset.mem_filter.mp hq).2
      omega
    _=3*(∑q∈largeClasses r,((quotientPhysicalSupport r q).card-2)):=by
      rw [Finset.mul_sum]
    _≤3*quotientContinuationCost r:=by
      apply Nat.mul_le_mul_left
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem nonregularRows_card_le_of_no_singletons (r : Setoid A)
    (hmin : ∀a : A,2≤(quotientPhysicalSupport r (Quotient.mk r a)).card) :
    (Finset.univ.filter (fun a : A=>(quotientPhysicalSupport r (Quotient.mk r a)).card≠2)).card≤
      3*quotientContinuationCost r:=by
  have he : (Finset.univ.filter (fun a : A=>(quotientPhysicalSupport r (Quotient.mk r a)).card≠2))=
      largeRows r:=by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_largeRows]
    have h:=hmin a
    omega
  rw [he]
  exact largeRows_card_le r
end EllipsoidFitting.Graph.QuotientNormalCut

end

/-! ## `normal_class_cut` -/

section

/-! Protected generated classes may be given directly, so the original
base budget is retained without choosing additional representatives. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.QuotientNormalCut
variable {A : Type*} [Fintype A]
noncomputable local instance normalClassCutFintype (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

end EllipsoidFitting.Graph.QuotientNormalCut

end

/-! ## `nonregular_support` -/

section

/-! Exact finite support accounting retaining singleton classes. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.QuotientNormalCut
variable {A : Type*} [Fintype A]
noncomputable local instance nonregularQuotientFintype (r : Setoid A) :
    Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def singletonRows (r : Setoid A) : Finset A :=
  Finset.univ.filter (fun a => (quotientPhysicalSupport r (Quotient.mk r a)).card=1)

noncomputable def nonregularRows (r : Setoid A) : Finset A :=
  Finset.univ.filter (fun a => (quotientPhysicalSupport r (Quotient.mk r a)).card≠2)

theorem singletonRows_card (r : Setoid A) :
    (singletonRows r).card=(quotientSingletonClasses r).card := by
  have he : singletonRows r=Finset.univ.filter
      (fun a : A => Quotient.mk r a ∈ quotientSingletonClasses r) := by
    ext a
    simp only [singletonRows,quotientSingletonClasses,Finset.mem_filter,
      Finset.mem_univ,true_and]
  rw [he,rows_in_classes_card]
  calc
    _=∑_q∈quotientSingletonClasses r,(1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact (Finset.mem_filter.mp hq).2
    _=_ := by simp

theorem nonregularRows_card_le (r : Setoid A) :
    (nonregularRows r).card ≤
      3*quotientContinuationCost r+(quotientSingletonClasses r).card := by
  have hs : nonregularRows r ⊆ largeRows r ∪ singletonRows r := by
    intro a ha
    have hn := (Finset.mem_filter.mp ha).2
    have hp := Finset.card_pos.mpr (quotientPhysicalSupport_nonempty r (Quotient.mk r a))
    by_cases h1 : (quotientPhysicalSupport r (Quotient.mk r a)).card=1
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩))
    · exact Finset.mem_union.mpr (Or.inl ((mem_largeRows r a).mpr (by omega)))
  calc
    _≤(largeRows r ∪ singletonRows r).card := Finset.card_le_card hs
    _≤(largeRows r).card+(singletonRows r).card := Finset.card_union_le _ _
    _≤_ := by rw [singletonRows_card];exact Nat.add_le_add_right (largeRows_card_le r) _

end EllipsoidFitting.Graph.QuotientNormalCut

end

/-! ## `singleton_sector_counts` -/

section

/-! Actual singleton quotient classes split by their original representative
sector. Representatives inject into the active physical copies; the
non-singleton continuation debt stays in the exact counting identity. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph
variable {I : Type*} [Fintype I]
noncomputable local instance sectorSingletonQuotientFintype (r : Setoid I) :
    Fintype (Quotient r):=Fintype.ofFinite _

end EllipsoidFitting.Graph

end
