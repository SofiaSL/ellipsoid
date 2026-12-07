import graph.offdiag.gram.core.path
import graph.offdiag.gram.core.path_sample_relations

/-!
# Endpoint pair

This module collects the following parts, each in its own section:

- `endpoint_pair`: A genuine closed pair of original sample endpoints
- `endpoint_pair_label`: Literal old/fresh labels for a genuine raw mate-endpoint pair
- `endpoint_pair_section`: Literal sections for a general closed original endpoint pair
- `endpoint_pair_relations`: Actual generated sample relations of a general closed endpoint pair
-/

/-! ## `endpoint_pair` -/

section

/-! # A genuine closed pair of original sample endpoints

The data is a sorted pair of literal endpoints and their exact original
raw mate-endpoint law. No sample class, minimum, clean block, kernel or
deficit statement is a field. The shared generated sample class and
selected-fiber invariance are derived from the actual raw mates.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

@[simp] theorem gramEndpointSlot_sample_index {k : ℕ} (a : GramSampleEndpoint k) (u : Fin 2) :
    gramFactorSample (gramEndpointSlot a u).1=gramSampleEndpointIndex a := by
  rw [←gramSlotEndpoint_index,gramEndpointSlot_endpoint]

def gramRawSampleEndpointClass {k : ℕ} (P : GramRawPairing k) (a : GramSampleEndpoint k) :
    Quotient (gramSampleSetoid P) := Quotient.mk _ (gramSampleEndpointIndex a)

structure GramMateEndpointPair {k : ℕ} (P : GramRawPairing k) where
  endpoint : Fin 2↪GramSampleEndpoint k
  ordered : gramCorePathEndpointKey (endpoint 0)< gramCorePathEndpointKey (endpoint 1)
  mate_endpoint : ∀j u : Fin 2,
    gramSlotEndpoint (P.val (gramEndpointSlot (endpoint j) u))=
      endpoint (if j=0 then 1 else 0)

namespace GramMateEndpointPair
variable {k : ℕ} {P : GramRawPairing k}

/-- The underlying sorted endpoint pair. -/
def toSorted (E : GramMateEndpointPair P) : GramSortedEndpointPair k :=
  ⟨E.endpoint,E.ordered⟩

def layout (E : GramMateEndpointPair P) : FiniteDoubleGap.Layout k := E.toSorted.layout

def side (E : GramMateEndpointPair P) (j : Fin 2) : Fin 2 := E.toSorted.side j

def Selected (E : GramMateEndpointPair P) (a : GramSampleEndpoint k) : Prop := ∃j,E.endpoint j=a

def sampleClass (E : GramMateEndpointPair P) : Quotient (gramSampleSetoid P) :=
  gramRawSampleEndpointClass P (E.endpoint 0)

/-- The shared class is a consequence of one real raw mate generator. -/
theorem endpoint_class (E : GramMateEndpointPair P) (j : Fin 2) :
    gramRawSampleEndpointClass P (E.endpoint j)=E.sampleClass := by
  rcases EllipsoidFitting.Graph.CompressedLiftGram.GramCorePathBoundary.side_zero_or_one j with rfl|rfl
  · rfl
  · have hm : gramSlotEndpoint (P.val (gramEndpointSlot (E.endpoint 0) 0))=E.endpoint 1 := by
      simpa using E.mate_endpoint 0 0
    have hmate : gramFactorSample (P.val (gramEndpointSlot (E.endpoint 0) 0)).1=
        gramSampleEndpointIndex (E.endpoint 1) :=
      (gramSlotEndpoint_index _).symm.trans (congrArg gramSampleEndpointIndex hm)
    have hsource := gramEndpointSlot_sample_index (E.endpoint 0) 0
    have hg : (gramSampleSetoid P).r
        (gramFactorSample (P.val (gramEndpointSlot (E.endpoint 0) 0)).1)
        (gramFactorSample (gramEndpointSlot (E.endpoint 0) 0).1) :=
      Relation.EqvGen.rel _ _ (GramSampleStep.mate (gramEndpointSlot (E.endpoint 0) 0))
    have hr : (gramSampleSetoid P).r (gramSampleEndpointIndex (E.endpoint 1))
        (gramSampleEndpointIndex (E.endpoint 0)) :=
      (congrArg₂ (fun a b : Fin k => (gramSampleSetoid P).r a b) hmate hsource).mp hg
    exact @Quotient.sound (Fin k) (gramSampleSetoid P) _ _ hr

theorem selected_class (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (ha : E.Selected a) : gramRawSampleEndpointClass P a=E.sampleClass := by
  obtain ⟨j,rfl⟩ := ha
  exact E.endpoint_class j

theorem selected_iff (E : GramMateEndpointPair P) (a : GramSampleEndpoint k) :
    E.Selected a ↔
      (gramSampleEndpointIndex a=E.layout.leftGap ∧ a.2=E.side 0) ∨
      (gramSampleEndpointIndex a=E.layout.rightGap ∧ a.2=E.side 1) :=
  E.toSorted.selected_iff a

theorem equal_gap_sides (E : GramMateEndpointPair P)
    (he : E.layout.leftGap=E.layout.rightGap) : E.side 0=1 ∧ E.side 1=0 :=
  E.toSorted.equal_gap_sides he

theorem selected_mate_of_selected (E : GramMateEndpointPair P) (x : GramWickSlot k)
    (hx : E.Selected (gramSlotEndpoint x)) : E.Selected (gramSlotEndpoint (P.val x)) := by
  obtain ⟨j,hj⟩ := hx
  have he : gramEndpointSlot (E.endpoint j) (gramSlotPort x)=x := by
    rw [hj,gramEndpointSlot_eta]
  have hm := E.mate_endpoint j (gramSlotPort x)
  rw [he] at hm
  exact ⟨if j=0 then 1 else 0,hm.symm⟩

theorem selected_mate_iff (E : GramMateEndpointPair P) (x : GramWickSlot k) :
    E.Selected (gramSlotEndpoint (P.val x)) ↔ E.Selected (gramSlotEndpoint x) := by
  constructor
  · intro h
    have hh := E.selected_mate_of_selected (P.val x) h
    simpa only [P.property.1] using hh
  · exact E.selected_mate_of_selected x

end GramMateEndpointPair

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `endpoint_pair_label` -/

section

/-! # Literal old/fresh labels for a genuine raw mate-endpoint pair

The shared old generated sample class was derived from the actual mate
law. The labels below use only that class, the sorted literal endpoints,
and actual double-gap successor laws; no clean support is required.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

@[simp] theorem gramRawSampleEndpointClass_index {k : ℕ} (P : GramRawPairing k)
    (a : GramSampleEndpoint k) :
    gramRawSampleEndpointClass P a=Quotient.mk (gramSampleSetoid P) (gramSampleEndpointIndex a) := rfl

namespace GramMateEndpointPair
variable {k : ℕ} {P : GramRawPairing k}

theorem gap_class (E : GramMateEndpointPair P) (j : Fin 2) :
    Quotient.mk (gramSampleSetoid P) (gramSampleEndpointIndex (E.endpoint j))=E.sampleClass :=
  E.endpoint_class j

theorem class_eq_of_left (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=E.layout.leftGap) : gramRawSampleEndpointClass P a=E.sampleClass := by
  rw [gramRawSampleEndpointClass_index,hi]
  exact E.gap_class 0

theorem class_eq_of_right (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=E.layout.rightGap) : gramRawSampleEndpointClass P a=E.sampleClass := by
  rw [gramRawSampleEndpointClass_index,hi]
  exact E.gap_class 1

theorem not_selected_of_no_gap (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (h0 : gramSampleEndpointIndex a≠E.layout.leftGap)
    (h1 : gramSampleEndpointIndex a≠E.layout.rightGap) : ¬E.Selected a :=
  E.toSorted.not_selected_of_no_gap a h0 h1

theorem selected_target_left (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=E.layout.leftGap) (ht : a.2=1) :
    E.Selected a ↔ E.side 0=1 :=
  E.toSorted.selected_target_left a hi ht

theorem selected_target_right (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=E.layout.rightGap) (ht : a.2=1)
    (hne : E.layout.leftGap≠E.layout.rightGap) : E.Selected a ↔ E.side 1=1 :=
  E.toSorted.selected_target_right a hi ht hne

theorem selected_source_left (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=E.layout.leftGap) (ht : a.2=0)
    (hne : E.layout.leftGap≠E.layout.rightGap) : E.Selected a ↔ E.side 0=0 :=
  E.toSorted.selected_source_left a hi ht hne

theorem selected_source_right (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=E.layout.rightGap) (ht : a.2=0) :
    E.Selected a ↔ E.side 1=0 :=
  E.toSorted.selected_source_right a hi ht

/-- E literal position label, defined without a generated-kernel premise. -/
noncomputable def sampleLabel (E : GramMateEndpointPair P) :
    Fin (k+2)→ Quotient (gramSampleSetoid P)⊕Unit :=
  E.toSorted.sampleLabel (gramSampleSetoid P) E.sampleClass

@[simp] theorem sampleLabel_old (E : GramMateEndpointPair P) (e : Fin k) :
    E.sampleLabel (FiniteDoubleGap.old E.layout e)=
      if E.Selected (e,0) then .inr () else .inl (Quotient.mk (gramSampleSetoid P) e) :=
  E.toSorted.sampleLabel_old _ _ e

@[simp] theorem sampleLabel_new (E : GramMateEndpointPair P) (j : Fin 2) :
    E.sampleLabel (FiniteDoubleGap.edgeEquiv E.layout (.inr j))=
      if E.side j=0 then .inl E.sampleClass else .inr () :=
  E.toSorted.sampleLabel_new _ _ j

@[simp] theorem sampleLabel_left (E : GramMateEndpointPair P) :
    E.sampleLabel (FiniteDoubleGap.left E.layout)=
      if E.side 0=0 then .inl E.sampleClass else .inr () := E.sampleLabel_new 0

@[simp] theorem sampleLabel_right (E : GramMateEndpointPair P) :
    E.sampleLabel (FiniteDoubleGap.right E.layout)=
      if E.side 1=0 then .inl E.sampleClass else .inr () := E.sampleLabel_new 1

/-- Every old endpoint has its exact intended sample label, including the
cyclic last-to-first successor and the equal-gap boundary. -/
theorem sampleLabel_old_endpoint (E : GramMateEndpointPair P) (a : GramSampleEndpoint k) :
    E.sampleLabel (gramSampleEndpointIndex (FiniteDoubleGap.old E.layout a.1,a.2))=
      if E.Selected a then .inr () else .inl (gramRawSampleEndpointClass P a) := by
  exact E.toSorted.sampleLabel_old_endpoint _ _ E.gap_class a

/-- New literal endpoint labels are old/fresh according to the boundary
side vector. The common-gap case is forced by incoming-first ordering. -/
theorem sampleLabel_new_endpoint (E : GramMateEndpointPair P) (j t : Fin 2) :
    E.sampleLabel (gramSampleEndpointIndex (FiniteDoubleGap.edgeEquiv E.layout (.inr j),t))=
      if t=E.side j then .inl E.sampleClass else .inr () :=
  E.toSorted.sampleLabel_new_endpoint _ _ E.gap_class j t

theorem sampleLabel_new_state (E : GramMateEndpointPair P) (j t : Fin 2) :
    E.sampleLabel (gramSampleEndpointIndex
      (FiniteDoubleGap.edgeEquiv E.layout (.inr j),gramCorePathSidePerm (E.side j) t))=
      if t=0 then .inl E.sampleClass else .inr () :=
  E.toSorted.sampleLabel_new_state _ _ E.gap_class j t

end GramMateEndpointPair
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `endpoint_pair_section` -/

section

/-! # Literal sections for a general closed original endpoint pair

These are the actual Fin-coordinate sections, including equal gaps.
Only sorted endpoint geometry is used; no clean old block is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
namespace GramMateEndpointPair
variable {k : ℕ} {P : GramRawPairing k}

noncomputable def oldSection (E : GramMateEndpointPair P) (i : Fin k) : Fin (k+2) :=
  E.toSorted.oldSection i

/-- Every unselected original endpoint literally uses the old section. -/
theorem oldSection_of_not_selected (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (ha : ¬E.Selected a) :
    E.oldSection (gramSampleEndpointIndex a)=
      gramSampleEndpointIndex (FiniteDoubleGap.old E.layout a.1,a.2) :=
  E.toSorted.oldSection_of_not_selected a ha

/-- The old state of either inserted endpoint is the same literal old section. -/
theorem oldSection_endpoint (E : GramMateEndpointPair P) (j : Fin 2) :
    E.oldSection (gramSampleEndpointIndex (E.endpoint j))=
      gramSampleEndpointIndex (FiniteDoubleGap.edgeEquiv E.layout (.inr j),E.side j) :=
  E.toSorted.oldSection_endpoint j

/-- The fresh state of each inserted endpoint is literally the old selected endpoint. -/
theorem oldFreshIndex_endpoint (E : GramMateEndpointPair P) (j : Fin 2) :
    gramSampleEndpointIndex (FiniteDoubleGap.old E.layout (E.endpoint j).1,(E.endpoint j).2)=
      gramSampleEndpointIndex (FiniteDoubleGap.edgeEquiv E.layout (.inr j),
        gramCorePathSidePerm (E.side j) 1) :=
  E.toSorted.oldFreshIndex_endpoint j

end GramMateEndpointPair
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `endpoint_pair_relations` -/

section

/-! # Actual generated sample relations of a general closed endpoint pair

Selected original mates stay in the pair. New state-zero mates restore
its old generated class, and the original selected mate joins the one
fresh class. No intrinsic-clean old support is used in either direction.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

@[simp] theorem gramRawSampleEndpointClass_slot {k : ℕ} (P : GramRawPairing k)
    (x : GramWickSlot k) :
    gramRawSampleEndpointClass P (gramSlotEndpoint x)=
      Quotient.mk (gramSampleSetoid P) (gramFactorSample x.1) := by
  rw [gramRawSampleEndpointClass_index,gramSlotEndpoint_index]

namespace GramMateEndpointPair
variable {k : ℕ} {P : GramRawPairing k}

theorem sampleLabel_old_slot (E : GramMateEndpointPair P) (x : GramWickSlot k) :
    E.sampleLabel (gramFactorSample (gramCorePathOldSlot E.layout x).1)=
      if E.Selected (gramSlotEndpoint x) then .inr () else
        .inl (gramRawSampleEndpointClass P (gramSlotEndpoint x)) := by
  obtain ⟨⟨a,u⟩,rfl⟩ := (gramEndpointSlotEquiv k).surjective x
  change E.sampleLabel (gramFactorSample (gramCorePathOldSlot E.layout (gramEndpointSlot a u)).1)=
    if E.Selected (gramSlotEndpoint (gramEndpointSlot a u)) then .inr () else
      .inl (gramRawSampleEndpointClass P (gramSlotEndpoint (gramEndpointSlot a u)))
  rw [gramEndpointSlot_endpoint,←gramSlotEndpoint_index,gramCorePathOldSlot_endpoint]
  exact E.sampleLabel_old_endpoint a

theorem sampleLabel_new_state_slot (E : GramMateEndpointPair P) (j t u : Fin 2) :
    E.sampleLabel (gramFactorSample (gramCorePathNewStateSlot E.layout E.side ((j,t),u)).1)=
      if t=0 then .inl E.sampleClass else .inr () := by
  rw [gramCorePathNewStateSlot_apply,gramCorePathNewSlotEquiv_apply,
    ←gramSlotEndpoint_index,gramCorePathNewSlot_endpoint]
  exact E.sampleLabel_new_state j t

theorem sampleLabel_old_mate (E : GramMateEndpointPair P) (x : GramWickSlot k) :
    E.sampleLabel (gramFactorSample (gramCorePathOldSlot E.layout (P.val x)).1)=
      E.sampleLabel (gramFactorSample (gramCorePathOldSlot E.layout x).1) := by
  rw [E.sampleLabel_old_slot,E.sampleLabel_old_slot]
  have hi := E.selected_mate_iff x
  by_cases hx : E.Selected (gramSlotEndpoint x)
  · rw [ite_eq_left (hi.mpr hx),ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx (hi.mp h)),ite_eq_right hx]
    apply congrArg Sum.inl
    rw [gramRawSampleEndpointClass_slot,gramRawSampleEndpointClass_slot]
    exact @Quotient.sound (Fin k) (gramSampleSetoid P) _ _
      (Relation.EqvGen.rel _ _ (GramSampleStep.mate x))

/-- The upper sample-kernel bound is derived from the original raw mate
rules and the literal boundary writer. -/
theorem sampleSetoid_le_label_kernel (E : GramMateEndpointPair P)
    (π : Equiv.Perm (Fin 2)) :
    gramSampleSetoid (gramCorePathInsert E.layout E.side π P)≤ Setoid.ker E.sampleLabel := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    obtain ⟨y,rfl⟩ := (gramCorePathSlotEquiv E.layout).surjective x
    cases y with
    | inl y =>
      change E.sampleLabel (gramFactorSample
        ((gramCorePathInsert E.layout E.side π P).val (gramCorePathOldSlot E.layout y)).1)=
          E.sampleLabel (gramFactorSample (gramCorePathOldSlot E.layout y).1)
      rw [gramCorePathInsert_old]
      exact E.sampleLabel_old_mate y
    | inr y =>
      obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩ := (gramCorePathNewSlotEquiv E.side).surjective y
      change E.sampleLabel (gramFactorSample
        ((gramCorePathInsert E.layout E.side π P).val
          (gramCorePathNewStateSlot E.layout E.side ((j,t),u))).1)=
            E.sampleLabel (gramFactorSample (gramCorePathNewStateSlot E.layout E.side ((j,t),u)).1)
      rw [gramCorePathInsert_new_state]
      have ht : (gramCorePathNewMate π ((j,t),u)).1.2=t := by
        unfold gramCorePathNewMate
        split_ifs <;> rfl
      simp only [E.sampleLabel_new_state_slot,ht]

noncomputable def newIndex (E : GramMateEndpointPair P) (j t : Fin 2) : Fin (k+2) :=
  gramSampleEndpointIndex
    (FiniteDoubleGap.edgeEquiv E.layout (.inr j),gramCorePathSidePerm (E.side j) t)

def freshSection (E : GramMateEndpointPair P) : Fin (k+2) :=
  gramSampleEndpointIndex
    (FiniteDoubleGap.old E.layout (E.endpoint 0).1,(E.endpoint 0).2)

theorem newIndex_zero (E : GramMateEndpointPair P) (j : Fin 2) :
    E.newIndex j 0=gramSampleEndpointIndex
      (FiniteDoubleGap.edgeEquiv E.layout (.inr j),E.side j) := by
  simp only [newIndex,gramCorePathSidePerm_zero]

/-- This is an actual new mate generator at either old/fresh state. -/
theorem new_state_related (E : GramMateEndpointPair P) 
    (π : Equiv.Perm (Fin 2)) (j t : Fin 2) :
    (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
      (E.newIndex (if j=0 then 1 else 0) t) (E.newIndex j t) := by
  have h := Relation.EqvGen.rel _ _ (GramSampleStep.mate
    (P := gramCorePathInsert E.layout E.side π P)
    (gramCorePathNewStateSlot E.layout E.side ((j,t),0)))
  change (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
    (gramFactorSample ((gramCorePathInsert E.layout E.side π P).val
      (gramCorePathNewStateSlot E.layout E.side ((j,t),0))).1)
    (gramFactorSample (gramCorePathNewStateSlot E.layout E.side ((j,t),0)).1) at h
  rw [gramCorePathInsert_new_state] at h
  by_cases hj : j=0
  · simpa only [gramCorePathNewMate,ite_eq_left hj,gramCorePathNewStateSlot_sample,newIndex] using h
  · simpa only [gramCorePathNewMate,ite_eq_right hj,gramCorePathNewStateSlot_sample,newIndex] using h

/-- All original sample generators lift. In the selected fiber the new
old-state mate supplies the original sample connection. -/
theorem sampleSetoid_oldSection_lift (E : GramMateEndpointPair P)
    (π : Equiv.Perm (Fin 2)) :
    gramSampleSetoid P≤ Setoid.comap E.oldSection
      (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    change (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
      (E.oldSection (gramFactorSample (P.val x).1))
      (E.oldSection (gramFactorSample x.1))
    by_cases hx : E.Selected (gramSlotEndpoint x)
    · obtain ⟨j,hj⟩ := hx
      have he : gramEndpointSlot (E.endpoint j) (gramSlotPort x)=x := by
        rw [hj,gramEndpointSlot_eta]
      have hm := E.mate_endpoint j (gramSlotPort x)
      rw [he] at hm
      rw [←gramSlotEndpoint_index (P.val x),←gramSlotEndpoint_index x,
        hm,←hj,E.oldSection_endpoint,E.oldSection_endpoint]
      simpa only [E.newIndex_zero] using E.new_state_related π j 0
    · have hm : ¬E.Selected (gramSlotEndpoint (P.val x)) :=
        fun h => hx ((E.selected_mate_iff x).mp h)
      rw [←gramSlotEndpoint_index (P.val x),←gramSlotEndpoint_index x,
        E.oldSection_of_not_selected _ hm,E.oldSection_of_not_selected _ hx]
      have hg := Relation.EqvGen.rel _ _ (GramSampleStep.mate
        (P := gramCorePathInsert E.layout E.side π P) (gramCorePathOldSlot E.layout x))
      change (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
        (gramFactorSample ((gramCorePathInsert E.layout E.side π P).val
          (gramCorePathOldSlot E.layout x)).1)
        (gramFactorSample (gramCorePathOldSlot E.layout x).1) at hg
      simpa only [gramCorePathInsert_old,gramCorePathOldSlot_sample] using hg

/-- Both selected original endpoint occurrences represent the one new
fresh class. This relation comes from the actual retained original mate. -/
theorem selected_related_fresh (E : GramMateEndpointPair P) 
    (π : Equiv.Perm (Fin 2)) (a : GramSampleEndpoint k) (ha : E.Selected a) :
    (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
      (gramSampleEndpointIndex (FiniteDoubleGap.old E.layout a.1,a.2)) E.freshSection := by
  obtain ⟨j,rfl⟩ := ha
  fin_cases j
  · exact (gramSampleSetoid _).refl _
  · change (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
      (gramSampleEndpointIndex (FiniteDoubleGap.old E.layout (E.endpoint 1).1,(E.endpoint 1).2)) E.freshSection
    have hm : gramSlotEndpoint (P.val (gramEndpointSlot (E.endpoint 0) 0))=E.endpoint 1 := by
      simpa using E.mate_endpoint 0 0
    have hg := Relation.EqvGen.rel _ _ (GramSampleStep.mate
      (P := gramCorePathInsert E.layout E.side π P)
      (gramCorePathOldSlot E.layout (gramEndpointSlot (E.endpoint 0) 0)))
    change (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
      (gramFactorSample ((gramCorePathInsert E.layout E.side π P).val
        (gramCorePathOldSlot E.layout (gramEndpointSlot (E.endpoint 0) 0))).1)
      (gramFactorSample (gramCorePathOldSlot E.layout (gramEndpointSlot (E.endpoint 0) 0)).1) at hg
    simpa only [gramCorePathInsert_old,gramCorePathOldSlot_sample,hm,
      gramEndpointSlot_endpoint,freshSection] using hg

@[simp] theorem sampleLabel_freshSection (E : GramMateEndpointPair P) :
    E.sampleLabel E.freshSection=.inr () := by
  unfold freshSection
  rw [E.sampleLabel_old_endpoint,ite_eq_left (show E.Selected (E.endpoint 0) from ⟨0,rfl⟩)]

/-- The old section really has the original numerical sample class. -/
@[simp] theorem sampleLabel_oldSection (E : GramMateEndpointPair P) (i : Fin k) :
    E.sampleLabel (E.oldSection i)=.inl (Quotient.mk (gramSampleSetoid P) i) :=
  E.toSorted.sampleLabel_oldSection _ _ E.gap_class i

end GramMateEndpointPair
end EllipsoidFitting.Graph.CompressedLiftGram

end
