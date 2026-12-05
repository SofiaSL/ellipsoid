import graph.two.slot_circle_cycle_recovery
import graph.alternating.matching_slot_frontier
import graph.quartic.paired_cover_code_injective

/-!
# Matching canonical recovery

This module collects the following parts, each in its own section:

- `circle_cycle_extension`: Entered circle-cycle recovery in the unchanged original slot space
- `matching_canonical_recovery`: A terminating canonical alternating decoder on original slots
-/

/-! ## `circle_cycle_extension` -/

section

/-! # Entered circle-cycle recovery in the unchanged original slot space

The endpoint chart is selected from the actual physical matching Q and
shifted so the supplied original entering slot is its zero port. The
record retains original slots. Equality of records recovers every mate
in the genuine P/Q component, including its complete original domain.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots
open MatchingFiber FiniteIncidence
variable {X : Type*} [Fintype X]
noncomputable local instance (Q : Wick.Pairing (id : X→ X)) : Fintype (Edge Q):=Fintype.ofFinite _

omit [Fintype X] in
noncomputable def enteredCircleChart (Q : Wick.Pairing (id : X→ X)) (x : X) : Edge Q×Fin 2≃X:=
  (Equiv.prodCongr (Equiv.refl (Edge Q))
    (Equiv.swap (0 : Fin 2) (((endpointsEquiv Q).symm x).2))).trans (endpointsEquiv Q)

omit [Fintype X] in
theorem enteredCircleChart_zero (Q : Wick.Pairing (id : X→ X)) (x : X) :
    enteredCircleChart Q x (edgeOf Q x,0)=x:=by
  change endpointsEquiv Q (edgeOf Q x,Equiv.swap 0 (((endpointsEquiv Q).symm x).2) 0)=x
  rw [Equiv.swap_apply_left]
  exact (endpointsEquiv Q).apply_symm_apply x

omit [Fintype X] in
theorem enteredCircleChart_edge (Q : Wick.Pairing (id : X→ X)) (x : X) (a : Edge Q×Fin 2) :
    edgeOf Q (enteredCircleChart Q x a)=a.1:=by
  exact edgeOf_endpoint Q _ _

omit [Fintype X] in
theorem enteredCircleChart_symm_edge (Q : Wick.Pairing (id : X→ X)) (x z : X) :
    ((enteredCircleChart Q x).symm z).1=edgeOf Q z:=by
  have h:=enteredCircleChart_edge Q x ((enteredCircleChart Q x).symm z)
  simpa only [Equiv.apply_symm_apply] using h.symm

omit [Fintype X] in
noncomputable def circlePairingInChart (P Q : Wick.Pairing (id : X→ X)) (x : X) : TwoSlotCycle.Pairing (Edge Q):=by
  let e:=enteredCircleChart Q x
  refine ⟨e.trans (P.val.trans e.symm),?_,?_⟩
  · intro z
    change e.symm (P.val (e (e.symm (P.val (e z)))))=z
    rw [Equiv.apply_symm_apply,P.property.1,Equiv.symm_apply_apply]
  · intro z hz
    have hh:=congrArg e hz
    change e (e.symm (P.val (e z)))=e z at hh
    rw [Equiv.apply_symm_apply] at hh
    exact P.property.2 (e z) hh

omit [Fintype X] in
theorem circlePairingInChart_apply (P Q : Wick.Pairing (id : X→ X)) (x : X) (z : Edge Q×Fin 2) :
    (circlePairingInChart P Q x).val z=
      (enteredCircleChart Q x).symm (P.val (enteredCircleChart Q x z)):=rfl

omit [Fintype X] in
theorem circlePairingInChart_setoid (P Q : Wick.Pairing (id : X→ X)) (x : X) :
    TwoSlotCycle.circleSetoid (circlePairingInChart P Q x)=imageSetoid P (edgeOf Q):=by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>
      have hh : (imageSetoid P (edgeOf Q)).r (edgeOf Q (P.val (enteredCircleChart Q x z)))
          (edgeOf Q (enteredCircleChart Q x z)):=
        Relation.EqvGen.rel _ _ (EdgeStep.edge (enteredCircleChart Q x z))
      change (imageSetoid P (edgeOf Q)).r
        ((circlePairingInChart P Q x).val z).1 z.1
      rw [circlePairingInChart_apply,enteredCircleChart_symm_edge]
      simpa only [enteredCircleChart_edge] using hh
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>
      have hh : (TwoSlotCycle.circleSetoid (circlePairingInChart P Q x)).r
          ((circlePairingInChart P Q x).val ((enteredCircleChart Q x).symm z)).1
          (((enteredCircleChart Q x).symm z).1):=
        Relation.EqvGen.rel _ _ (EdgeStep.edge ((enteredCircleChart Q x).symm z))
      change (TwoSlotCycle.circleSetoid (circlePairingInChart P Q x)).r (edgeOf Q (P.val z)) (edgeOf Q z)
      change (TwoSlotCycle.circleSetoid (circlePairingInChart P Q x)).r
        ((circlePairingInChart P Q x).val ((enteredCircleChart Q x).symm z)).1
        (((enteredCircleChart Q x).symm z).1) at hh
      simpa only [circlePairingInChart_apply,Equiv.apply_symm_apply,enteredCircleChart_symm_edge] using hh

noncomputable def originalCircleTargets (n : ℕ) (P Q : Wick.Pairing (id : X→ X)) (x : X) : List X:=
  (TwoSlotCycle.enteredTargets n (circlePairingInChart P Q x) (edgeOf Q x)).map (enteredCircleChart Q x)

omit [Fintype X] in
theorem originalCircleTargets_length (n : ℕ) (P Q : Wick.Pairing (id : X→ X)) (x : X) :
    (originalCircleTargets n P Q x).length=n:=by
  rw [originalCircleTargets,List.length_map,TwoSlotCycle.enteredTargets_length]

theorem original_circle_record_ext (n : ℕ) (P G Q : Wick.Pairing (id : X→ X)) (x : X)
    (hP : (quotientPhysicalSupport (imageSetoid P (edgeOf Q)) (Quotient.mk _ (edgeOf Q x))).card=n+2)
    (hG : (quotientPhysicalSupport (imageSetoid G (edgeOf Q)) (Quotient.mk _ (edgeOf Q x))).card=n+2)
    (hentry : P.val x=G.val x)
    (hcode : originalCircleTargets n P Q x=originalCircleTargets n G Q x)
    (z : X) (hz : (pairSetoid P Q).r z x) : P.val z=G.val z:=by
  let e:=enteredCircleChart Q x
  have hPc : (quotientPhysicalSupport (TwoSlotCycle.circleSetoid (circlePairingInChart P Q x))
      (Quotient.mk _ (edgeOf Q x))).card=n+2:=by
    rw [circlePairingInChart_setoid]
    exact hP
  have hGc : (quotientPhysicalSupport (TwoSlotCycle.circleSetoid (circlePairingInChart G Q x))
      (Quotient.mk _ (edgeOf Q x))).card=n+2:=by
    rw [circlePairingInChart_setoid]
    exact hG
  have he : (circlePairingInChart P Q x).val (edgeOf Q x,0)=
      (circlePairingInChart G Q x).val (edgeOf Q x,0):=by
    rw [circlePairingInChart_apply,circlePairingInChart_apply,enteredCircleChart_zero,hentry]
  have hc : TwoSlotCycle.enteredTargets n (circlePairingInChart P Q x) (edgeOf Q x)=
      TwoSlotCycle.enteredTargets n (circlePairingInChart G Q x) (edgeOf Q x):=by
    have hh:=congrArg (fun L : List X=>L.map e.symm) hcode
    simpa only [e,originalCircleTargets,List.map_map,Function.comp_def,Equiv.symm_apply_apply,List.map_id_fun',id_eq] using hh
  have hf (a b : X) : edgeOf Q a=edgeOf Q b ↔ (matchingSetoid Q).r a b:=Quotient.eq
  have hr:=Quotient.exact (pairSetoid_le_image P Q (edgeOf Q) hf hz)
  have hz' : (TwoSlotCycle.circleSetoid (circlePairingInChart P Q x)).r (e.symm z).1 (edgeOf Q x):=by
    rw [circlePairingInChart_setoid]
    simpa only [e,enteredCircleChart_symm_edge] using hr
  have hh:=TwoSlotCycle.entered_circle_record_ext n (circlePairingInChart P Q x)
    (circlePairingInChart G Q x) (edgeOf Q x) hPc hGc he hc (e.symm z) hz'
  have heq:=congrArg e hh
  simpa only [e,circlePairingInChart_apply,Equiv.apply_symm_apply] using heq

/-- Local original-mate recovery identifies the entire unchanged component domain. -/
theorem original_component_domain_eq (P G Q : Wick.Pairing (id : X→ X)) (x : X)
    (h : ∀z,(pairSetoid P Q).r z x→ P.val z=G.val z) :
    circleClassSlots P Q x=circleClassSlots G Q x:=by
  let F : X→ Prop:=fun z=>(pairSetoid P Q).r z x
  have hPz (z : X) : F (P.val z) ↔ F z:=by
    have hh : (pairSetoid P Q).r (P.val z) z:=(le_sup_left : matchingSetoid P≤ pairSetoid P Q) (Or.inr rfl)
    exact ⟨fun hz=>(pairSetoid P Q).trans ((pairSetoid P Q).symm hh) hz,
      fun hz=>(pairSetoid P Q).trans hh hz⟩
  have hGz (z : X) : F (G.val z) ↔ F z:=by
    constructor
    · intro hz
      have he : P.val (G.val z)=z:=(h (G.val z) hz).trans (G.property.1 z)
      exact he ▸ ((hPz (G.val z)).mpr hz)
    · intro hz
      rw [←h z hz]
      exact (hPz z).mpr hz
  have hQz (z : X) : F (Q.val z) ↔ F z:=by
    have hh : (pairSetoid P Q).r (Q.val z) z:=(le_sup_right : matchingSetoid Q≤ pairSetoid P Q) (Or.inr rfl)
    exact ⟨fun hz=>(pairSetoid P Q).trans ((pairSetoid P Q).symm hh) hz,
      fun hz=>(pairSetoid P Q).trans hh hz⟩
  let S : Setoid X:={
    r:=fun a b=>(F a↔F b) ∧ (F b→(pairSetoid G Q).r a b)
    iseqv:=by
      refine ⟨fun a=>⟨Iff.rfl,fun _=>(pairSetoid G Q).refl a⟩,?_,?_⟩
      · intro a b hab
        exact ⟨hab.1.symm,fun ha=>(pairSetoid G Q).symm (hab.2 (hab.1.mp ha))⟩
      · intro a b c hab hbc
        exact ⟨hab.1.trans hbc.1,fun hc=>(pairSetoid G Q).trans
          (hab.2 (hbc.1.mpr hc)) (hbc.2 hc)⟩ }
  have hPS : matchingSetoid P≤ S:=by
    intro a b hab
    rcases hab with rfl|rfl
    · exact S.refl _
    · refine ⟨hPz b,?_⟩
      intro hb
      rw [h b hb]
      exact (le_sup_left : matchingSetoid G≤ pairSetoid G Q) (Or.inr rfl)
  have hQS : matchingSetoid Q≤ S:=by
    intro a b hab
    rcases hab with rfl|rfl
    · exact S.refl _
    · exact ⟨hQz b,fun _=>(le_sup_right : matchingSetoid Q≤ pairSetoid G Q) (Or.inr rfl)⟩
  have hle : pairSetoid G Q≤ Setoid.ker F:=by
    apply sup_le
    · intro a b hab
      rcases hab with rfl|rfl
      · rfl
      · exact propext (hGz b)
    · intro a b hab
      rcases hab with rfl|rfl
      · rfl
      · exact propext (hQz b)
  apply Finset.ext
  intro z
  simp only [circleClassSlots,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hz
    exact ((sup_le hPS hQS) hz).2 ((pairSetoid P Q).refl x)
  · intro hz
    have hh:=hle hz
    change F z=F x at hh
    exact hh.mpr ((pairSetoid P Q).refl x)

theorem original_circle_update_eq (P G Q : Wick.Pairing (id : X→ X)) (x : X) (K : Finset X)
    (h : ∀z,(pairSetoid P Q).r z x→ P.val z=G.val z) :
    circleUpdate P Q K x=circleUpdate G Q K x:=by
  rw [circleUpdate,circleUpdate,original_component_domain_eq P G Q x h]

end AlternatingSlots
end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_canonical_recovery` -/

section

/-! # A terminating canonical alternating decoder on original slots

Every choice of a new frontier depends only on the already recovered
original domain. The initial record contains genuine anchor mates.
A quartic step records one other original mate; a circle step records
its actual continuation length and the exact entered-cycle address list.
The process terminates after at most the number of original slots. This
is a raw reconstruction theorem, with no assertion that its address
profile is bounded by a defect or that root records are free.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical
open MatchingFiber FiniteIncidence
variable {X R : Type*} [Fintype X] [Fintype R]
noncomputable local instance (Q : Wick.Pairing (id : X→ X)) : Fintype (Edge Q):=Fintype.ofFinite _

structure Data (X R : Type*) [Fintype X] [Fintype R] where
  row : X→ R
  angular : Wick.Pairing (id : X→ X)
  circle : Wick.Pairing (id : X→ X)
  badRows : Finset R
  chart : ∀r,r∉badRows→ QuarticRowPort≃{x : X //row x=r}
  chart_flip : ∀r hr p,(chart r hr (quarticRowPortFlip p)).val=angular.val (chart r hr p).val

noncomputable def anchors (D : Data X R) : Finset X:=Finset.univ.filter (fun x=>D.row x∈D.badRows)

def Valid (D : Data X R) (P : Wick.Pairing (id : X→ X)) : Prop:=
  ∀x,D.row x∉D.badRows→ P.val (D.angular.val x)=D.angular.val (P.val x)

def Covered (D : Data X R) : Prop:=
  ∀y : X,∃a∈anchors D,(Setoid.ker D.row ⊔ matchingSetoid D.circle).r a y

noncomputable def otherEntry (D : Data X R) (x : X) (hr : D.row x∉D.badRows) : X:=
  (D.chart (D.row x) hr (quarticRowPortShift ((D.chart (D.row x) hr).symm ⟨x,rfl⟩) (1,0))).val

theorem row_extension (D : Data X R) (P G : Wick.Pairing (id : X→ X))
    (hP : Valid D P) (hG : Valid D G) (x : X) (hr : D.row x∉D.badRows)
    (hentry : P.val x=G.val x) (hother : P.val (otherEntry D x hr)=G.val (otherEntry D x hr))
    (z : X) (hz : D.row z=D.row x) : P.val z=G.val z:=by
  let e:=D.chart (D.row x) hr
  let p:=e.symm ⟨x,rfl⟩
  let a : QuarticRowPort→ X:=fun u=>(e (quarticRowPortShift p u)).val
  have h0 : a (0,0)=x:=by
    dsimp only [a]
    rw [quarticRowPortShift_zero]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,rfl⟩)
  have h1 : a (1,0)=otherEntry D x hr:=rfl
  have hflip (u : QuarticRowPort) : a (quarticRowPortFlip u)=D.angular.val (a u):=by
    dsimp only [a]
    rw [quarticRowPortShift_flip]
    exact D.chart_flip _ hr _
  have hPa (u : QuarticRowPort) : P.val (a (quarticRowPortFlip u))=D.angular.val (P.val (a u)):=by
    rw [hflip]
    apply hP
    change D.row (e (quarticRowPortShift p u)).val∉D.badRows
    rw [(e (quarticRowPortShift p u)).property]
    exact hr
  have hGa (u : QuarticRowPort) : G.val (a (quarticRowPortFlip u))=D.angular.val (G.val (a u)):=by
    rw [hflip]
    apply hG
    change D.row (e (quarticRowPortShift p u)).val∉D.badRows
    rw [(e (quarticRowPortShift p u)).property]
    exact hr
  have hall (u : QuarticRowPort) : P.val (a u)=G.val (a u):=by
    rcases u with ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · change P.val (a (0,0))=G.val (a (0,0))
      rw [h0]
      exact hentry
    · exact (hPa (0,0)).trans ((congrArg D.angular.val (by simpa only [h0] using hentry)).trans (hGa (0,0)).symm)
    · change P.val (a (1,0))=G.val (a (1,0))
      rw [h1]
      exact hother
    · exact (hPa (1,0)).trans ((congrArg D.angular.val (by simpa only [h1] using hother)).trans (hGa (1,0)).symm)
  let u:=(quarticRowPortShift p).symm (e.symm ⟨z,hz⟩)
  have hu : a u=z:=by
    dsimp only [a,u]
    rw [Equiv.apply_symm_apply]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  exact hu ▸ hall u

noncomputable def circleSize (P Q : Wick.Pairing (id : X→ X)) (x : X) : ℕ:=
  (quotientPhysicalSupport (imageSetoid P (edgeOf Q)) (Quotient.mk _ (edgeOf Q x))).card

theorem circleSize_ge_two_of_frontier (P Q : Wick.Pairing (id : X→ X)) (K : Finset X)
    (hK : MateClosed P K) (x : X) (hx : x∈K) (hq : Q.val x∉K) : 2≤ circleSize P Q x:=by
  let : Fintype (Edge Q):=Fintype.ofFinite _
  have hpos : 0< circleSize P Q x:=Finset.card_pos.mpr (quotientPhysicalSupport_nonempty _ _)
  by_contra hn
  have hc : circleSize P Q x=1:=by omega
  have hs:= (quotientPhysicalSupport_card_one_iff (imageSetoid P (edgeOf Q)) (edgeOf Q x)).mp hc
  have hm : edgeOf Q (P.val x)=edgeOf Q x:=hs _ (Relation.EqvGen.rel _ _ (EdgeStep.edge x))
  rcases (edgeOf_eq_iff Q (P.val x) x).mp hm with hh|hh
  · exact P.property.2 x hh
  · exact hq (hh ▸ hK x hx)

noncomputable def frontier (D : Data X R) (hD : Covered D) (K : Finset X)
    (hA : anchors D⊆K) (hK : K≠Finset.univ) : X×X:=
  let h:=exists_original_frontier D.circle D.row (anchors D) K hA hD hK
  (Classical.choose h,Classical.choose (Classical.choose_spec h).2)

theorem frontier_spec (D : Data X R) (hD : Covered D) (K : Finset X)
    (hA : anchors D⊆K) (hK : K≠Finset.univ) :
    (frontier D hD K hA hK).1∈K ∧ (frontier D hD K hA hK).2∉K ∧
      (D.row (frontier D hD K hA hK).1=D.row (frontier D hD K hA hK).2 ∨
       (frontier D hD K hA hK).2=D.circle.val (frontier D hD K hA hK).1):=by
  let h:=exists_original_frontier D.circle D.row (anchors D) K hA hD hK
  exact ⟨(Classical.choose_spec h).1,Classical.choose_spec (Classical.choose_spec h).2⟩

omit [Fintype R] in
theorem row_update_eq (P G : Wick.Pairing (id : X→ X)) (f : X→ R) (K : Finset X) (r : R)
    (h : ∀z,f z=r→ P.val z=G.val z) : rowUpdate P f K r=rowUpdate G f K r:=by
  change K∪initial P (Finset.univ.filter (fun z=>f z=r))=
    K∪initial G (Finset.univ.filter (fun z=>f z=r))
  rw [initial_eq_of_known_mates P G _ (fun z hz=>h z (Finset.mem_filter.mp hz).2)]

omit [Fintype R] in
theorem row_update_mates_eq (P G : Wick.Pairing (id : X→ X)) (f : X→ R) (K : Finset X) (r : R)
    (hK : ∀z∈K,P.val z=G.val z) (h : ∀z,f z=r→ P.val z=G.val z) :
    ∀z∈rowUpdate P f K r,P.val z=G.val z:=by
  intro z hz
  rcases Finset.mem_union.mp hz with hz|hz
  · exact hK z hz
  · exact initial_mates_eq P G _ (fun y hy=>h y (Finset.mem_filter.mp hy).2) z hz

end Canonical
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots

end
