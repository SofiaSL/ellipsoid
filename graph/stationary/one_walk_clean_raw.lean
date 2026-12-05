import graph.stationary.source_terminal_singleton_labels
import graph.stationary.source
import graph.offdiag.gram.core.source_root_slices

/-!
# One walk clean raw

The terminal generated singleton determines one genuine boundary orientation and a proper original-color raw restriction, including an empty lower path. Boundary attachment exhaustion is literal sourc
-/

/-! ## `source_terminal_singleton_classification` -/

section

/-! The terminal generated singleton determines one genuine boundary
orientation and a proper original-color raw restriction, including an
empty lower path. Boundary attachment exhaustion is literal source data;
the local mate law and raw reconstruction are consequences. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F R C : Type} {n d m : ℕ}
section Classification
variable (r : F→ℕ) (a : F→ R⊕Fin 2) (fc : F→ C) (U : Setoid C)
  (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
  (ha : ∀u,a (b u)=.inr (1 : Fin 2))
  (hex : ∀f,a f=.inr (1 : Fin 2)→ f∈Set.range b)
  (Q : RawPairing r (n+1)) (Y : NumericalLabels r a fc U (n+1) Q d m)
  (hsingle : ∀v,(rowSetoid r a (n+1) Q).r v
    (terminalRowEquiv R n (.inr (0 : Fin 1)))→ v=terminalRowEquiv R n (.inr (0 : Fin 1)))
  (hdistinct : Y.2 (Quotient.mk _ (.inl (fc (b 0))))≠Y.2 (Quotient.mk _ (.inl (fc (b 1)))))

include ha hex hsingle in
theorem terminalActualLocalMate_exists (z : GramWickSlot 1) :
    ∃w : GramWickSlot 1,Q.val (terminalSlotEquiv r b hb (Equiv.refl _) (.inr z))=
      terminalSlotEquiv r b hb (Equiv.refl _) (.inr w):=by
  have hr:=rowSetoid_mate r a (n+1) Q (terminalSlotEquiv r b hb (Equiv.refl _) (.inr z))
  rw [terminalSlotRow_new r a b hb ha (Equiv.refl _)] at hr
  have hm:=hsingle _ hr
  obtain ⟨v,hv⟩:=(terminalSlotEquiv r b hb (Equiv.refl _)).surjective
    (Q.val (terminalSlotEquiv r b hb (Equiv.refl _) (.inr z)))
  cases v with
  | inr w=>exact ⟨w,hv.symm⟩
  | inl w=>
    rw [←hv,terminalSlotRow_old r a b hb ha hex (Equiv.refl _)] at hm
    have hh:=(terminalRowEquiv R n).injective hm
    cases hh

private theorem terminalActualOutgoing_injective : Function.Injective
    (terminalBoundarySlot r b hb (n+1)):=by
  intro u v h
  have hh:=congrArg (fun z : GlobalSlots (degree r (n+1))=>z.1) h
  change Sum.inl (b u)=Sum.inl (b v) at hh
  exact b.injective (Sum.inl.inj hh)

include hdistinct in
private theorem terminalActualOutgoing_values_injective : Function.Injective
    (fun u : Fin 2=>Y.2 (Quotient.mk _
      (factorCircle fc (n+1) (terminalBoundarySlot r b hb (n+1) u).1))):=by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (hdistinct h)
  · exact False.elim (hdistinct h.symm)
  · rfl

include hdistinct in
private theorem terminalActualOutgoing_mate_ne_outgoing (u v : Fin 2) :
    Q.val (terminalBoundarySlot r b hb (n+1) u)≠terminalBoundarySlot r b hb (n+1) v:=by
  intro h
  have hc:=congrArg Y.2 (Quotient.sound (circleSetoid_mate r fc (n+1) U Q
    (terminalBoundarySlot r b hb (n+1) u)))
  rw [h] at hc
  have huv:=terminalActualOutgoing_values_injective r a fc U b hb Q Y hdistinct hc
  apply Q.property.2 (terminalBoundarySlot r b hb (n+1) u)
  rw [h,huv]

include ha hex hsingle hdistinct in
theorem terminalActualOutgoingMate_exists (u : Fin 2) :
    ∃v : Fin 2,Q.val (terminalBoundarySlot r b hb (n+1) u)=
      gramSlot r (gramIncomingSlot (Fin.last n) v):=by
  have hl:=terminalActualLocalMate_exists r a b hb ha hex Q hsingle (gramOutgoingSlot 0 u)
  rw [terminalSlotEquiv_new_outgoing] at hl
  obtain ⟨z,hz⟩:=hl
  obtain ⟨⟨⟨j,t⟩,v⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  have hj : j=0:=Subsingleton.elim _ _
  subst j
  fin_cases t
  · change Q.val (terminalBoundarySlot r b hb (n+1) u)=
      terminalSlotEquiv r b hb (Equiv.refl _) (.inr (gramOutgoingSlot 0 v)) at hz
    rw [terminalSlotEquiv_new_outgoing] at hz
    exact False.elim (terminalActualOutgoing_mate_ne_outgoing r a fc U b hb Q Y hdistinct u v hz)
  · change Q.val (terminalBoundarySlot r b hb (n+1) u)=
      terminalSlotEquiv r b hb (Equiv.refl _) (.inr (gramIncomingSlot 0 v)) at hz
    rw [terminalSlotEquiv_new_incoming] at hz
    exact ⟨v,hz⟩

noncomputable def terminalActualPortMap (u : Fin 2) : Fin 2:=
  Classical.choose (terminalActualOutgoingMate_exists r a fc U b hb ha hex Q Y hsingle hdistinct u)

theorem terminalActualPortMap_mate (u : Fin 2) :
    Q.val (terminalBoundarySlot r b hb (n+1) u)=
      gramSlot r (gramIncomingSlot (Fin.last n)
        (terminalActualPortMap r a fc U b hb ha hex Q Y hsingle hdistinct u)):=
  Classical.choose_spec (terminalActualOutgoingMate_exists r a fc U b hb ha hex Q Y hsingle hdistinct u)

noncomputable def terminalActualPortEquiv : Equiv.Perm (Fin 2):=
  Equiv.ofBijective (terminalActualPortMap r a fc U b hb ha hex Q Y hsingle hdistinct)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro u v h
      have hm : Q.val (terminalBoundarySlot r b hb (n+1) u)=
          Q.val (terminalBoundarySlot r b hb (n+1) v):=by
        rw [terminalActualPortMap_mate r a fc U b hb ha hex Q Y hsingle hdistinct u,
          terminalActualPortMap_mate r a fc U b hb ha hex Q Y hsingle hdistinct v,h]
      exact terminalActualOutgoing_injective r b hb (Q.val.injective hm),rfl⟩)

theorem terminalActualPortEquiv_reverse_mate (u : Fin 2) :
    Q.val (gramSlot r (gramIncomingSlot (Fin.last n) u))=
      terminalBoundarySlot r b hb (n+1)
        ((terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct).symm u):=by
  let E:=terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct
  have h:=terminalActualPortMap_mate r a fc U b hb ha hex Q Y hsingle hdistinct (E.symm u)
  change Q.val (terminalBoundarySlot r b hb (n+1) (E.symm u))=
    gramSlot r (gramIncomingSlot (Fin.last n) (E (E.symm u))) at h
  rw [E.apply_symm_apply] at h
  rw [←h]
  exact Q.property.1 _

theorem terminalActualPortEquiv_local_mates (z : GramWickSlot 1) :
    Q.val (terminalSlotEquiv r b hb (terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct) (.inr z))=
      terminalSlotEquiv r b hb (terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct)
        (.inr (gramOneLoopRawPairing.val z)):=by
  let E:=terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  have hj : j=0:=Subsingleton.elim _ _
  subst j
  fin_cases t
  · change Q.val (terminalSlotEquiv r b hb E (.inr (gramOutgoingSlot 0 u)))=
      terminalSlotEquiv r b hb E (.inr (gramOneLoopRawPairing.val (gramOutgoingSlot 0 u)))
    rw [terminalSlotEquiv_new_outgoing,gramOneLoopRawPairing_outgoing,terminalSlotEquiv_new_incoming]
    have h:=terminalActualPortMap_mate r a fc U b hb ha hex Q Y hsingle hdistinct (E.symm u)
    change Q.val (terminalBoundarySlot r b hb (n+1) (E.symm u))=
      gramSlot r (gramIncomingSlot (Fin.last n) (E (E.symm u))) at h
    rw [E.apply_symm_apply] at h
    exact h
  · change Q.val (terminalSlotEquiv r b hb E (.inr (gramIncomingSlot 0 u)))=
      terminalSlotEquiv r b hb E (.inr (gramOneLoopRawPairing.val (gramIncomingSlot 0 u)))
    rw [terminalSlotEquiv_new_incoming,gramOneLoopRawPairing_incoming,terminalSlotEquiv_new_outgoing]
    exact terminalActualPortEquiv_reverse_mate r a fc U b hb ha hex Q Y hsingle hdistinct u

noncomputable def terminalActualErasedRaw : RawPairing r n:=
  terminalRestrictedRaw r b hb (terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct) Q
    (terminalActualPortEquiv_local_mates r a fc U b hb ha hex Q Y hsingle hdistinct)

theorem terminalActualErasedRaw_rebuild :
    terminalRawInsert r b hb (terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct)
      (terminalActualErasedRaw r a fc U b hb ha hex Q Y hsingle hdistinct)=Q:=
  terminalRestrictedRaw_rebuild r b hb _ Q _
end Classification
end EllipsoidFitting.Graph.StationaryGramSource

end
