import graph.finite.row_slot_substitution_no_return
import graph.finite.involution
import graph.finite.native
import graph.offdiag.schur.singleton.forest_signed_sum
import graph.mp.whole_strip_detector_bound

/-!
# Singleton forest transform

An actual old/fresh carrier and its proved generated-relation law transport all components and all oriented labels. Graph applications prove the carrier, relation and original-mate evaluations themsel
-/

/-! ## `pendant_carrier_transport` -/

section

/-! An actual old/fresh carrier and its proved generated-relation law
transport all components and all oriented labels. Graph applications
prove the carrier, relation and original-mate evaluations themselves. -/
open scoped Classical
namespace EllipsoidFitting.Graph.PendantComponent
variable {V W J : Type*}
section Carrier
variable (rel : V→ V→ Prop) (anchor : J→ V) (s : Setoid W) (E : V⊕J≃W)
  (hrel : ∀x y,s.r (E x) (E y)↔(upperSetoid rel anchor).r x y)

noncomputable def carrierQuotientEquiv : Quotient (upperSetoid rel anchor)≃Quotient s:=
  Quotient.congr E (fun x y=>(hrel x y).symm)

noncomputable def carrierClassEquiv : Quotient s≃Quotient (baseSetoid rel):=
  (carrierQuotientEquiv rel anchor s E hrel).symm.trans (quotientEquiv rel anchor)

@[simp] theorem carrierClassEquiv_mk (x : V⊕J) :
    carrierClassEquiv rel anchor s E hrel (Quotient.mk s (E x))=
      Quotient.mk (baseSetoid rel) (collapse anchor x):=by
  change quotientEquiv rel anchor
    ((carrierQuotientEquiv rel anchor s E hrel).symm (Quotient.mk s (E x)))=_
  have he : (carrierQuotientEquiv rel anchor s E hrel).symm (Quotient.mk s (E x))=
      Quotient.mk (upperSetoid rel anchor) x:=
    (carrierQuotientEquiv rel anchor s E hrel).symm_apply_apply (Quotient.mk _ x)
  rw [he]
  rfl

@[simp] theorem carrierClassEquiv_old (a : V) :
    carrierClassEquiv rel anchor s E hrel (Quotient.mk s (E (.inl a)))=
      Quotient.mk (baseSetoid rel) a:=
  carrierClassEquiv_mk rel anchor s E hrel (.inl a)

@[simp] theorem carrierClassEquiv_fresh (j : J) :
    carrierClassEquiv rel anchor s E hrel (Quotient.mk s (E (.inr j)))=
      Quotient.mk (baseSetoid rel) (anchor j):=
  carrierClassEquiv_mk rel anchor s E hrel (.inr j)

noncomputable def carrierComponentEquiv (a : V) :
    {w : W // s.r (E (.inl a)) w}≃
      Component rel a⊕{j : J // (baseSetoid rel).r a (anchor j)}:=by
  let A : {x : V⊕J // (upperSetoid rel anchor).r (.inl a) x}≃
      {w : W // s.r (E (.inl a)) w}:=
    Equiv.subtypeEquiv E (fun x=>(hrel (.inl a) x).symm)
  exact A.symm.trans (componentFiberEquiv rel anchor a)

include hrel in
theorem carrierComponent_card [Finite V] [Finite J] (a : V) :
    Nat.card {w : W // s.r (E (.inl a)) w}=
      Nat.card (Component rel a)+Nat.card {j : J // (baseSetoid rel).r a (anchor j)}:=by
  rw [Nat.card_congr (carrierComponentEquiv rel anchor s E hrel a),Nat.card_sum]

/-- Literal old/fresh mate evaluations imply conjugacy on every actual
component. No component mate equation is postulated at a graph use. -/
theorem carrierClassEquiv_mate (f : V→ V) (g : J→ J)
    (M₀ : Quotient (baseSetoid rel)→ Quotient (baseSetoid rel))
    (M₁ : Quotient s→ Quotient s)
    (hbase : ∀a,M₀ (Quotient.mk _ a)=Quotient.mk _ (f a))
    (hold : ∀a,M₁ (Quotient.mk _ (E (.inl a)))=Quotient.mk _ (E (.inl (f a))))
    (hfresh : ∀j,M₁ (Quotient.mk _ (E (.inr j)))=Quotient.mk _ (E (.inr (g j))))
    (hanchor : ∀j,M₀ (Quotient.mk _ (anchor j))=Quotient.mk _ (anchor (g j)))
    (q : Quotient s) :
    carrierClassEquiv rel anchor s E hrel (M₁ q)=
      M₀ (carrierClassEquiv rel anchor s E hrel q):=by
  refine Quotient.inductionOn q ?_
  intro w
  obtain ⟨x,rfl⟩:=E.surjective w
  cases x with
  | inl a=>
    rw [hold a,carrierClassEquiv_old rel anchor s E hrel (f a),
      carrierClassEquiv_old rel anchor s E hrel a,hbase a]
  | inr j=>
    rw [hfresh j,carrierClassEquiv_fresh rel anchor s E hrel (g j),
      carrierClassEquiv_fresh rel anchor s E hrel j,hanchor j]

noncomputable def carrierAllLabelsEquiv {S : Type*}
    (M₀ : Quotient (baseSetoid rel)→ Quotient (baseSetoid rel))
    (M₁ : Quotient s→ Quotient s)
    (hM : ∀q,carrierClassEquiv rel anchor s E hrel (M₁ q)=
      M₀ (carrierClassEquiv rel anchor s E hrel q)) :
    FinitePairedInvolution.InvolutionTag M₀ S≃FinitePairedInvolution.InvolutionTag M₁ S:=
  (FinitePairedInvolution.involutionTagTransportEquiv M₁ M₀
    (carrierClassEquiv rel anchor s E hrel) hM).symm

@[simp] theorem carrierAllLabelsEquiv_apply {S : Type*}
    (M₀ : Quotient (baseSetoid rel)→ Quotient (baseSetoid rel))
    (M₁ : Quotient s→ Quotient s)
    (hM : ∀q,carrierClassEquiv rel anchor s E hrel (M₁ q)=
      M₀ (carrierClassEquiv rel anchor s E hrel q))
    (A : FinitePairedInvolution.InvolutionTag M₀ S) (q : Quotient s) :
    (carrierAllLabelsEquiv rel anchor s E hrel M₀ M₁ hM A).val q=
      A.val (carrierClassEquiv rel anchor s E hrel q):=rfl
end Carrier
end EllipsoidFitting.Graph.PendantComponent

end
