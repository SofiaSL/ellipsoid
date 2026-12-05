import graph.finite.incidence
import graph.wick.matching_edge_chart

/-!
# Fiber uncut row label

This module collects the following parts, each in its own section:

- `fiber_quotient_equiv`: Original matching components through a genuine two-slot fiber map
- `fiber_row_quotient`: Joining all genuine fibers of a surjective row map recovers precisely its original mate-generated row quotient. The transition matching only moves inside one physical row, so contributes no extra row 
-/

/-! ## `fiber_quotient_equiv` -/

section

/-! # Original matching components through a genuine two-slot fiber map

The image quotient consists of the unchanged two-matching slot components
and the actual empty physical fibers, each kept as its own isolated class.
Both inverse maps use only original slots and the exact fiber matching.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.MatchingFiber
open MatchingEdges FiniteIncidence
variable {X Y : Type*}

abbrev pairSetoid (P Q : Wick.Pairing (id : X→ X)) : Setoid X :=
  matchingSetoid P ⊔ matchingSetoid Q

def imageSetoid (P : Wick.Pairing (id : X→ X)) (f : X→ Y) : Setoid Y :=
  componentSetoid (fun x=>f (P.val x)) f

noncomputable def fiberLabel (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y) (y : Y) :
    Quotient (pairSetoid P Q) ⊕ {y : Y // y∉Set.range f} :=
  if h : y∈Set.range f then Sum.inl (Quotient.mk _ (Classical.choose h)) else Sum.inr ⟨y,h⟩

theorem fiberLabel_image (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y) (x : X) :
    fiberLabel P Q f (f x)=Sum.inl (Quotient.mk (pairSetoid P Q) x) := by
  have hx : f x∈Set.range f := ⟨x,rfl⟩
  rw [fiberLabel,dite_eq_left hx]
  apply congrArg Sum.inl
  have hle : matchingSetoid Q ≤ pairSetoid P Q := le_sup_right
  exact Quotient.sound (hle ((hf _ _).mp (Classical.choose_spec hx)))

theorem pairSetoid_le_image (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y) :
    pairSetoid P Q ≤ Setoid.ker (fun x=>Quotient.mk (imageSetoid P f) (f x)) := by
  apply sup_le
  · intro x y h
    rcases h with h|h
    · exact congrArg (fun x=>Quotient.mk (imageSetoid P f) (f x)) h
    · rw [h]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge y))
  · intro x y h
    exact congrArg (Quotient.mk (imageSetoid P f)) ((hf x y).mpr h)

theorem imageSetoid_le_fiberLabel (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y) :
    imageSetoid P f ≤ Setoid.ker (fiberLabel P Q f) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge x =>
    change fiberLabel P Q f (f (P.val x))=fiberLabel P Q f (f x)
    rw [fiberLabel_image P Q f hf,fiberLabel_image P Q f hf]
    apply congrArg Sum.inl
    have hle : matchingSetoid P ≤ pairSetoid P Q := le_sup_left
    exact Quotient.sound (hle (Or.inr rfl))

end EllipsoidFitting.Graph.MatchingFiber

end

/-! ## `fiber_row_quotient` -/

section

/-! Joining all genuine fibers of a surjective row map recovers precisely
its original mate-generated row quotient. The transition matching only
moves inside one physical row, so contributes no extra row relation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingFiber
open MatchingEdges FiniteIncidence
variable {X Y : Type*}

def rowFiberJoin (P T : Wick.Pairing (id : X→ X)) (f : X→ Y) : Setoid X :=
  pairSetoid P T ⊔ Setoid.ker f

theorem rowFiberJoin_le_image (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hT : ∀x,f (T.val x)=f x) :
    rowFiberJoin P T f≤ Setoid.ker (fun x=>Quotient.mk (imageSetoid P f) (f x)):=by
  apply sup_le
  · apply sup_le
    · intro x y h
      rcases h with h|h
      · exact congrArg (fun x=>Quotient.mk (imageSetoid P f) (f x)) h
      · rw [h]
        exact Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge y))
    · intro x y h
      rcases h with h|h
      · exact congrArg (fun x=>Quotient.mk (imageSetoid P f) (f x)) h
      · rw [h]
        exact congrArg (Quotient.mk (imageSetoid P f)) (hT y)
  · intro x y h
    exact congrArg (Quotient.mk (imageSetoid P f)) h

noncomputable def rowFiberSection (f : X→ Y) (hf : Function.Surjective f) (y : Y) : X:=
  Classical.choose (hf y)

theorem rowFiberSection_spec (f : X→ Y) (hf : Function.Surjective f) (y : Y) :
    f (rowFiberSection f hf y)=y:=Classical.choose_spec (hf y)

noncomputable def rowFiberLabel (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : Function.Surjective f) (y : Y) : Quotient (rowFiberJoin P T f):=
  Quotient.mk _ (rowFiberSection f hf y)

theorem rowFiberLabel_image (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : Function.Surjective f) (x : X) :
    rowFiberLabel P T f hf (f x)=Quotient.mk (rowFiberJoin P T f) x:=by
  apply Quotient.sound
  exact (le_sup_right : Setoid.ker f≤ rowFiberJoin P T f) (rowFiberSection_spec f hf (f x))

theorem imageSetoid_le_rowFiberLabel (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : Function.Surjective f) : imageSetoid P f≤ Setoid.ker (rowFiberLabel P T f hf):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | edge z=>
    change rowFiberLabel P T f hf (f (P.val z))=rowFiberLabel P T f hf (f z)
    rw [rowFiberLabel_image,rowFiberLabel_image]
    exact Quotient.sound ((le_trans le_sup_left le_sup_left : matchingSetoid P≤ rowFiberJoin P T f)
      (Or.inr rfl))

noncomputable def rowFiberQuotientEquiv (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : Function.Surjective f) (hT : ∀x,f (T.val x)=f x) :
    Quotient (rowFiberJoin P T f)≃Quotient (imageSetoid P f) where
  toFun:=Quotient.map f (fun _ _ h=>Quotient.exact (rowFiberJoin_le_image P T f hT h))
  invFun:=Quotient.lift (rowFiberLabel P T f hf) (fun _ _ h=>imageSetoid_le_rowFiberLabel P T f hf h)
  left_inv q:=by
    induction q using Quotient.inductionOn with
    | h x=>exact rowFiberLabel_image P T f hf x
  right_inv q:=by
    induction q using Quotient.inductionOn with
    | h y=>exact congrArg (Quotient.mk (imageSetoid P f)) (rowFiberSection_spec f hf y)

theorem rowFiberQuotient_card [Finite X] [Finite Y]
    (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : Function.Surjective f) (hT : ∀x,f (T.val x)=f x) :
    Nat.card (Quotient (rowFiberJoin P T f))=Nat.card (Quotient (imageSetoid P f)):=
  Nat.card_congr (rowFiberQuotientEquiv P T f hf hT)

end EllipsoidFitting.Graph.MatchingFiber

end
