import graph.vertical.initial.hermite_wick
import graph.vertical.initial.fresh.survival
import graph.vertical.initial.mp_defect
import graph.vertical.root.pair.gram.normal_trace_circles

/-!
# Repeated survival

A repeated initial root cannot be an isolated regular row pair
-/

/-! ## `repeated_survival` -/

section

/-! # A repeated initial root cannot be an isolated regular row pair

Four old slots must consume all four root slots if no third sample-row
occurrence exists. A horizontal source row misses at least one of the two
source endpoints, contradicting that complete pairing. The conclusion is an
actual positive slot in another copy with the same numerical sample label.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapSurvival
open InitialWrapHermite HorizontalSpaceSupport

variable {B : Type*} {d m : ℕ}

abbrev RootAddresses (k : Fin 5) := Σ u : Fin 4,Fin (extraDegree k u)

def sourceRowSlot (τ : B → FramedShape) (k : B → Fin 5) (b : B)
    (q : Fin (τ b).squares) (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    GlobalSlots (copyDegree τ k) :=
  ⟨⟨b,Sum.inl (q,x.1)⟩,x.2⟩

theorem sourceRowSlot_injective (τ : B → FramedShape) (k : B → Fin 5)
    (b : B) (q : Fin (τ b).squares) : Function.Injective (sourceRowSlot τ k b q) := by
  intro x y h
  have hfac := congrArg Sigma.fst h
  have he : Sum.inl (q,x.1)=Sum.inl (q,y.1) := eq_of_heq (Sigma.mk.inj hfac).2
  have hxy : x.1=y.1 := congrArg Prod.snd (Sum.inl.inj he)
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,v⟩
  change x=y at hxy
  subst y
  apply congrArg (fun z : Fin ((τ b).edge q x) => (⟨x,z⟩ : VerticalRootPairGramWick.SourceRowSlots (τ b) q))
  apply Fin.ext
  exact congrArg (fun z : GlobalSlots (copyDegree τ k) => z.2.val) h

/-- Old-old mates in one copy are excluded by the original injective source
labels and by the original Hermite factor colors. -/
theorem source_row_mate_is_root_of_same_copy (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : B) (q : Fin (τ b).squares) (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q)
    (hcopy : (W.val.val (sourceRowSlot τ k b q x)).1.1=b) :
    ∃ z : RootAddresses (k b),W.val.val (sourceRowSlot τ k b q x)=
      rootSlot τ k b z.1 z.2 := by
  have hcoord := W.property (sourceRowSlot τ k b q x)
  have hcolor := W.val.property.2 (sourceRowSlot τ k b q x)
  rcases hm : W.val.val (sourceRowSlot τ k b q x) with ⟨⟨b',f⟩,r⟩
  rw [hm] at hcopy hcoord hcolor
  change b'=b at hcopy
  subst b'
  cases f with
  | inl y =>
    have hs : y.1=q := (s b).injective (congrArg Prod.fst hcoord)
    have hc : y.2=x.1 := (c b).injective (congrArg Prod.snd hcoord)
    have hy : y=(q,x.1) := Prod.ext hs hc
    subst y
    exact False.elim (hcolor rfl)
  | inr u => exact ⟨⟨u,r⟩,rfl⟩

/-- The repeated row in a genuine initial horizontal wrap must occur in a
third positive row occurrence. In a pure sector0 moment this excludes the
regular eight-slot row and forces at least twelve slots; mixed sectors may
instead supply a two-slot root, so the literal positive-slot conclusion is
retained without an unsupported degree claim. -/
theorem repeated_root_has_external_sample_slot (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : B) (hk : k b=0) (hshape : ProperHorizontalShape (τ b))
    (hrepeat : a b ∈ Set.range (s b)) :
    ∃ z : GlobalSlots (copyDegree τ k),
      (copyCoordinate τ a s c i j z.1).1=a b ∧ z.1.1 ≠ b := by
  classical
  obtain ⟨q,hq⟩ := hrepeat
  by_contra hex
  let O := VerticalRootPairGramWick.SourceRowSlots (τ b) q
  let R := RootAddresses (k b)
  have hcopy (x : O) : (W.val.val (sourceRowSlot τ k b q x)).1.1=b := by
    by_contra hne
    apply hex
    refine ⟨W.val.val (sourceRowSlot τ k b q x),?_,hne⟩
    have h := congrArg Prod.fst (W.property (sourceRowSlot τ k b q x))
    exact h.trans hq
  have hroot (x : O) : ∃ z : R,W.val.val (sourceRowSlot τ k b q x)=
      rootSlot τ k b z.1 z.2 :=
    source_row_mate_is_root_of_same_copy τ k a s c i j W b q x (hcopy x)
  let f : O → R := fun x => Classical.choose (hroot x)
  have hf (x : O) : W.val.val (sourceRowSlot τ k b q x)=
      rootSlot τ k b (f x).1 (f x).2 := Classical.choose_spec (hroot x)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply sourceRowSlot_injective τ k b q
    apply W.val.val.injective
    exact (hf x).trans ((congrArg (fun z : R => rootSlot τ k b z.1 z.2) hxy).trans
      (hf y).symm)
  have hO : Fintype.card O=4 := by
    dsimp only [O,VerticalRootPairGramWick.SourceRowSlots]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact degreeFourRows_of_horizontalShape hshape q q.isLt
  have hR : Fintype.card R=4 := by
    dsimp only [R,RootAddresses]
    rw [Fintype.card_sigma]
    simp [extraDegree,hk]
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj,hO.trans hR.symm⟩).2
  rcases ChildTransport.row_endpoint_nonincidence hshape q with hl | hr
  · let z : R := ⟨2,⟨0,by simp [extraDegree,hk]⟩⟩
    obtain ⟨x,hx⟩ := hsurj z
    have he := hf x
    rw [hx] at he
    have hc := congrArg Prod.snd (W.property (sourceRowSlot τ k b q x))
    rw [he] at hc
    change c b (τ b).toShape.left=c b x.1 at hc
    have hcx := (c b).injective hc
    have hh := Nat.zero_lt_of_lt x.2.isLt
    rw [← hcx] at hh
    change 0 < (τ b).edge q 0 at hh
    omega
  · let z : R := ⟨3,⟨0,by simp [extraDegree,hk]⟩⟩
    obtain ⟨x,hx⟩ := hsurj z
    have he := hf x
    rw [hx] at he
    have hc := congrArg Prod.snd (W.property (sourceRowSlot τ k b q x))
    rw [he] at hc
    change c b (τ b).toShape.right=c b x.1 at hc
    have hcx := (c b).injective hc
    have hh := Nat.zero_lt_of_lt x.2.isLt
    rw [← hcx] at hh
    change 0 < (τ b).edge q 1 at hh
    omega

end EllipsoidFitting.Graph.InitialWrapSurvival

end
