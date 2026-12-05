import graph.vertical.initial.source.row_pruning
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Alternating cycle geometry

Actual matching surgery for old-source pruning
-/

/-! ## `matching_surgery` -/

section

/-! # Actual matching surgery for old-source pruning

A fixed old-row pair is isolated by one explicit swap conjugation. The
remaining plain matching and the original entering partner recover every
original mate. Circle coordinates and Hermite colors are not asserted to
survive this surgery; the original colored pairing is recovered exactly.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

abbrev PlainMatching (α : Type*) := Wick.Pairing (id : α → α)

variable {α I L : Type*}

/-- Forget only the color predicate, retaining the exact mate permutation. -/
def forgetColors {color : α → I} (P : Wick.Pairing color) : PlainMatching α :=
  ⟨P.val,P.property.1,fun x hx => P.property.2 x (congrArg color hx)⟩

/-- Swap conjugation preserves a plain matching without preserving its old
Hermite factor colors. -/
noncomputable def swapConjugate (P : PlainMatching α) (a b : α) : PlainMatching α := by
  classical
  let S := Equiv.swap a b
  refine ⟨(S.trans P.val).trans S,?_,?_⟩
  · intro x
    change S (P.val (S (S (P.val (S x)))))=x
    rw [Equiv.swap_apply_self,P.property.1,Equiv.swap_apply_self]
  · intro x
    change S (P.val (S x)) ≠ x
    intro h
    apply P.property.2 (S x)
    have hh := congrArg S h
    simpa only [S,Equiv.swap_apply_self,id_eq] using hh

@[simp] theorem swapConjugate_apply (P : PlainMatching α) (a b x : α) :
    (swapConjugate P a b).val x=Equiv.swap a b (P.val (Equiv.swap a b x)) := rfl

/-- The actual original partner chooses the sole conjugating swap. -/
noncomputable def isolatePair (P : PlainMatching α) (x y : α) : PlainMatching α :=
  swapConjugate P y (P.val x)

theorem isolatePair_left (P : PlainMatching α) (x y : α) (hxy : x ≠ y) :
    (isolatePair P x y).val x=y := by
  have hx : x ≠ P.val x := (P.property.2 x).symm
  have hs : Equiv.swap y (P.val x) x=x := Equiv.swap_apply_of_ne_of_ne hxy hx
  change Equiv.swap y (P.val x) (P.val (Equiv.swap y (P.val x) x))=y
  rw [hs,Equiv.swap_apply_right]

/-- Reuse the actual Wick deletion once the fixed pair has been isolated. -/
noncomputable def contractionRemainder (P : PlainMatching α) (x y : α) (hxy : x ≠ y) :
    Wick.Pairing (fun z : Wick.Remaining x y => (z : α)) :=
  Wick.remove (isolatePair P x y) (isolatePair_left P x y hxy)

/-- Labels constant on the fixed pair survive surgery if they were already
preserved by the original matching. This applies to sample classes only. -/
theorem isolatePair_preserves_label (P : PlainMatching α) (label : α → L)
    (hP : ∀ z,label (P.val z)=label z) (x y : α) (hxy : label y=label x) (z : α) :
    label ((isolatePair P x y).val z)=label z := by
  have hs (w : α) : label (Equiv.swap y (P.val x) w)=label w :=
    Equiv.apply_swap_eq_self (hxy.trans (hP x).symm) w
  change label (Equiv.swap y (P.val x) (P.val (Equiv.swap y (P.val x) z)))=label z
  rw [hs,hP,hs]

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end
