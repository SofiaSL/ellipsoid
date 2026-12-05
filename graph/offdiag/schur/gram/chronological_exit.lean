import graph.offdiag.schur.clean.partner_transport
import Mathlib.Data.Finset.Max

/-!
# Chronological exit

Literal chronological neighbors on the original finite open Gram walks. Fixed-side continuation keeps the actual copy and changes its original index by exactly one at each step. A nonempty closed path
-/

/-! ## `chronology` -/

section

/-! Literal chronological neighbors on the original finite open Gram
walks. Fixed-side continuation keeps the actual copy and changes its
original index by exactly one at each step. A nonempty closed path is
therefore impossible; no acyclicity assumption is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type} {N : ℕ}

noncomputable def gramChronologicalNeighbor (l : I→ℕ) (a : OriginalGramEdge l)
    (t : Fin 2) : Option (OriginalGramEdge l) :=
  if t=0 then
    if h : 0< a.2.val then some ⟨a.1,⟨a.2.val-1,by have hh:=a.2.isLt;omega⟩⟩ else none
  else
    if h : a.2.val+1< l a.1 then some ⟨a.1,⟨a.2.val+1,h⟩⟩ else none

theorem gramChronologicalNeighbor_spec (l : I→ℕ) (a b : OriginalGramEdge l) (t : Fin 2)
    (h : gramChronologicalNeighbor l a t=some b) :
    b.1=a.1 ∧ if t=0 then b.2.val+1=a.2.val else b.2.val=a.2.val+1 := by
  by_cases ht : t=0
  · simp only [gramChronologicalNeighbor,ite_eq_left ht] at h
    split_ifs at h with hi
    · have he:=Option.some.inj h
      subst b
      refine ⟨rfl,?_⟩
      rw [ite_eq_left ht]
      dsimp only
      omega
  · simp only [gramChronologicalNeighbor,ite_eq_right ht] at h
    split_ifs at h with hi
    · have he:=Option.some.inj h
      subst b
      exact ⟨rfl,by rw [ite_eq_right ht]⟩

theorem gramChronologicalNeighbor_ne (l : I→ℕ) (a b : OriginalGramEdge l) (t : Fin 2)
    (h : gramChronologicalNeighbor l a t=some b) : b≠a := by
  intro he
  subst b
  have hs:=(gramChronologicalNeighbor_spec l a a t h).2
  split_ifs at hs <;> omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
