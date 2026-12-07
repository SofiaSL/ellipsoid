import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Bipartite incidence graphs

The incidence graph of a family of finite sets `F : β → Finset α` has vertex set `α ⊕ β`,
with `inl S` adjacent to `inr b` exactly when `S ∈ F b`. Its edges are the incidences
`Σ b, F b`.
-/

namespace EllipsoidFitting.Graph

/-- The bipartite incidence graph of a family of finite sets. -/
def bipartiteIncidenceGraph {α β : Type*} (F : β → Finset α) : SimpleGraph (α ⊕ β) where
  Adj u v := match u,v with
    | .inl S,.inr b => S∈F b
    | .inr b,.inl S => S∈F b
    | _,_ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u; cases u <;> exact id⟩

section
variable {α β : Type*} (F : β → Finset α)

@[simp] theorem bipartiteIncidenceGraph_adj_inl_inr (S : α) (b : β) :
    (bipartiteIncidenceGraph F).Adj (.inl S) (.inr b) ↔ S∈F b := Iff.rfl

@[simp] theorem bipartiteIncidenceGraph_adj_inr_inl (S : α) (b : β) :
    (bipartiteIncidenceGraph F).Adj (.inr b) (.inl S) ↔ S∈F b := Iff.rfl

@[simp] theorem bipartiteIncidenceGraph_adj_inl_inl (S T : α) :
    (bipartiteIncidenceGraph F).Adj (.inl S) (.inl T) ↔ False := Iff.rfl

@[simp] theorem bipartiteIncidenceGraph_adj_inr_inr (b c : β) :
    (bipartiteIncidenceGraph F).Adj (.inr b) (.inr c) ↔ False := Iff.rfl

end

/-- The edges of an incidence graph are exactly its incidences. -/
noncomputable def bipartiteIncidenceEdgeEquiv {α β : Type*} (F : β → Finset α) :
    (Σ b, F b) ≃ (bipartiteIncidenceGraph F).edgeSet := by
  classical
  let f : (Σ b, F b) → (bipartiteIncidenceGraph F).edgeSet :=
    fun x => ⟨s(.inl x.2.val,.inr x.1),x.2.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨b,⟨S,hS⟩⟩ ⟨c,⟨T,hT⟩⟩ h
    have he := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with ⟨hST,hbc⟩|⟨hbad,_⟩
    · cases Sum.inr.inj hbc
      cases Sum.inl.inj hST
      rfl
    · cases hbad
  · rintro ⟨⟨u|u,v|v⟩,h⟩
    · contradiction
    · exact ⟨⟨v,⟨u,h⟩⟩,rfl⟩
    · refine ⟨⟨u,⟨v,h⟩⟩,?_⟩
      apply Subtype.ext
      exact Sym2.eq_swap
    · contradiction

end EllipsoidFitting.Graph
