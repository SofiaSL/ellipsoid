import graph.cactus_separator
import graph.cycle_ownership
import graph.parent_pairs
import Mathlib.Algebra.CharP.Two

/-!
# Partition

Starting vertices for components left by a vertex cut
-/

/-! ## `components` -/

section

/-!
# Starting vertices for components left by a vertex cut

A retained connected component contains the original root or a retained
neighbor of a removed vertex. Induction on an actual path from the root proves
this without choosing a spanning tree. Consequently component starting points
cost at most one plus the number of actual boundary incidences of the cut.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.TraceCut

universe u

variable {α : Type u}

abbrev Retained (D : Finset α) := {x : α // x ∉ D}

def retainedStep (R : α → α → Prop) (D : Finset α)
    (x y : Retained D) : Prop := R x.val y.val

def componentSetoid (R : α → α → Prop) (hR : ∀ ⦃x y⦄, R x y → R y x) (D : Finset α) :
    Setoid (Retained D) where
  r := Relation.ReflTransGen (retainedStep R D)
  iseqv := ⟨fun _ => .refl,
    fun h => by
      induction h with
      | refl => exact .refl
      | @tail y z hprev hyz ih =>
          have hzy : retainedStep R D z y := hR hyz
          exact (Relation.ReflTransGen.single hzy).trans ih,
    fun h h' => h.trans h'⟩

abbrev Component (R : α → α → Prop) (hR : ∀ ⦃x y⦄, R x y → R y x) (D : Finset α) :=
  Quotient (componentSetoid R hR D)

/-- A boundary incidence remembers its removed endpoint and retained endpoint. -/
abbrev BoundaryPort (R : α → α → Prop) (D : Finset α) :=
  {p : {x : α // x ∈ D} × Retained D // R p.1.val p.2.val}

/-- Every path from the original root supplies a retained component start,
either the root itself or a neighbor of a removed vertex. -/
theorem exists_component_start {R : α → α → Prop} (D : Finset α) (root : α)
    {x : α} (hpath : Relation.ReflTransGen R root x) (hx : x ∉ D) :
    ∃ a : Retained D,
      (a.val = root ∨ ∃ d ∈ D, R d a.val) ∧
        Relation.ReflTransGen (retainedStep R D) a ⟨x, hx⟩ := by
  classical
  revert hx
  induction hpath with
  | refl =>
    intro hx
    exact ⟨⟨root, hx⟩, Or.inl rfl, .refl⟩
  | @tail y z hprev hyz ih =>
    intro hx
    by_cases hy : y ∈ D
    · exact ⟨⟨z, hx⟩, Or.inr ⟨y, hy, hyz⟩, .refl⟩
    · obtain ⟨a, ha, hreach⟩ := ih hy
      exact ⟨a, ha, hreach.tail hyz⟩

/-- All retained components are covered by the root and actual cut incidences. -/
theorem component_card_le [Finite α] (R : α → α → Prop) (hR : ∀ ⦃x y⦄, R x y → R y x)
    (D : Finset α) (root : α)
    (hconnected : ∀ x, Relation.ReflTransGen R root x) :
    Nat.card (Component R hR D) ≤ 1 + Nat.card (BoundaryPort R D) := by
  classical
  let A := {x : Retained D // x.val = root}
  let f : A ⊕ BoundaryPort R D → Component R hR D :=
    Sum.elim (fun a => Quotient.mk _ a.val) (fun p => Quotient.mk _ p.val.2)
  have hf : Function.Surjective f := by
    intro C
    induction C using Quotient.inductionOn with
    | h x =>
      obtain ⟨a, ha, hreach⟩ := exists_component_start D root (hconnected x.val) x.property
      rcases ha with hroot | ⟨d, hd, hda⟩
      · exact ⟨Sum.inl ⟨a, hroot⟩, Quotient.sound hreach⟩
      · exact ⟨Sum.inr ⟨(⟨d, hd⟩, a), hda⟩, Quotient.sound hreach⟩
  have hA : Nat.card A ≤ 1 := by
    have hinj : Function.Injective (fun _ : A => ()) := by
      intro a b _
      apply Subtype.ext
      apply Subtype.ext
      exact a.property.trans b.property.symm
    simpa using Nat.card_le_card_of_injective (fun _ : A => ()) hinj
  have hcard := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_sum] at hcard
  omega

end EllipsoidFitting.Graph.TraceCut

end
