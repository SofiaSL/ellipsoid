import graph.minimal
import graph.horizontal.interval_labels

/-!
# Centered collision survivors

This module collects the following parts, each in its own section:

- `collision_marks`: One actual collision mark per surviving residual copy
- `centered_collision_survivors`: Literal partially centered survivors force the actual minimal deficit
-/

/-! ## `collision_marks` -/

section

/-!
# One actual collision mark per surviving residual copy

The marks are chosen from the literal nonfresh label equalities. Their total
support is at most the number of residual copies. The minimal quotient then
has an actual S step in each copy, so all further identifications spend only
the deficit above the required trace order.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

open HorizontalInterval

abbrev LiteralCollisionMark {K : ℕ} (τ : Fin K → BipartiteShape) :=
  (SquareOccurrence τ × SquareOccurrence τ) ⊕ (CircleOccurrence τ × CircleOccurrence τ)

/-- The actual equality and its literal interval location. The prescribed
source-right/first-tail-left boundary is excluded from circle marks. -/
def LiteralCollisionMark.RealizedIn {K : ℕ} {τ : Fin K → BipartiteShape}
    (a : LiteralCollisionMark τ) (p : TraceOverlapPattern τ) (i n j : Fin K) : Prop :=
  match a with
  | .inl (u,v) => u.1=i ∧ i < v.1 ∧ v.1 ≤ j ∧ p.square.r u v
  | .inr (u,v) => u.1=i ∧ i < v.1 ∧ v.1 ≤ j ∧ p.circle.r u v ∧
      (u.2≠(τ u.1).right ∨ v.1≠n ∨ v.2≠(τ v.1).left)

theorem exists_literal_mark_of_interval_nonfresh {K : ℕ}
    {τ : Fin K → BipartiteShape} {p : TraceOverlapPattern τ} {i n j : Fin K}
    (h : IntervalNonfresh p i n j) :
    ∃ a : LiteralCollisionMark τ, a.RealizedIn p i n j := by
  obtain ⟨r,hir,hrj,hc⟩ := h
  rcases hc with ⟨a,b,he⟩ | ⟨a,b,he,hbad⟩
  · exact ⟨.inl (⟨i,a⟩,⟨r,b⟩),rfl,hir,hrj,he⟩
  · exact ⟨.inr (⟨i,a⟩,⟨r,b⟩),rfl,hir,hrj,he,hbad⟩

variable {K : ℕ} {τ : Fin K → BipartiteShape} {p : TraceOverlapPattern τ}
  {C : Type*} [Fintype C] {copy : Fin K → C} {i n j : C → Fin K}
  {mark : C → LiteralCollisionMark τ}
  {hmark : ∀ c, (mark c).RealizedIn p (i c) (n c) (j c)}
  {hcopy : ∀ c r, i c ≤ r → r ≤ j c → copy r=c}

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

end

/-! ## `centered_collision_survivors` -/

section

/-!
# Literal partially centered survivors force the actual minimal deficit

The externally paired alternative is derived from the actual surviving
partially centered Wick groups. No crossing slot or minimum deficit is
supplied as a hypothesis.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

theorem PairLabeling.backtracksHead_not_fresh {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (chain (List.ofFn τ)) d m)
    (hσ : 0 < σ.toShape.squares) (hB : L.BacktracksHead) : ¬L.Fresh := by
  obtain ⟨e,hes,_⟩ := hB
  let a : Fin σ.toShape.squares := ⟨0,hσ⟩
  exact L.not_fresh_iff_chainNonfresh.mpr (Or.inl ⟨0,a,e.square a,hes a⟩)

end EllipsoidFitting.Graph.HorizontalJoin

end
