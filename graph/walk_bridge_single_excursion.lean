import graph.actual.centered_collision_survivors
import graph.finite.matching_sparse_count
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Walk bridge single excursion

This module collects the following parts, each in its own section:

- `literal_interval_mark_alphabet`: A finite local alphabet for one literal collision per residual copy
- `stored_literal_mark_interval`: A stored literal interval pair supplies the genuine minimal mark
- `walk_bridge_single_excursion`: The literal chronology visits the far side of a bridge once
-/

/-! ## `literal_interval_mark_alphabet` -/

section

/-! # A finite local alphabet for one literal collision per residual copy

A symbol stores vertex kind, target offset within its own interval, and two
bounded local vertex indices. Its decoder gives a within-copy mark record
for every tree word, so summing symbols never repeats a global copy address.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

abbrev LiteralIntervalMarkCode (B D : ℕ) := Bool × Fin B × Fin D × Fin D

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

end

/-! ## `stored_literal_mark_interval` -/

section

/-! # A stored literal interval pair supplies the genuine minimal mark -/

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

def WithinCopyCollisionMarks.ContainsLiteral {K : ℕ} {τ : Fin K → BipartiteShape}
    {C : Type*} {copy : Fin K → C} (M : WithinCopyCollisionMarks τ copy)
    (a : LiteralCollisionMark τ) : Prop :=
  match a with
  | .inl z => z ∈ M.square
  | .inr z => z ∈ M.circle

/-- Only membership of the native pair is needed. Its actual old-label
location and exclusion of the prescribed boundary glue are retained. -/
theorem WithinCopyCollisionMarks.marksInterval_of_containsLiteral
    {K : ℕ} {τ : Fin K → BipartiteShape} {p : TraceOverlapPattern τ}
    {C : Type*} {copy : Fin K → C} (M : WithinCopyCollisionMarks τ copy)
    (a : LiteralCollisionMark τ) (i n j : Fin K)
    (ha : a.RealizedIn p i n j) (hmem : M.ContainsLiteral a) : M.MarksInterval i n j := by
  cases a with
  | inl z =>
    rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change u=i ∧ i < v ∧ v ≤ j ∧ _ at ha
    obtain ⟨rfl,hi,hj,_⟩ := ha
    exact ⟨v,hi,hj,Or.inl ⟨a,b,hmem⟩⟩
  | inr z =>
    rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change u=i ∧ i < v ∧ v ≤ j ∧ _ ∧ _ at ha
    obtain ⟨rfl,hi,hj,_,hbad⟩ := ha
    exact ⟨v,hi,hj,Or.inr ⟨a,b,hmem,hbad⟩⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

end

/-! ## `walk_bridge_single_excursion` -/

section

/-! # The literal chronology visits the far side of a bridge once

All changes of a deleted-edge component color use that original edge.
Therefore a walk with at most two occurrences of the edge has one interval
of visits to its far component. The result counts the actual edge list and
retains the original walk positions; it does not replace the walk by a path.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CyclicCutCount

noncomputable def walkColorWord {A : Type*} {G : SimpleGraph A} {a b : A}
    (f : A → Bool) (w : G.Walk a b) : Fin (w.length+1) → Bool :=
  fun i => f (w.getVert i.val)

private def colorChange (a b : Bool) : ℕ := if a=b then 0 else 1

private theorem walk_change_sum_le_edge_count {A : Type*} [DecidableEq A]
    (G : SimpleGraph A) (f : A → Bool) (e : Sym2 A)
    (hstep : ∀ a b,G.Adj a b → f a≠f b → s(a,b)=e)
    {a b : A} (w : G.Walk a b) :
    (∑ i : Fin w.length,colorChange (f (w.getVert i.val)) (f (w.getVert (i.val+1)))) ≤ w.edges.count e := by
  induction w with
  | nil => simp [colorChange]
  | @cons a c b hadj w ih =>
    rw [SimpleGraph.Walk.length_cons,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,SimpleGraph.Walk.getVert_zero,
      SimpleGraph.Walk.getVert_cons_succ]
    by_cases hcolor : f a=f c
    · have hz : colorChange (f a) (f c)=0 := by simp [colorChange,hcolor]
      rw [hz,Nat.zero_add]
      by_cases he : s(a,c)=e <;>
        simp [SimpleGraph.Walk.edges_cons,he] <;> omega
    · have he := hstep a c hadj hcolor
      have hone : colorChange (f a) (f c)=1 := by simp [colorChange,hcolor]
      rw [hone]
      simpa [SimpleGraph.Walk.edges_cons,List.count_cons,he,Nat.add_comm] using
        Nat.add_le_add_left ih 1

/-- A closed color word has no extra wrap transition. Its actual cyclic
cut count is bounded by the multiplicity of the one possible cut edge. -/
theorem walkColorWord_cut_card_le_edge_count {A : Type*} [DecidableEq A]
    (G : SimpleGraph A) (f : A → Bool) (e : Sym2 A)
    (hstep : ∀ a b,G.Adj a b → f a≠f b → s(a,b)=e)
    {a b : A} (w : G.Walk a b) (hends : f a=f b) :
    (cyclicBoolCutEdges (walkColorWord f w)).card ≤ w.edges.count e := by
  have hnextlast : nextIndex (Fin.last w.length)=(0 : Fin (w.length+1)) := by
    apply Fin.ext
    exact Nat.mod_self _
  have hlast : (if walkColorWord f w (Fin.last w.length)≠
      walkColorWord f w (nextIndex (Fin.last w.length)) then (1 : ℕ) else 0)=0 := by
    rw [hnextlast]
    simp [walkColorWord,hends]
  have hcard : (cyclicBoolCutEdges (walkColorWord f w)).card=
      ∑ i : Fin w.length,colorChange (f (w.getVert i.val)) (f (w.getVert (i.val+1))) := by
    rw [cyclicBoolCutEdges,Finset.card_filter,Fin.sum_univ_castSucc,hlast,Nat.add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hi : nextIndex i.castSucc=i.succ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.succ.isLt
    rw [hi]
    by_cases hc : f (w.getVert i.val)=f (w.getVert (i.val+1)) <;>
      simp [walkColorWord,colorChange,hc]
  rw [hcard]
  exact walk_change_sum_le_edge_count G f e hstep w

noncomputable def bridgeSide {A : Type*} (G : SimpleGraph A) (e : Sym2 A) (v a : A) : Bool :=
  decide ((G.deleteEdges {e}).Reachable v a)

private theorem bridgeSide_change_edge {A : Type*} (G : SimpleGraph A)
    (e : Sym2 A) (v a b : A) (hab : G.Adj a b)
    (hcolor : bridgeSide G e v a≠bridgeSide G e v b) : s(a,b)=e := by
  classical
  by_contra he
  have hadj : (G.deleteEdges {e}).Adj a b :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hab,by simpa only [Set.mem_singleton_iff] using he⟩
  apply hcolor
  by_cases ha : (G.deleteEdges {e}).Reachable v a
  · have hb := ha.trans hadj.reachable
    simp [bridgeSide,ha,hb]
  · have hb : ¬(G.deleteEdges {e}).Reachable v b :=
      fun hb => ha (hb.trans hadj.symm.reachable)
    simp [bridgeSide,ha,hb]

/-- These are the original positions whose vertices lie on the far side,
not an independently chosen replacement walk. -/
noncomputable def bridgeVisitPositions {A : Type*} (G : SimpleGraph A) (e : Sym2 A)
    (v : A) {a b : A} (w : G.Walk a b) : Finset (Fin (w.length+1)) :=
  truePositions (walkColorWord (bridgeSide G e v) w)

/-- The exact far-component visits form one strictly internal interval,
using only original endpoint locations and the actual bridge multiplicity. -/
theorem bridgeVisitPositions_single_interval {A : Type*} [DecidableEq A]
    (G : SimpleGraph A) (e : Sym2 A) (v : A) {a b : A} (w : G.Walk a b)
    (ha : ¬(G.deleteEdges {e}).Reachable v a)
    (hb : ¬(G.deleteEdges {e}).Reachable v b)
    (hcount : w.edges.count e ≤ 2) (hne : (bridgeVisitPositions G e v w).Nonempty) :
    ∃ lo hi : Fin (w.length+1),0 < lo ∧ hi < Fin.last w.length ∧
      bridgeVisitPositions G e v w=Finset.Icc lo hi ∧
      ∀ i : Fin (w.length+1),
        (G.deleteEdges {e}).Reachable v (w.getVert i.val) ↔ lo ≤ i ∧ i ≤ hi := by
  let f := walkColorWord (bridgeSide G e v) w
  have hf0 : f 0=false := by simp [f,walkColorWord,bridgeSide,ha]
  have hflast : f (Fin.last w.length)=false := by simp [f,walkColorWord,bridgeSide,hb]
  have hcuts : (cyclicBoolCutEdges f).card ≤ 2 :=
    (walkColorWord_cut_card_le_edge_count G (bridgeSide G e v) e
      (bridgeSide_change_edge G e v) w (by simp [bridgeSide,ha,hb])).trans hcount
  have heq := truePositions_eq_Icc f hflast hcuts hne
  have hends := truePositions_internal_endpoints f hf0 hflast hne
  refine ⟨_,_,hends.1,hends.2,heq,?_⟩
  intro i
  have hm := Finset.ext_iff.mp heq i
  simpa only [mem_truePositions,f,walkColorWord,bridgeSide,decide_eq_true_eq,
    Finset.mem_Icc] using hm

end EllipsoidFitting.Graph.OriginalEstimatesProof.CyclicCutCount

end
