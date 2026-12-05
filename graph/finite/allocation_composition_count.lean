import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# Allocation composition count

Original bridge-cut hulls commute with graph isomorphisms
-/

/-! ## `bridge_hull_iso` -/

section

/-! # Original bridge-cut hulls commute with graph isomorphisms -/

namespace EllipsoidFitting.Graph.CompressedLiftGram

def graphBridgeCutHull {A : Type*} (G : SimpleGraph A) (P : A → Prop) (v : A) : Prop :=
  ∀ x y : A,G.Adj x y → G.IsBridge s(x,y) →
    ∃ q : A,P q ∧ (G.deleteEdges {s(x,y)}).Reachable v q

def graphIsoDeletePair {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) (u v : A) :
    G.deleteEdges {s(u,v)} ≃g H.deleteEdges {s(f u,f v)} where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro x y
    have heq : s(f x,f y)=s(f u,f v) ↔ s(x,y)=s(u,v) := by
      simp only [Sym2.eq_iff,f.injective.eq_iff]
    simp only [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
    change (H.Adj (f x) (f y) ∧ ¬s(f x,f y)=s(f u,f v)) ↔
      (G.Adj x y ∧ ¬s(x,y)=s(u,v))
    rw [f.map_rel_iff,heq]

theorem graphIso_isBridge_iff {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) (u v : A) : H.IsBridge s(f u,f v) ↔ G.IsBridge s(u,v) := by
  rw [SimpleGraph.isBridge_iff,SimpleGraph.isBridge_iff]
  exact not_congr (@SimpleGraph.Iso.reachable_iff _ _ _ _ (graphIsoDeletePair f u v) u v)

theorem graphBridgeCutHull_map {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) (P : A → Prop) (Q : B → Prop)
    (hP : ∀ v,P v → Q (f v)) (v : A) :
    graphBridgeCutHull G P v → graphBridgeCutHull H Q (f v) := by
  intro hv x y hxy hbr
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  obtain ⟨q,hq,hr⟩ := hv x y (f.map_rel_iff.mp hxy) ((graphIso_isBridge_iff f x y).mp hbr)
  refine ⟨f q,hP q hq,?_⟩
  exact (@SimpleGraph.Iso.reachable_iff _ _ _ _ (graphIsoDeletePair f x y) v q).mpr hr

theorem graphBridgeCutHull_iso_iff {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) (P : A → Prop) (Q : B → Prop)
    (hP : ∀ v,P v ↔ Q (f v)) (v : A) :
    graphBridgeCutHull G P v ↔ graphBridgeCutHull H Q (f v) := by
  constructor
  · exact graphBridgeCutHull_map f P Q (fun u => (hP u).mp) v
  · intro hv
    have hh := graphBridgeCutHull_map f.symm Q P (fun u hu =>
      (hP (f.symm u)).mpr (by simpa only [f.apply_symm_apply] using hu)) (f v) hv
    simpa only [f.symm_apply_apply] using hh

end EllipsoidFitting.Graph.CompressedLiftGram

end
