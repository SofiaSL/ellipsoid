import graph.anchored_walk_discovery_forest
import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.offdiag.gram.coordinate.ports
import Mathlib.Data.Fintype.EquivFin
import graph.pointed_label_gluing
import graph.wick.copy_partition
import graph.offdiag.gram.fresh.sample

/-!
# Interval chronology

A literal arbitrary-length Gram interval in one mixed copy
-/

/-! ## `interval_slots` -/

section

/-! # A literal arbitrary-length Gram interval in one mixed copy

A fixed copy and linear gap receive t new Gram edges. The exact original
factor/slot equivalences preserve every retained source factor and mark.
No local pairing, root-closure, or leading-count premise is used here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} {t : ℕ}

namespace FreeInterval

def oldEdge {n : ℕ} (p : Fin (n+1)) (e : Fin n) : Fin (n+t) :=
  ⟨if e.val < p.val then e.val else e.val+t,by have he:=e.isLt;split_ifs <;> omega⟩

def newEdge {n : ℕ} (p : Fin (n+1)) (e : Fin t) : Fin (n+t) :=
  ⟨p.val+e.val,by have hp:=p.isLt;have he:=e.isLt;omega⟩

def edgeMap {n : ℕ} (p : Fin (n+1)) : Fin n ⊕ Fin t → Fin (n+t)
  | Sum.inl e => oldEdge (t:=t) p e
  | Sum.inr e => newEdge (t:=t) p e

theorem edgeMap_injective {n : ℕ} (p : Fin (n+1)) : Function.Injective (edgeMap (t:=t) p) := by
  intro x y h
  cases x with
  | inl e =>
    cases y with
    | inl f =>
      have hv:=congrArg Fin.val h
      change (if e.val < p.val then e.val else e.val+t) =
        (if f.val < p.val then f.val else f.val+t) at hv
      have he : e=f := by apply Fin.ext;split_ifs at hv <;> omega
      exact congrArg Sum.inl he
    | inr f =>
      have hv:=congrArg Fin.val h
      change (if e.val < p.val then e.val else e.val+t) = p.val+f.val at hv
      have hf:=f.isLt
      split_ifs at hv <;> omega
  | inr e =>
    cases y with
    | inl f =>
      have hv:=congrArg Fin.val h
      change p.val+e.val = (if f.val < p.val then f.val else f.val+t) at hv
      have he:=e.isLt
      split_ifs at hv <;> omega
    | inr f =>
      have hv:=congrArg Fin.val h
      change p.val+e.val = p.val+f.val at hv
      exact congrArg Sum.inr (Fin.ext (by omega))

noncomputable def edgeEquiv {n : ℕ} (p : Fin (n+1)) : Fin n ⊕ Fin t ≃ Fin (n+t) :=
  Equiv.ofBijective (edgeMap (t:=t) p) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨edgeMap_injective (t:=t) p,by simp⟩)

noncomputable def gramFactorEquiv {n : ℕ} (p : Fin (n+1)) :
    GramTraceFactor n ⊕ GramTraceFactor t ≃ GramTraceFactor (n+t) :=
  (Equiv.sumProdDistrib (Fin n) (Fin t) (Fin 4)).symm.trans
    (Equiv.prodCongr (edgeEquiv (t:=t) p) (Equiv.refl _))

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
