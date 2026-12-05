import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.pointed_label_gluing
import graph.wick.copy_partition
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.fresh.sample_restriction
import graph.vertical.root.pair.generated.continuation_ledger
import graph.offdiag.gram.one_edge_loop

/-! # Deleted-slot row paths and their genuine retained-word composition

These paths use only original mates whose slots were actually removed.
They separate local interval root joins from paths through the retained
source word. Composition uses literal original mate intertwining.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

noncomputable def retainedPositionMap {n r : ℕ} (E : Fin n ↪ Fin r) (a : Fin (n+1)) : Fin (r+1) :=
  if ha : a.val=0 then 0 else (E ⟨a.val-1,by have h:=a.isLt;omega⟩).succ

theorem retainedPositionMap_zero {n r : ℕ} (E : Fin n ↪ Fin r) : retainedPositionMap E 0=0 := by
  simp [retainedPositionMap]

theorem retainedPositionMap_succ {n r : ℕ} (E : Fin n ↪ Fin r) (e : Fin n) :
    retainedPositionMap E e.succ=(E e).succ := by
  have h : e.succ.val ≠ 0:=by simp
  rw [retainedPositionMap,dite_eq_right h]
  apply congrArg Fin.succ
  apply congrArg E
  apply Fin.ext
  simp

end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick
