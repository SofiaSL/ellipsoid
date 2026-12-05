import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Partition

A literal minimum/size code for finite noncrossing partitions
-/

/-! ## `partition` -/

section

/-! # A literal minimum/size code for finite noncrossing partitions

The cell at the minimum of a block stores its size; every other cell is
zero. At a nonminimum position the owner is the latest minimum of an active
block, where activity is computed from that code and the earlier owners.
An earlier closing block below a later active minimum would cross its
future member. Thus the actual code is injective without recording an ear
index, a block permutation, or a recursive choice of deletion positions.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteNoncrossing

def Noncrossing {k : ℕ} (r : Setoid (Fin k)) : Prop :=
  ∀ a b c d : Fin k,a < b → b < c → c < d → r.r a c → r.r b d → r.r a b

noncomputable def block {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun j => r.r i j)

theorem mem_block {k : ℕ} (r : Setoid (Fin k)) (i j : Fin k) :
    j∈block r i ↔ r.r i j := by
  simp only [block,Finset.mem_filter,Finset.mem_univ,true_and]

theorem block_nonempty {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) : (block r i).Nonempty :=
  ⟨i,(mem_block r i i).mpr (r.refl i)⟩

end EllipsoidFitting.Graph.FiniteNoncrossing

end
