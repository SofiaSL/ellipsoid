import graph.two.slot_circle_cycle_recovery
import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival

/-!
# Anchored walk discovery forest

The genuine periodic vertex sequence of a simple cycle
-/

/-! ## `cycle_walk_periodic_sequence` -/

section

/-! # The genuine periodic vertex sequence of a simple cycle

The literal getVert sequence is repeated modulo its actual positive cycle
length. Its adjacency and nonbacktracking follow from IsCycle, including
wraparound. In a two-regular graph every sequence with the same first edge
agrees with it, and each return time is divisible by that cycle length.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

variable {V : Type*} {G : SimpleGraph V} {u : V}

def cycleWalkSequence (w : G.Walk u u) (t : ℕ) : V :=
  w.getVert (t%w.length)

@[simp] theorem cycleWalkSequence_zero (w : G.Walk u u) : cycleWalkSequence w 0=u := by
  simp [cycleWalkSequence]

theorem cycleWalkSequence_eq_getVert (w : G.Walk u u) (t : ℕ) (ht : t< w.length) :
    cycleWalkSequence w t=w.getVert t := by
  rw [cycleWalkSequence,Nat.mod_eq_of_lt ht]

@[simp] theorem cycleWalkSequence_one (w : G.Walk u u) (hw : w.IsCycle) :
    cycleWalkSequence w 1=w.getVert 1 :=
  cycleWalkSequence_eq_getVert w 1 (by have hh:=hw.three_le_length;omega)

theorem cycleWalkSequence_periodic (w : G.Walk u u) :
    Function.Periodic (cycleWalkSequence w) w.length := by
  intro t
  simp only [cycleWalkSequence,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

/-- Adjacency at the wrap uses the genuine closing edge of the walk. -/
theorem cycleWalkSequence_adj (w : G.Walk u u) (hw : w.IsCycle) (t : ℕ) :
    G.Adj (cycleWalkSequence w t) (cycleWalkSequence w (t+1)) := by
  have hthree := hw.three_le_length
  have hpos : 0< w.length := by omega
  let r := t%w.length
  have hr : r< w.length := Nat.mod_lt t hpos
  have hm : (t+1)%w.length=(r+1)%w.length := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1< w.length)]
  change G.Adj (w.getVert r) (w.getVert ((t+1)%w.length))
  rw [hm]
  by_cases hrl : r+1< w.length
  · rw [Nat.mod_eq_of_lt hrl]
    exact w.adj_getVert_succ hr
  · have he : r+1=w.length := by omega
    rw [he,Nat.mod_self,w.getVert_zero]
    have hh := w.adj_getVert_succ hr
    rw [he,w.getVert_length] at hh
    exact hh

/-- Injectivity on the actual cycle rules out backtracking even across
the last/first boundary. No unwrapped endpoint is identified prematurely. -/
theorem cycleWalkSequence_nonbacktracking (w : G.Walk u u) (hw : w.IsCycle) (t : ℕ) :
    cycleWalkSequence w (t+2)≠cycleWalkSequence w t := by
  have hthree := hw.three_le_length
  have hpos : 0< w.length := by omega
  intro he
  change w.getVert ((t+2)%w.length)=w.getVert (t%w.length) at he
  have hi : (t+2)%w.length=t%w.length := hw.getVert_injOn'
    (by have hh:=Nat.mod_lt (t+2) hpos;change (t+2)%w.length≤ w.length-1;omega)
    (by have hh:=Nat.mod_lt t hpos;change t%w.length≤ w.length-1;omega) he
  let r := t%w.length
  have hr : r< w.length := Nat.mod_lt t hpos
  rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 2< w.length)] at hi
  change (r+2)%w.length=r at hi
  by_cases hrl : r+2< w.length
  · rw [Nat.mod_eq_of_lt hrl] at hi
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : w.length≤ r+2),
      Nat.mod_eq_of_lt (by omega : r+2-w.length< w.length)] at hi
    omega

/-- This is an equality of the actual original sequences, with the
orientation fixed solely by their first directed edge. -/
theorem twoRegular_sequence_eq_cycleWalkSequence (hcyc : G.IsCycles)
    (w : G.Walk u u) (hw : w.IsCycle) (f : ℕ→ V)
    (hf : ∀t,G.Adj (f t) (f (t+1))) (hfn : ∀t,f (t+2)≠f t)
    (h0 : f 0=u) (h1 : f 1=w.getVert 1) : ∀t,f t=cycleWalkSequence w t := by
  apply twoRegular_nonbacktracking_sequence_eq hcyc f (cycleWalkSequence w) hf
    (cycleWalkSequence_adj w hw) hfn (cycleWalkSequence_nonbacktracking w hw)
  · simpa only [cycleWalkSequence_zero] using h0
  · simpa only [cycleWalkSequence_one w hw] using h1

end EllipsoidFitting.Graph.CompressedLiftGram

end
