import graph.exact_covariance
import graph.size_witness
import graph.core.physical_circle
import Mathlib.Data.ZMod.Basic

/-!
# Cyclic bool cut count

An alternating crossing forces four cyclic cut positions
-/

/-! ## `cyclic_bool_cut_count` -/

section

/-! # An alternating crossing forces four cyclic cut positions

This is a finite word lemma, independent of a graph or a noncrossing
partition premise. Three disjoint linear intervals force three different
cut positions. A cyclic Boolean word has an even number of cuts, so it has
at least four. A tree bridge can subsequently supply the two-color word.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CyclicCutCount

noncomputable def cyclicBoolCutEdges {k : ℕ} (f : Fin k → Bool) : Finset (Fin k) :=
  Finset.univ.filter (fun i => f i ≠ f (nextIndex i))

theorem mem_cyclicBoolCutEdges {k : ℕ} (f : Fin k → Bool) (i : Fin k) :
    i∈cyclicBoolCutEdges f ↔ f i ≠ f (nextIndex i) := by
  simp only [cyclicBoolCutEdges,Finset.mem_filter,Finset.mem_univ,true_and]

/-- The two endpoint indicators cancel in characteristic two around the
literal cyclic successor, including the empty cyclic word. -/
theorem cyclicBoolCutEdges_card_even {k : ℕ} (f : Fin k → Bool) :
    Even (cyclicBoolCutEdges f).card := by
  let e : Fin k ≃ Fin k := Equiv.ofBijective nextIndex
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨traceNextIndex_injective,rfl⟩)
  have hcomp : (∑ i : Fin k,if f (nextIndex i) then (1 : ZMod 2) else 0)=
      ∑ i : Fin k,if f i then (1 : ZMod 2) else 0 :=
    e.sum_comp (fun i => if f i then (1 : ZMod 2) else 0)
  have hlocal (i : Fin k) :
      (if f i ≠ f (nextIndex i) then (1 : ZMod 2) else 0)=
        (if f i then 1 else 0)+(if f (nextIndex i) then 1 else 0) := by
    generalize f i=a
    generalize f (nextIndex i)=b
    cases a <;> cases b <;> decide
  apply ZMod.natCast_eq_zero_iff_even.mp
  have hcast : ((cyclicBoolCutEdges f).card : ZMod 2)=
      ∑ i : Fin k,if f i ≠ f (nextIndex i) then (1 : ZMod 2) else 0 := by
    rw [cyclicBoolCutEdges,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [hcast]
  simp_rw [hlocal]
  rw [Finset.sum_add_distrib,hcomp]
  have htwo : (2 : ZMod 2)=0 := ZMod.natCast_self 2
  calc
    _=2*(∑ i : Fin k,if f i then (1 : ZMod 2) else 0) := by ring
    _=0 := by rw [htwo,zero_mul]

/-- Different colors at two linearly ordered positions force a cut before
 the second position. This helper permits an arbitrary color type. -/
theorem exists_color_change_between {A : Type*} {k : ℕ} (f : Fin k → A)
    (a b : Fin k) (hab : a< b) (hne : f a ≠ f b) :
    ∃ i : Fin k,a ≤ i ∧ i< b ∧ f i ≠ f (nextIndex i) := by
  classical
  by_contra hnone
  have hstep (i : Fin k) (hai : a ≤ i) (hib : i< b) : f i=f (nextIndex i) := by
    by_contra h
    exact hnone ⟨i,hai,hib,h⟩
  have hchain : ∀ n : ℕ,∀ hn : n< k,a.val ≤ n → n ≤ b.val → f a=f ⟨n,hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn han _
      have ha0 : a.val=0 := by omega
      have hfin : a=(⟨0,hn⟩ : Fin k) := Fin.ext ha0
      exact congrArg f hfin
    | succ n ih =>
      intro hn han hnb
      by_cases hae : a.val=n+1
      · exact congrArg f (Fin.ext hae)
      · have hn0 : n< k := by omega
        have han0 : a.val ≤ n := by omega
        have hnb0 : n< b.val := by omega
        have hs := hstep ⟨n,hn0⟩ han0 hnb0
        have hnext : nextIndex (⟨n,hn0⟩ : Fin k)=⟨n+1,hn⟩ := by
          apply Fin.ext
          exact Nat.mod_eq_of_lt hn
        exact (ih hn0 han0 (by omega)).trans (hs.trans (congrArg f hnext))
  exact hne (hchain b.val b.isLt (by omega) (by omega))

/-- Three successive color changes on disjoint line intervals require
four cyclic cut positions, because the total cut count is even. -/
theorem cyclicBoolCut_card_ge_four_of_three_changes {k : ℕ} (f : Fin k → Bool)
    (a b c d : Fin k) (hab : a< b) (hbc : b< c) (hcd : c< d)
    (hcolab : f a ≠ f b) (hcolbc : f b ≠ f c) (hcolcd : f c ≠ f d) :
    4 ≤ (cyclicBoolCutEdges f).card := by
  obtain ⟨x,hax,hxb,hx⟩ := exists_color_change_between f a b hab hcolab
  obtain ⟨y,hby,hyc,hy⟩ := exists_color_change_between f b c hbc hcolbc
  obtain ⟨z,hcz,hzd,hz⟩ := exists_color_change_between f c d hcd hcolcd
  have hxy : x ≠ y := by intro h;subst y;omega
  have hxz : x ≠ z := by intro h;subst z;omega
  have hyz : y ≠ z := by intro h;subst z;omega
  have hcard : ({x,y,z} : Finset (Fin k)).card=3 := by simp [hxy,hxz,hyz]
  have hsub : ({x,y,z} : Finset (Fin k))⊆cyclicBoolCutEdges f := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with h|h|h
    · rw [h]
      exact (mem_cyclicBoolCutEdges f x).mpr hx
    · rw [h]
      exact (mem_cyclicBoolCutEdges f y).mpr hy
    · rw [h]
      exact (mem_cyclicBoolCutEdges f z).mpr hz
  have hle := Finset.card_le_card hsub
  obtain ⟨n,hn⟩ := cyclicBoolCutEdges_card_even f
  omega

/-- A genuine alternating crossing is detected by any Boolean separation
of the two classes. No graph, connectivity, or noncrossing hypothesis is
part of this finite-word theorem. -/
theorem cyclicBoolCut_card_ge_four_of_crossing {k : ℕ} (f : Fin k → Bool)
    (a b c d : Fin k) (hab : a< b) (hbc : b< c) (hcd : c< d)
    (hac : f a=f c) (hbd : f b=f d) (hne : f a ≠ f b) :
    4 ≤ (cyclicBoolCutEdges f).card := by
  apply cyclicBoolCut_card_ge_four_of_three_changes f a b c d hab hbc hcd hne
  · rw [←hac]
    exact Ne.symm hne
  · rw [←hac,←hbd]
    exact hne

end EllipsoidFitting.Graph.OriginalEstimatesProof.CyclicCutCount

end
