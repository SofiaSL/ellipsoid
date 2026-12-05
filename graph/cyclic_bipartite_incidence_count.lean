import graph.partial_matching_contraction
import graph.cycle_ownership
import graph.square.endpoint_balance
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.overlap.dimension_bound
import graph.overlap.rough_count
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.unrestricted_wick_pairing_count
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.cut.partition
import graph.finite.exceptional_count
import graph.block.peak_existence
import graph.regular.wick_partition
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import graph.vertical.initial.trace.moment
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cyclic bipartite incidence count

The finite incidence bound for a genuine cyclic bipartite word
-/

/-! ## `cyclic_bipartite_incidence_count` -/

section

/-! # The finite incidence bound for a genuine cyclic bipartite word

The chronological walk itself proves connectedness. If every distinct
row-coordinate incidence is represented by two different original factors,
its incidence graph has at most half as many edges as original factors.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph
open OriginalEstimatesProof InitialWrapHermite

theorem two_mul_card_le_of_fiber_pair {A B : Type*} [Fintype A] [Fintype B]
    (f : A→ B) (h : ∀b,∃a a',a≠a' ∧ f a=b ∧ f a'=b) :
    2*Fintype.card B≤ Fintype.card A:=by
  classical
  have hf (b : B) : 2≤ Fintype.card {a : A // f a=b}:=by
    obtain ⟨a,a',hne,ha,ha'⟩:=h b
    have hne' : (⟨a,ha⟩ : {a : A // f a=b})≠⟨a',ha'⟩:=by
      intro he;exact hne (congrArg Subtype.val he)
    have hc : 1 < (Finset.univ : Finset {a : A // f a=b}).card:=
      Finset.one_lt_card.mpr
        ⟨⟨a,ha⟩,Finset.mem_univ _,⟨a',ha'⟩,Finset.mem_univ _,hne'⟩
    rw [Finset.card_univ] at hc
    omega
  calc
    _=∑_b : B,(2 : ℕ):=by simp [Nat.mul_comm]
    _≤∑b : B,Fintype.card {a : A // f a=b}:=Finset.sum_le_sum (fun b _=>hf b)
    _=Fintype.card A:=by
      rw [←Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)

abbrev CyclicFactor (k : ℕ):=Fin k×Fin 2

def cyclicFactorCircle {k : ℕ} (x : CyclicFactor k) : Fin k:=
  if x.2.val=0 then x.1 else nextIndex x.1

def cyclicIncidence {k : ℕ} {R C : Type*} (r : Fin k→ R) (c : Fin k→ C)
    (x : CyclicFactor k) : R×C:=(r x.1,c (cyclicFactorCircle x))

def cyclicBipartiteGraph {k : ℕ} {R C : Type*} (r : Fin k→ R) (c : Fin k→ C) :
    SimpleGraph (R⊕C) where
  Adj u v:=match u,v with
    | .inl a,.inr b=>∃x : CyclicFactor k,cyclicIncidence r c x=(a,b)
    | .inr b,.inl a=>∃x : CyclicFactor k,cyclicIncidence r c x=(a,b)
    | _,_=>False
  symm:=⟨by intro u v h;cases u <;> cases v <;> exact h⟩
  loopless:=⟨by intro u;cases u <;> exact id⟩

theorem cyclicBipartiteGraph_factor_adj {k : ℕ} {R C : Type*}
    (r : Fin k→ R) (c : Fin k→ C) (x : CyclicFactor k) :
    (cyclicBipartiteGraph r c).Adj (.inl (r x.1)) (.inr (c (cyclicFactorCircle x))):=
  ⟨x,rfl⟩

theorem cyclicBipartiteGraph_connected {k : ℕ} {R C : Type*}
    (r : Fin k→ R) (c : Fin k→ C) (hr : Function.Surjective r)
    (hc : Function.Surjective c) (hk : 0 < k) :
    (cyclicBipartiteGraph r c).Connected:=by
  let G:=cyclicBipartiteGraph r c
  have hleft (b : Fin k) : G.Adj (.inl (r b)) (.inr (c b)):=by
    simpa only [cyclicFactorCircle,Fin.val_zero,ite_true] using
      cyclicBipartiteGraph_factor_adj r c (b,0)
  have hright (b : Fin k) : G.Adj (.inl (r b)) (.inr (c (nextIndex b))):=by
    simpa only [cyclicFactorCircle,Fin.val_one,show ¬(1 : ℕ)=0 from by omega,ite_false] using
      cyclicBipartiteGraph_factor_adj r c (b,1)
  let z : Fin k:=⟨0,hk⟩
  have hcircle : ∀n (hn : n < k),G.Reachable (.inr (c z)) (.inr (c ⟨n,hn⟩)):=by
    intro n
    induction n with
    | zero=>intro hn;exact .refl _
    | succ n ih=>
      intro hn
      have hn' : n < k:=by omega
      have hnext : nextIndex (⟨n,hn'⟩ : Fin k)=⟨n+1,hn⟩:=by
        apply Fin.ext
        change (n+1)%k=n+1
        exact Nat.mod_eq_of_lt hn
      have hs: G.Reachable (.inr (c ⟨n,hn'⟩)) (.inr (c (nextIndex ⟨n,hn'⟩))):=
        (hleft ⟨n,hn'⟩).reachable.symm.trans (hright ⟨n,hn'⟩).reachable
      rw [hnext] at hs
      exact (ih hn').trans hs
  have hroot (x : R⊕C) : G.Reachable (.inr (c z)) x:=by
    cases x with
    | inl a=>
      obtain ⟨b,rfl⟩:=hr a
      exact (hcircle b.val b.isLt).trans (hleft b).reachable.symm
    | inr a=>
      obtain ⟨b,rfl⟩:=hc a
      exact hcircle b.val b.isLt
  exact {preconnected:=fun u v=>(hroot u).symm.trans (hroot v)
         nonempty:=⟨.inr (c z)⟩}

noncomputable def cyclicIncidenceEdgeEquiv {k : ℕ} {R C : Type*}
    (r : Fin k→ R) (c : Fin k→ C) :
    Set.range (cyclicIncidence r c) ≃ (cyclicBipartiteGraph r c).edgeSet:=by
  classical
  let f : Set.range (cyclicIncidence r c)→(cyclicBipartiteGraph r c).edgeSet:=
    fun x=>⟨s(.inl x.val.1,.inr x.val.2),x.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have he:=congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨hab,_⟩
    · exact Subtype.ext (Prod.ext (Sum.inl.inj ha) (Sum.inr.inj hb))
    · cases hab
  · rintro ⟨⟨a|a,b|b⟩,h⟩
    · contradiction
    · exact ⟨⟨(a,b),h⟩,rfl⟩
    · refine ⟨⟨(b,a),h⟩,?_⟩
      apply Subtype.ext
      exact Sym2.eq_swap
    · contradiction

theorem cyclic_incidence_vertex_bound {k : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    (r : Fin k→ R) (c : Fin k→ C) (hr : Function.Surjective r)
    (hc : Function.Surjective c) (hk : 0 < k)
    (hpair : ∀x : CyclicFactor k,∃y,y≠x ∧ cyclicIncidence r c y=cyclicIncidence r c x) :
    Fintype.card R+Fintype.card C≤ k+1:=by
  classical
  let I:=Set.range (cyclicIncidence r c)
  let f : CyclicFactor k→ I:=fun x=>⟨cyclicIncidence r c x,⟨x,rfl⟩⟩
  have hf (b : I) : ∃a a',a≠a' ∧ f a=b ∧ f a'=b:=by
    obtain ⟨a,ha⟩:=b.property
    obtain ⟨a',hne,he⟩:=hpair a
    refine ⟨a',a,hne,?_,?_⟩
    · exact Subtype.ext (he.trans ha)
    · exact Subtype.ext ha
  have hhalf:=two_mul_card_le_of_fiber_pair f hf
  have hI : Fintype.card I≤ k:=by
    have hfac : Fintype.card (CyclicFactor k)=2*k:=by simp [CyclicFactor,Nat.mul_comm]
    rw [hfac] at hhalf
    omega
  have hconn:=(cyclicBipartiteGraph_connected r c hr hc hk).card_vert_le_card_edgeSet_add_one
  rw [←Nat.card_congr (cyclicIncidenceEdgeEquiv r c)] at hconn
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum] at hconn
  exact hconn.trans (Nat.add_le_add_right hI 1)

end EllipsoidFitting.Graph

end
