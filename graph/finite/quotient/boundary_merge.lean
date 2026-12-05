import graph.vertical.initial.source.row_pruning
import graph.vertical.initial.root.skeleton_sample
import graph.vertical.initial.local.source
import graph.core.physical_circle
import graph.vertical.initial.rooted.mate_directions
import graph.vertical.initial.rooted.singleton_circle_bound
import graph.vertical.initial.forced_trace_seed
import graph.vertical.initial.global.middle_bookkeeping
import Mathlib.Order.Setoid.Basic

/-!
# Boundary merge

This module collects the following parts, each in its own section:

- `continuation_ledger`: Exact continuation and singleton counts for any finite quotient
- `continuation_embedding`: Continuation cost cannot decrease when actual physical representatives are embedded into a larger generated diagram and their class equivalence is reflected. Every old class embeds into its actual new
- `anchored_ledger`: The exact continuation ledger of the actual classes meeting a fixed root set. Added rows and anchored classes are both computed.
-/

/-! ## `continuation_ledger` -/

section

/-! # Exact continuation and singleton counts for any finite quotient

A nonempty physical class pays its cardinality minus two continuation cells.
Singleton classes are retained explicitly in the exact Euler ledger.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph

noncomputable local instance quotientContinuationFintype {A : Type*} [Finite A] (r : Setoid A) :
    Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def quotientPhysicalSupport {A : Type*} [Fintype A] (r : Setoid A)
    (q : Quotient r) : Finset A:=Finset.univ.filter (fun a=>Quotient.mk r a=q)

noncomputable def quotientContinuationCost {A : Type*} [Fintype A] (r : Setoid A) : ℕ:=
  ∑q : Quotient r,((quotientPhysicalSupport r q).card-2)

noncomputable def quotientSingletonClasses {A : Type*} [Fintype A] (r : Setoid A) :
    Finset (Quotient r):=Finset.univ.filter (fun q=>(quotientPhysicalSupport r q).card=1)

theorem quotientPhysicalSupport_nonempty {A : Type*} [Fintype A] (r : Setoid A)
    (q : Quotient r) : (quotientPhysicalSupport r q).Nonempty:=by
  obtain ⟨a,ha⟩:=Quotient.exists_rep q
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩

theorem quotientPhysicalSupport_sum_card {A : Type*} [Fintype A] (r : Setoid A) :
    (∑q : Quotient r,(quotientPhysicalSupport r q).card)=Fintype.card A:=by
  have h:=Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset A) (Finset.univ : Finset (Quotient r)) (Quotient.mk r)
  simpa only [quotientPhysicalSupport,Finset.mem_univ,Finset.filter_true,Finset.card_univ] using h

theorem quotientContinuationCost_identity {A : Type*} [Fintype A] (r : Setoid A) :
    quotientContinuationCost r+2*Nat.card (Quotient r)=
      Fintype.card A+(quotientSingletonClasses r).card:=by
  have hpoint (q : Quotient r) :
      ((quotientPhysicalSupport r q).card-2)+2=(quotientPhysicalSupport r q).card+
        (if (quotientPhysicalSupport r q).card=1 then 1 else 0):=by
    have hn:=Finset.card_pos.mpr (quotientPhysicalSupport_nonempty r q)
    by_cases h1:(quotientPhysicalSupport r q).card=1
    · simp only [h1,ite_true]
    · simp only [ite_eq_right h1]
      omega
  have hs:=Finset.sum_congr rfl
    (fun q (_ : q∈(Finset.univ : Finset (Quotient r)))=>hpoint q)
  have hsingle : (∑q : Quotient r,
      if (quotientPhysicalSupport r q).card=1 then (1 : ℕ) else 0)=
        (quotientSingletonClasses r).card:=by
    simpa only [quotientSingletonClasses,Nat.cast_id] using
      Finset.sum_boole (R := ℕ) (fun q : Quotient r=>(quotientPhysicalSupport r q).card=1) Finset.univ
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  rw [quotientPhysicalSupport_sum_card,hsingle] at hs
  simpa only [quotientContinuationCost,Nat.card_eq_fintype_card,Nat.mul_comm,Nat.cast_id] using hs

theorem quotientPhysicalSupport_card_one_iff {A : Type*} [Fintype A] (r : Setoid A)
    (a : A) :
    (quotientPhysicalSupport r (Quotient.mk r a)).card=1 ↔
      ∀b,r.r b a→ b=a:=by
  classical
  have ha : a∈quotientPhysicalSupport r (Quotient.mk r a):=by simp [quotientPhysicalSupport]
  constructor
  · intro h b hb
    have hset:=Finset.card_eq_one.mp h
    obtain ⟨c,hc⟩:=hset
    have hc1 : a=c:=by simpa only [hc,Finset.mem_singleton] using ha
    have hc2 : b=c:=by
      have hm : b∈quotientPhysicalSupport r (Quotient.mk r a):=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hb⟩
      simpa only [hc,Finset.mem_singleton] using hm
    exact hc2.trans hc1.symm
  · intro h
    apply Finset.card_eq_one.mpr
    refine ⟨a,?_⟩
    ext b
    simp only [quotientPhysicalSupport,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hb
      exact h b (Quotient.exact hb)
    · intro hb
      subst b
      rfl

end EllipsoidFitting.Graph

end

/-! ## `continuation_embedding` -/

section

/-! Continuation cost cannot decrease when actual physical representatives
are embedded into a larger generated diagram and their class equivalence
is reflected. Every old class embeds into its actual new class; extra
physical classes contribute nonnegative cost. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph
noncomputable local instance quotientCostEmbeddingFintype {A : Type*} [Finite A] (r : Setoid A) :
  Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def embeddedQuotientMap {A B : Type*} (r : Setoid A) (s : Setoid B)
    (f : A↪B) (hiff : ∀a b,r.r a b↔s.r (f a) (f b)) : Quotient r→ Quotient s:=
  Quotient.lift (fun a=>Quotient.mk s (f a)) (fun a b h=>Quotient.sound ((hiff a b).mp h))

theorem embeddedQuotientMap_injective {A B : Type*} (r : Setoid A) (s : Setoid B)
    (f : A↪B) (hiff : ∀a b,r.r a b↔s.r (f a) (f b)) :
    Function.Injective (embeddedQuotientMap r s f hiff) :=by
  intro x y
  induction x using Quotient.inductionOn with
  | h x=>
    induction y using Quotient.inductionOn with
    | h y=>intro h;exact Quotient.sound ((hiff x y).mpr (Quotient.exact h))

theorem quotientPhysicalSupport_card_le_embedding {A B : Type*} [Fintype A] [Fintype B]
    (r : Setoid A) (s : Setoid B) (f : A↪B)
    (hiff : ∀a b,r.r a b↔s.r (f a) (f b)) (q : Quotient r) :
    (quotientPhysicalSupport r q).card≤
      (quotientPhysicalSupport s (embeddedQuotientMap r s f hiff q)).card :=by
  have hsub : (quotientPhysicalSupport r q).image f⊆
      quotientPhysicalSupport s (embeddedQuotientMap r s f hiff q):=by
    intro b hb
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
    have he : Quotient.mk r a=q:=(Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg (embeddedQuotientMap r s f hiff) he⟩
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ f.injective] at hc
  exact hc

theorem quotientContinuationCost_le_embedding {A B : Type*} [Fintype A] [Fintype B]
    (r : Setoid A) (s : Setoid B) (f : A↪B)
    (hiff : ∀a b,r.r a b↔s.r (f a) (f b)) :
    quotientContinuationCost r≤ quotientContinuationCost s :=by
  let F:=embeddedQuotientMap r s f hiff
  have hi : Function.Injective F:=embeddedQuotientMap_injective r s f hiff
  unfold quotientContinuationCost
  calc
    _≤∑q : Quotient r,((quotientPhysicalSupport s (F q)).card-2):=by
      apply Finset.sum_le_sum
      intro q hq
      exact Nat.sub_le_sub_right (quotientPhysicalSupport_card_le_embedding r s f hiff q) 2
    _=∑q∈Finset.univ.image F,((quotientPhysicalSupport s q).card-2):=by
      rw [Finset.sum_image]
      exact fun a ha b hb h=>hi h
    _≤∑q : Quotient s,((quotientPhysicalSupport s q).card-2):=by
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
end EllipsoidFitting.Graph

end

/-! ## `anchored_ledger` -/

section

/-! The exact continuation ledger of the actual classes meeting a
fixed root set. Added rows and anchored classes are both computed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.QuotientAnchorLedger
variable {R : Type*} [Fintype R]
noncomputable local instance anchoredQuotientFintype (s : Setoid R) : Fintype (Quotient s):=Fintype.ofFinite _

end EllipsoidFitting.Graph.QuotientAnchorLedger

end
