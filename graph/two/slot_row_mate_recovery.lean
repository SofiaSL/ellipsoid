import graph.matching.fiber_uncut_row_label
import graph.wick.matching_edge_chart
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import graph.pointed_label_gluing

/-!
# Slot row mate recovery

This module collects the following parts, each in its own section:

- `matching_no_common_mate_count`: Two original matchings without a shared mate have four-slot components
- `matching_large_component_support`: Actual slots outside four-point PT components have finite excess mass
- `matching_closed_fiber_excess`: Genuine closed-fiber restrictions of two original involutions. Their actual component cardinalities are even; all excess estimates below are finite sums of these literal fiber sizes, with no cycle ora
- `matching_closed_component_fiber`: Exact transport of a whole PT component through an actual closed physical fiber. Every global path stays in the fiber by its two original mate invariances. The inverse retains the literal original ver
- `matching_closed_fiber_excess_sum`: The exact additive PT excess over actual invariant function fibers. The sigma quotient equivalence reconstructs every original component, including empty fibers, without a coverage or component-count 
-/

/-! ## `matching_no_common_mate_count` -/

section

/-! # Two original matchings without a shared mate have four-slot components

The four distinct literal slots v, Pv, Tv, PTv lie in the same actual
joint matching quotient. Summing those genuine fiber lower bounds gives
the exact component count, without a cycle-length oracle.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
variable {V : Type*} [Fintype V]

noncomputable local instance twoMatchingNoCommonQuotientFintype (r : Setoid V) :
    Fintype (Quotient r):=Fintype.ofFinite _

theorem matching_join_fiber_card_ge_four
    (P T : Wick.Pairing (id : V→ V)) (hPT : ∀v,P.val v≠T.val v)
    (C : Quotient (matchingSetoid P ⊔ matchingSetoid T)) :
    4≤ Nat.card {v : V //Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) v=C}:=by
  classical
  let v:=C.out
  let S : Finset V:={v,P.val v,T.val v,P.val (T.val v)}
  have hp : P.val v≠v:=P.property.2 v
  have ht : T.val v≠v:=T.property.2 v
  have hpt : P.val v≠T.val v:=hPT v
  have hpTv : P.val (T.val v)≠v:=by
    intro h
    have hh:=congrArg P.val h
    rw [P.property.1] at hh
    exact hpt hh.symm
  have hpTp : P.val (T.val v)≠P.val v:=fun h=>ht (P.val.injective h)
  have hpTt : P.val (T.val v)≠T.val v:=P.property.2 _
  have hs : S.card=4:=by
    simp [S,hpt,Ne.symm hp,Ne.symm ht,
      Ne.symm hpTv,Ne.symm hpTp,Ne.symm hpTt]
  have hv : Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) v=C:=Quotient.out_eq C
  have hP (x : V) : Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) (P.val x)=
      Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) x:=
    Quotient.sound ((le_sup_left : matchingSetoid P ≤ matchingSetoid P ⊔ matchingSetoid T) (Or.inr rfl))
  have hT (x : V) : Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) (T.val x)=
      Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) x:=
    Quotient.sound ((le_sup_right : matchingSetoid T ≤ matchingSetoid P ⊔ matchingSetoid T) (Or.inr rfl))
  have hsub : S⊆Finset.univ.filter (fun x=>Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) x=C):=by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hP v).trans hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hT v).trans hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hP (T.val v)).trans ((hT v).trans hv)⟩
  have hc:=Finset.card_le_card hsub
  rw [hs] at hc
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hc

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_large_component_support` -/

section

/-! # Actual slots outside four-point PT components have finite excess mass

Every PT fiber has at least four original slots. A larger fiber is
charged directly to its genuine excess, with a conservative factor five.
On a four-point fiber the two literal involutions commute.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber
variable {V : Type*} [Fintype V]

noncomputable local instance largePairQuotientFintype (r : Setoid V) : Fintype (Quotient r):=
  Fintype.ofFinite _

noncomputable def matchingPairComponentCard (P T : Wick.Pairing (id : V→ V))
    (C : Quotient (pairSetoid P T)) : ℕ:=
  Nat.card {x : V //Quotient.mk (pairSetoid P T) x=C}

noncomputable def largePairComponents (P T : Wick.Pairing (id : V→ V)) :
    Finset (Quotient (pairSetoid P T)):=
  Finset.univ.filter (fun C=>4 < matchingPairComponentCard P T C)

noncomputable def largePairSlots (P T : Wick.Pairing (id : V→ V)) : Finset V:=
  Finset.univ.filter (fun x=>Quotient.mk (pairSetoid P T) x∈largePairComponents P T)

theorem largePairSlots_card_eq_sum (P T : Wick.Pairing (id : V→ V)) :
    (largePairSlots P T).card=∑C∈largePairComponents P T,matchingPairComponentCard P T C:=by
  classical
  have h:=Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset V)
    (largePairComponents P T) (fun x=>Quotient.mk (pairSetoid P T) x)
  symm
  simpa only [matchingPairComponentCard,largePairSlots,Nat.card_eq_fintype_card,Fintype.card_subtype] using h

theorem largePairSlots_card_add_twenty_components_le_five_slots
    (P T : Wick.Pairing (id : V→ V)) (hPT : ∀x,P.val x≠T.val x) :
    (largePairSlots P T).card+20*Nat.card (Quotient (pairSetoid P T))≤5*Nat.card V:=by
  classical
  have hb (C : Quotient (pairSetoid P T)) :
      (if C∈largePairComponents P T then matchingPairComponentCard P T C else 0)+20≤
        5*matchingPairComponentCard P T C:=by
    have hfour:=matching_join_fiber_card_ge_four P T hPT C
    change 4 ≤ matchingPairComponentCard P T C at hfour
    by_cases hc : C∈largePairComponents P T
    · have hlarge:=(Finset.mem_filter.mp hc).2
      rw [ite_eq_left hc]
      omega
    · rw [ite_eq_right hc]
      omega
  have hs:=Finset.sum_le_sum (s:=Finset.univ)
    (fun C (_ : C∈(Finset.univ : Finset (Quotient (pairSetoid P T))))=>hb C)
  have hlarge : (∑C : Quotient (pairSetoid P T),
      if C∈largePairComponents P T then matchingPairComponentCard P T C else 0)=
        (largePairSlots P T).card:=by
    rw [Finset.sum_ite_mem_eq]
    exact (largePairSlots_card_eq_sum P T).symm
  have htotal : (∑C : Quotient (pairSetoid P T),matchingPairComponentCard P T C)=Nat.card V:=by
    simpa only [matchingPairComponentCard,Nat.card_sigma] using Nat.card_congr
      (Equiv.sigmaFiberEquiv (fun x : V=>Quotient.mk (pairSetoid P T) x))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_id,←Nat.card_eq_fintype_card] at hs
  rw [hlarge,←Finset.mul_sum,htotal] at hs
  omega

theorem pairComponent_card_four_commute
    (P T : Wick.Pairing (id : V→ V)) (hPT : ∀x,P.val x≠T.val x) (x : V)
    (hc : matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) x)=4) :
    P.val (T.val x)=T.val (P.val x):=by
  classical
  let S : Finset V:={x,P.val x,T.val x,P.val (T.val x)}
  let C:=Quotient.mk (pairSetoid P T) x
  have hp : P.val x≠x:=P.property.2 x
  have ht : T.val x≠x:=T.property.2 x
  have hpt : P.val x≠T.val x:=hPT x
  have hpTx : P.val (T.val x)≠x:=by
    intro h
    have hh:=congrArg P.val h
    rw [P.property.1] at hh
    exact hpt hh.symm
  have hpTp : P.val (T.val x)≠P.val x:=fun h=>ht (P.val.injective h)
  have hpTt : P.val (T.val x)≠T.val x:=P.property.2 _
  have hS : S.card=4:=by
    simp [S,hpt,Ne.symm hp,Ne.symm ht,
      Ne.symm hpTx,Ne.symm hpTp,Ne.symm hpTt]
  have hP (z : V) : Quotient.mk (pairSetoid P T) (P.val z)=Quotient.mk (pairSetoid P T) z:=
    Quotient.sound ((le_sup_left : matchingSetoid P ≤ pairSetoid P T) (Or.inr rfl))
  have hT (z : V) : Quotient.mk (pairSetoid P T) (T.val z)=Quotient.mk (pairSetoid P T) z:=
    Quotient.sound ((le_sup_right : matchingSetoid T ≤ pairSetoid P T) (Or.inr rfl))
  have hsub : S⊆Finset.univ.filter (fun z=>Quotient.mk (pairSetoid P T) z=C):=by
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP x⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT x⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hP (T.val x)).trans (hT x)⟩
  have hcard : (Finset.univ.filter (fun z=>Quotient.mk (pairSetoid P T) z=C)).card=4:=by
    simpa only [matchingPairComponentCard,Nat.card_eq_fintype_card,Fintype.card_subtype] using hc
  have heq : S=Finset.univ.filter (fun z=>Quotient.mk (pairSetoid P T) z=C):=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : T.val (P.val x)∈S:=by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hT (P.val x)).trans (hP x)⟩
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with h|h|h|h
  · have hh:=congrArg T.val h
    rw [T.property.1] at hh
    exact (hpt hh).elim
  · exact (T.property.2 _ h).elim
  · exact (hp (T.val.injective h)).elim
  · exact h.symm

theorem pairMatchings_commute_of_not_mem_largePairSlots
    (P T : Wick.Pairing (id : V→ V)) (hPT : ∀x,P.val x≠T.val x) (x : V)
    (hx : x∉largePairSlots P T) : P.val (T.val x)=T.val (P.val x):=by
  classical
  have hn : ¬4 < matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) x):=by
    intro h
    apply hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hfour:=matching_join_fiber_card_ge_four P T hPT (Quotient.mk (pairSetoid P T) x)
  apply pairComponent_card_four_commute P T hPT x
  change 4 ≤ matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) x) at hfour
  omega

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_closed_fiber_excess` -/

section

/-! Genuine closed-fiber restrictions of two original involutions.
Their actual component cardinalities are even; all excess estimates below
are finite sums of these literal fiber sizes, with no cycle oracle. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber
variable {V C : Type*}

noncomputable def closedFiberMatching (P : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (c : C) :
    Wick.Pairing (id : {v : V //f v=c}→{v : V //f v=c}):=by
  let g : {v : V //f v=c}→{v : V //f v=c}:=fun v=>⟨P.val v.val,(hP v.val).trans v.property⟩
  have hg : ∀v,g (g v)=v:=fun v=>Subtype.ext (P.property.1 v.val)
  exact ⟨⟨g,g,hg,hg⟩,hg,fun v h=>P.property.2 v.val (congrArg Subtype.val h)⟩

theorem closedFiberMatching_val (P : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (c : C) (v : {v : V //f v=c}) :
    ((closedFiberMatching P f hP c).val v).val=P.val v.val:=rfl

theorem closedFiberPairSetoid_eq_comap (P T : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (hT : ∀v,f (T.val v)=f v) (c : C) :
    pairSetoid (closedFiberMatching P f hP c) (closedFiberMatching T f hT c)=
      (pairSetoid P T).comap (Subtype.val : {v : V //f v=c}→ V):=by
  let A:={v : V //f v=c}
  let r:=pairSetoid (closedFiberMatching P f hP c) (closedFiberMatching T f hT c)
  let L : V→ Option (Quotient r):=fun v=>if h : f v=c then some (Quotient.mk r ⟨v,h⟩) else none
  have hLP (v : V) : L (P.val v)=L v:=by
    by_cases hv : f v=c
    · have hp : f (P.val v)=c:=(hP v).trans hv
      simp only [L,dite_eq_left hv,dite_eq_left hp]
      apply congrArg some
      exact Quotient.sound ((le_sup_left : matchingSetoid (closedFiberMatching P f hP c)≤ r) (Or.inr rfl))
    · have hp : f (P.val v)≠c:=fun h=>hv ((hP v).symm.trans h)
      simp only [L,dite_eq_right hv,dite_eq_right hp]
  have hLT (v : V) : L (T.val v)=L v:=by
    by_cases hv : f v=c
    · have ht : f (T.val v)=c:=(hT v).trans hv
      simp only [L,dite_eq_left hv,dite_eq_left ht]
      apply congrArg some
      exact Quotient.sound ((le_sup_right : matchingSetoid (closedFiberMatching T f hT c)≤ r) (Or.inr rfl))
    · have ht : f (T.val v)≠c:=fun h=>hv ((hT v).symm.trans h)
      simp only [L,dite_eq_right hv,dite_eq_right ht]
  have hle : pairSetoid P T≤ Setoid.ker L:=by
    apply sup_le
    · rintro x y (h|h)
      · exact congrArg L h
      · exact (congrArg L h).trans (hLP y)
    · rintro x y (h|h)
      · exact congrArg L h
      · exact (congrArg L h).trans (hLT y)
  apply le_antisymm
  · apply sup_le
    · rintro x y (h|h)
      · subst y
        exact (pairSetoid P T).refl x.val
      · exact (le_sup_left : matchingSetoid P≤ pairSetoid P T) (Or.inr (congrArg Subtype.val h))
    · rintro x y (h|h)
      · subst y
        exact (pairSetoid P T).refl x.val
      · exact (le_sup_right : matchingSetoid T≤ pairSetoid P T) (Or.inr (congrArg Subtype.val h))
  · intro x y h
    have hh : L x.val=L y.val:=hle h
    simp only [L,dite_eq_left x.property,dite_eq_left y.property] at hh
    exact Quotient.exact (Option.some.inj hh)

section Finite
variable [Fintype V]
noncomputable local instance closedExcessQuotientFintype (r : Setoid V) : Fintype (Quotient r):=
  Fintype.ofFinite _

noncomputable def matchingPairExcess (P T : Wick.Pairing (id : V→ V)) : ℤ:=
  (Nat.card V : ℤ)-4*(Nat.card (Quotient (pairSetoid P T)) : ℤ)

theorem matchingPairExcess_eq_sum (P T : Wick.Pairing (id : V→ V)) :
    matchingPairExcess P T=∑q : Quotient (pairSetoid P T),((matchingPairComponentCard P T q : ℤ)-4):=by
  have hc : (∑q : Quotient (pairSetoid P T),matchingPairComponentCard P T q)=Nat.card V:=by
    simpa only [matchingPairComponentCard,Nat.card_sigma] using Nat.card_congr
      (Equiv.sigmaFiberEquiv (Quotient.mk (pairSetoid P T)))
  unfold matchingPairExcess
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Nat.cast_sum,hc,←Nat.card_eq_fintype_card]
  ring

theorem matchingPairExcess_ge_sum_on (P T : Wick.Pairing (id : V→ V))
    (hPT : ∀v,P.val v≠T.val v) (F : Finset (Quotient (pairSetoid P T))) :
    (∑q∈F,((matchingPairComponentCard P T q : ℤ)-4))≤ matchingPairExcess P T:=by
  rw [matchingPairExcess_eq_sum]
  have hnon (q : Quotient (pairSetoid P T)) : 0≤ (matchingPairComponentCard P T q : ℤ)-4:=by
    have h:=matching_join_fiber_card_ge_four P T hPT q
    change 4≤ matchingPairComponentCard P T q at h
    omega
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) (fun q _ _=>hnon q)

theorem matchingPairExcess_nonneg (P T : Wick.Pairing (id : V→ V))
    (hPT : ∀v,P.val v≠T.val v) : 0≤ matchingPairExcess P T:=by
  simpa only [Finset.sum_empty] using matchingPairExcess_ge_sum_on P T hPT ∅

theorem matchingPairExcess_ge_component (P T : Wick.Pairing (id : V→ V))
    (hPT : ∀v,P.val v≠T.val v) (q : Quotient (pairSetoid P T)) :
    (matchingPairComponentCard P T q : ℤ)-4≤ matchingPairExcess P T:=by
  simpa only [Finset.sum_singleton] using matchingPairExcess_ge_sum_on P T hPT {q}

end Finite
end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_closed_component_fiber` -/

section

/-! Exact transport of a whole PT component through an actual closed
physical fiber. Every global path stays in the fiber by its two original
mate invariances. The inverse retains the literal original vertex. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber
variable {V C : Type*}

theorem pairSetoid_le_invariant_kernel (P T : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (hT : ∀v,f (T.val v)=f v) :
    pairSetoid P T≤ Setoid.ker f:=by
  apply sup_le
  · rintro x y (h|h)
    · exact congrArg f h
    · exact (congrArg f h).trans (hP y)
  · rintro x y (h|h)
    · exact congrArg f h
    · exact (congrArg f h).trans (hT y)

noncomputable def closedFiberPair_componentFiberEquiv (P T : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (hT : ∀v,f (T.val v)=f v) (c : C)
    (z : {v : V //f v=c}) :
    {w : {v : V //f v=c} //
      Quotient.mk (pairSetoid (closedFiberMatching P f hP c) (closedFiberMatching T f hT c)) w=
        Quotient.mk (pairSetoid (closedFiberMatching P f hP c) (closedFiberMatching T f hT c)) z} ≃
    {w : V //Quotient.mk (pairSetoid P T) w=Quotient.mk (pairSetoid P T) z.val} where
  toFun w:=⟨w.val.val,by
    apply Quotient.sound
    have h:=Quotient.exact w.property
    have heq:=congrArg (fun r : Setoid {v : V //f v=c}=>r.r w.val z)
      (closedFiberPairSetoid_eq_comap P T f hP hT c)
    exact heq.mp h⟩
  invFun w:=by
    have hglobal : (pairSetoid P T).r w.val z.val:=Quotient.exact w.property
    have hf : f w.val=c:=((pairSetoid_le_invariant_kernel P T f hP hT) hglobal).trans z.property
    refine ⟨⟨w.val,hf⟩,?_⟩
    apply Quotient.sound
    rw [closedFiberPairSetoid_eq_comap]
    exact hglobal
  left_inv w:=by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv w:=by
    apply Subtype.ext
    rfl

theorem matchingPairComponentCard_closedFiber_at [Fintype V]
    (P T : Wick.Pairing (id : V→ V)) (f : V→ C)
    (hP : ∀v,f (P.val v)=f v) (hT : ∀v,f (T.val v)=f v) (c : C)
    (z : {v : V //f v=c}) :
    matchingPairComponentCard (closedFiberMatching P f hP c) (closedFiberMatching T f hT c)
      (Quotient.mk _ z)=matchingPairComponentCard P T (Quotient.mk _ z.val):=
  Nat.card_congr (closedFiberPair_componentFiberEquiv P T f hP hT c z)

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_closed_fiber_excess_sum` -/

section

/-! The exact additive PT excess over actual invariant function fibers.
The sigma quotient equivalence reconstructs every original component,
including empty fibers, without a coverage or component-count premise. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber
variable {V C : Type*} [Fintype V] [Fintype C]
noncomputable local instance fiberSumQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def invariantFiberQuotientEquiv (r : Setoid V) (f : V→ C)
    (hf : r≤ Setoid.ker f) :
    (Σc : C,Quotient (r.comap (Subtype.val : {v : V //f v=c}→ V)))≃Quotient r:=
  .trans (.symm <| .sigmaCongrRight fun c=>.subtypeQuotientEquivQuotientSubtype
    (s₁:=r) (s₂:=r.comap Subtype.val) (fun v=>f v=c)
    (fun q=>q.lift f (fun _ _ h=>hf h)=c) (fun _=>Iff.rfl) (fun _ _=>Iff.rfl))
    (.sigmaFiberEquiv (fun q : Quotient r=>q.lift f (fun _ _ h=>hf h)))

theorem invariantFiber_card_sum (f : V→ C) :
    (∑c : C,Nat.card {v : V //f v=c})=Nat.card V:=by
  simpa only [Nat.card_sigma] using Nat.card_congr (Equiv.sigmaFiberEquiv f)

theorem closedFiberPair_classes_sum (P T : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (hT : ∀v,f (T.val v)=f v) :
    (∑c : C,Nat.card (Quotient (pairSetoid
      (closedFiberMatching P f hP c) (closedFiberMatching T f hT c))))=
      Nat.card (Quotient (pairSetoid P T)):=by
  have h (c : C) : Nat.card (Quotient (pairSetoid
      (closedFiberMatching P f hP c) (closedFiberMatching T f hT c)))=
      Nat.card (Quotient ((pairSetoid P T).comap (Subtype.val : {v : V //f v=c}→ V))):=by
    rw [closedFiberPairSetoid_eq_comap]
  calc
    _=∑c : C,Nat.card (Quotient ((pairSetoid P T).comap
        (Subtype.val : {v : V //f v=c}→ V))):=Finset.sum_congr rfl (fun c _=>h c)
    _=Nat.card (Quotient (pairSetoid P T)):=by
      simpa only [Nat.card_sigma] using Nat.card_congr
        (invariantFiberQuotientEquiv (pairSetoid P T) f
          (pairSetoid_le_invariant_kernel P T f hP hT))

theorem closedFiberPair_excess_sum (P T : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (hT : ∀v,f (T.val v)=f v) :
    (∑c : C,matchingPairExcess (closedFiberMatching P f hP c)
      (closedFiberMatching T f hT c))=matchingPairExcess P T:=by
  unfold matchingPairExcess
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [←Nat.cast_sum,invariantFiber_card_sum,←Nat.cast_sum,
    closedFiberPair_classes_sum P T f hP hT]

end EllipsoidFitting.Graph.MatchingEdges

end
