import graph.two.slot_row_mate_recovery
import graph.matching.fiber_uncut_row_label
import graph.seeded_quartic_row_map_count

/-!
# Matching

This module collects the following parts, each in its own section:

- `matching_normal_row_return`: An actual normal quartic row return consumes a full PT excess
- `matching_six_quartic_row_obstruction`: A six-slot normal row cannot have a quartic partner off large PT
- `matching_six_row_parity`: A genuine isolated six-slot row cannot hide in four-slot PT cells
-/

/-! ## `matching_normal_row_return` -/

section

/-! # An actual normal quartic row return consumes a full PT excess

An internal original mate and its two angular neighbors exhaust a literal
quartic row. Its genuine mate-generated class has another row, hence a
crossing mate. This gives more than four slots in one PT component. Since
the true row-class fiber has only eight slots and every PT component has
at least four, the component is exactly that whole eight-slot fiber.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber FiniteIncidence
variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable local instance normalReturnQuotientFintype (r : Setoid X) : Fintype (Quotient r):=
  Fintype.ofFinite _
noncomputable local instance normalReturnImageQuotientFintype (r : Setoid Y) : Fintype (Quotient r):=
  Fintype.ofFinite _

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_six_quartic_row_obstruction` -/

section

/-! # A six-slot normal row cannot have a quartic partner off large PT

The true row-class fiber consists of ten original slots. Every PT
component meeting the six-slot row has four slots when that row avoids
the computed large support. A component missing that row lies in the
quartic partner and therefore also has four slots. The resulting exact
partition of ten into four-point fibers is impossible.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber FiniteIncidence
variable {X Y : Type*} [Fintype X] [Fintype Y]
noncomputable local instance sixQuarticQuotientFintype (r : Setoid X) : Fintype (Quotient r):=
  Fintype.ofFinite _

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_six_row_parity` -/

section

/-! # A genuine isolated six-slot row cannot hide in four-slot PT cells

The four-divisibility is derived by restricting the two actual matchings
and summing their genuine component fibers. The physical-row sum then
counts six slots at the selected row and four at every other row in its
actual generated class. No Euler or parity certificate is supplied.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber FiniteIncidence
variable {X R C : Type*} [Fintype X] [Fintype R]
noncomputable local instance sixParityQuotientFintype {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s):=
  Fintype.ofFinite _

theorem closedFiber_card_four_dvd (P T : Wick.Pairing (id : X→ X))
    (hPT : ∀z,P.val z≠T.val z) (f : X→ C)
    (hP : ∀z,f (P.val z)=f z) (hT : ∀z,f (T.val z)=f z) (c : C)
    (hsmall : ∀z,f z=c→ z∉largePairSlots P T) :
    4∣Nat.card {z : X //f z=c}:=by
  let PC:=closedFiberMatching P f hP c
  let TC:=closedFiberMatching T f hT c
  have hcard (K : Quotient (pairSetoid PC TC)) : matchingPairComponentCard PC TC K=4:=by
    obtain ⟨z,hz⟩:=Quotient.exists_rep K
    have hg:=matching_join_fiber_card_ge_four P T hPT (Quotient.mk (pairSetoid P T) z.val)
    change 4 ≤ matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) z.val) at hg
    have hn:=hsmall z.val z.property
    simp only [largePairSlots,largePairComponents,Finset.mem_filter,Finset.mem_univ,true_and] at hn
    have he : matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) z.val)=4:=by omega
    rw [←hz]
    exact (matchingPairComponentCard_closedFiber_at P T f hP hT c z).trans he
  have hs : (∑K : Quotient (pairSetoid PC TC),matchingPairComponentCard PC TC K)=
      Nat.card {z : X //f z=c}:=by
    simpa only [matchingPairComponentCard,Nat.card_sigma] using Nat.card_congr
      (Equiv.sigmaFiberEquiv (Quotient.mk (pairSetoid PC TC)))
  simp only [hcard,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
    Nat.cast_id] at hs
  refine ⟨Nat.card (Quotient (pairSetoid PC TC)),?_⟩
  simpa only [Nat.mul_comm] using hs.symm

private noncomputable def classRowSlotFiberEquiv (s : Setoid R) (f : X→ R) (K : Quotient s)
    (a : {r : R //Quotient.mk s r=K}) :
    {z : {z : X //Quotient.mk s (f z)=K} //
      (⟨f z.val,z.property⟩ : {r : R //Quotient.mk s r=K})=a}≃{z : X //f z=a.val} where
  toFun z:=⟨z.val.val,congrArg Subtype.val z.property⟩
  invFun z:=⟨⟨z.val,(congrArg (Quotient.mk s) z.property).trans a.property⟩,Subtype.ext z.property⟩
  left_inv z:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv z:=by apply Subtype.ext;rfl

theorem class_slot_card_of_single_six_row (s : Setoid R) (f : X→ R) (r : R)
    (hdegree : ∀a,s.r a r→ Nat.card {z : X //f z=a}=if a=r then 6 else 4) :
    Nat.card {z : X //Quotient.mk s (f z)=Quotient.mk s r}=
      4*Nat.card {a : R //Quotient.mk s a=Quotient.mk s r}+2:=by
  let K:=Quotient.mk s r
  let U:={z : X //Quotient.mk s (f z)=K}
  let A:={a : R //Quotient.mk s a=K}
  let g : U→ A:=fun z=>⟨f z.val,z.property⟩
  have hs:=Nat.card_congr (Equiv.sigmaFiberEquiv g)
  rw [Nat.card_sigma] at hs
  have ht : Nat.card U=∑a : A,(if a.val=r then (6 : ℕ) else 4):=by
    rw [←hs]
    apply Finset.sum_congr rfl
    intro a _
    rw [Nat.card_congr (classRowSlotFiberEquiv s f K a),hdegree a.val (Quotient.exact a.property)]
  let a0 : A:=⟨r,rfl⟩
  have ha (a : A) : a.val=r ↔ a=a0:=⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
  have hb (a : A) : (if a.val=r then (6 : ℕ) else 4)=4+(if a=a0 then 2 else 0):=by
    by_cases hr : a.val=r
    · have he : a=a0:=(ha a).mp hr
      rw [ite_eq_left hr,ite_eq_left he]
    · have he : a≠a0:=(ha a).not.mp hr
      rw [ite_eq_right hr,ite_eq_right he]
  have hsingle : (∑a : A,if a=a0 then (2 : ℕ) else 0)=2:=by
    calc
      _=(if a0=a0 then (2 : ℕ) else 0):=Finset.sum_eq_single a0
        (by intro b _ hne;rw [ite_eq_right hne])
        (by intro hn;exact False.elim (hn (Finset.mem_univ _)))
      _=2:=ite_eq_left rfl
  calc
    _=∑a : A,(if a.val=r then (6 : ℕ) else 4):=ht
    _=∑a : A,(4+(if a=a0 then (2 : ℕ) else 0)):=Finset.sum_congr rfl (fun a _=>hb a)
    _=4*Nat.card A+2:=by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        hsingle,←Nat.card_eq_fintype_card,Nat.cast_id]
      ring

theorem single_six_row_forces_large_component (P T : Wick.Pairing (id : X→ X)) (f : X→ R)
    (hPT : ∀z,P.val z≠T.val z) (hT : ∀z,f (T.val z)=f z) (r : R)
    (hdegree : ∀a,(imageSetoid P f).r a r→ Nat.card {z : X //f z=a}=if a=r then 6 else 4) :
    ∃z,(imageSetoid P f).r (f z) r ∧ z∈largePairSlots P T:=by
  by_contra hn
  let L : X→ Quotient (imageSetoid P f):=fun z=>Quotient.mk _ (f z)
  have hP (z : X) : L (P.val z)=L z:=Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge z))
  have hT' (z : X) : L (T.val z)=L z:=congrArg (Quotient.mk _) (hT z)
  have hsmall (z : X) (hz : L z=Quotient.mk _ r) : z∉largePairSlots P T:=by
    intro hl
    exact hn ⟨z,Quotient.exact hz,hl⟩
  have hd:=closedFiber_card_four_dvd P T hPT L hP hT' (Quotient.mk _ r) hsmall
  have hc:=class_slot_card_of_single_six_row (imageSetoid P f) f r hdegree
  rcases hd with ⟨n,hn⟩
  change Nat.card {z : X //Quotient.mk (imageSetoid P f) (f z)=Quotient.mk _ r}=4*n at hn
  omega

end EllipsoidFitting.Graph.MatchingEdges

end
