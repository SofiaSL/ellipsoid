import graph.overlap.dimension_bound
import graph.square.endpoint_balance
import graph.cycle_ownership
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.overlap.rough_count
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.unrestricted_wick_pairing_count
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.cut.partition
import graph.finite.exceptional_count
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.regular.wick_partition
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import graph.exceptional.square_excess
import graph.overlap.wick_global_pairing
import graph.cactus
import graph.core.physical_circle

/-!
# Reflection steps

This module collects the following parts, each in its own section:

- `reflection`: Actual reversal of encoded trace overlap patterns
- `reflection_mates`: Actual Wick mates transport through encoded trace reversal
- `reflection_steps`: Reversal swaps actual FIRST and LAST steps and preserves S steps
-/

/-! ## `reflection` -/

section

/-!
# Actual reversal of encoded trace overlap patterns

Reversal exchanges the trace direction and the boundaries of every encoded
factor by its concrete boundary-symmetry isomorphism. The result is again an
actual overlap pattern of encoded derivation trees, with equivalent vertex
classes and the same original Fourier slots.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection

def reverseTrees {K : ℕ} (ts : Fin K → Quantitative.DerivationTree) (i : Fin K) := ts i.rev

noncomputable def mirrorIso {K : ℕ} (ts : Fin K → Quantitative.DerivationTree) (i : Fin K) :
    BipartiteShape.Iso (CorePhysical.Shapes (reverseTrees ts) i) (CorePhysical.Shapes ts i.rev).transpose :=
  (Cactus.encode (ts i.rev)).transposeIso (Cactus.encode_boundarySymmetric (ts i.rev))

noncomputable def squareEquiv {K : ℕ} (ts : Fin K → Quantitative.DerivationTree) :
    SquareOccurrence (CorePhysical.Shapes (reverseTrees ts)) ≃ SquareOccurrence (CorePhysical.Shapes ts) :=
  (Equiv.sigmaCongrRight (fun i => (mirrorIso ts i).square)).trans
    (reindexSquareOccurrence (CorePhysical.Shapes ts) Fin.revPerm)

noncomputable def circleEquiv {K : ℕ} (ts : Fin K → Quantitative.DerivationTree) :
    CircleOccurrence (CorePhysical.Shapes (reverseTrees ts)) ≃ CircleOccurrence (CorePhysical.Shapes ts) :=
  (Equiv.sigmaCongrRight (fun i => (mirrorIso ts i).circle)).trans
    (reindexCircleOccurrence (CorePhysical.Shapes ts) Fin.revPerm)

@[simp] theorem squareEquiv_apply {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (i : Fin K) (a : Fin (CorePhysical.Shapes (reverseTrees ts) i).squares) :
    squareEquiv ts ⟨i,a⟩=⟨i.rev,(mirrorIso ts i).square a⟩ := rfl

@[simp] theorem circleEquiv_apply {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (i : Fin K) (a : Fin (CorePhysical.Shapes (reverseTrees ts) i).circles) :
    circleEquiv ts ⟨i,a⟩=⟨i.rev,(mirrorIso ts i).circle a⟩ := rfl

theorem nextIndex_rev_nextIndex {K : ℕ} (i : Fin K) :
    nextIndex (nextIndex i).rev=i.rev := by
  apply Fin.ext
  have hi := i.isLt
  change ((K-((i.val+1)%K+1))+1)%K=K-(i.val+1)
  by_cases he : i.val+1=K
  · rw [he,Nat.mod_self]
    have hk : 0 < K := by omega
    simp only [zero_add]
    have hz : K-1+1=K := by omega
    rw [hz,Nat.mod_self]
    omega
  · have hl : i.val+1 < K := by omega
    rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt (by omega)]
    omega

noncomputable def reflected {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) : TraceOverlapPattern (CorePhysical.Shapes (reverseTrees ts)) where
  square := Setoid.comap (squareEquiv ts) p.square
  circle := Setoid.comap (circleEquiv ts) p.circle
  square_injective i a b h := (mirrorIso ts i).square.injective
    (p.square_injective i.rev _ _ h)
  circle_injective i a b h := (mirrorIso ts i).circle.injective
    (p.circle_injective i.rev _ _ h)
  trace_boundary i := by
    change p.circle.r ⟨i.rev,(mirrorIso ts i).circle (CorePhysical.Shapes (reverseTrees ts) i).right⟩
      ⟨(nextIndex i).rev,(mirrorIso ts (nextIndex i)).circle
        (CorePhysical.Shapes (reverseTrees ts) (nextIndex i)).left⟩
    rw [(mirrorIso ts i).right,(mirrorIso ts (nextIndex i)).left]
    have h := p.trace_boundary (nextIndex i).rev
    rw [nextIndex_rev_nextIndex] at h
    exact p.circle.symm h

noncomputable def squareClassEquiv {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) :
    Quotient (reflected ts p).square ≃ Quotient p.square :=
  Quotient.congr (squareEquiv ts) (fun _ _ => Iff.rfl)

noncomputable def circleClassEquiv {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) :
    Quotient (reflected ts p).circle ≃ Quotient p.circle :=
  Quotient.congr (circleEquiv ts) (fun _ _ => Iff.rfl)

@[simp] theorem squareClassEquiv_mk {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (a : SquareOccurrence (CorePhysical.Shapes (reverseTrees ts))) :
    squareClassEquiv ts p (Quotient.mk (reflected ts p).square a)=
      Quotient.mk p.square (squareEquiv ts a) := rfl

@[simp] theorem circleClassEquiv_mk {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (a : CircleOccurrence (CorePhysical.Shapes (reverseTrees ts))) :
    circleClassEquiv ts p (Quotient.mk (reflected ts p).circle a)=
      Quotient.mk p.circle (circleEquiv ts a) := rfl

noncomputable def incidenceEquiv {K : ℕ} (ts : Fin K → Quantitative.DerivationTree) :
    OverlapIncidence (CorePhysical.Shapes (reverseTrees ts)) ≃ OverlapIncidence (CorePhysical.Shapes ts) :=
  (Equiv.sigmaCongrRight (fun i => Equiv.prodCongr
    (mirrorIso ts i).square (mirrorIso ts i).circle)).trans
      (Equiv.sigmaCongrLeft (β := fun i : Fin K =>
      Fin (CorePhysical.Shapes ts i).squares × Fin (CorePhysical.Shapes ts i).circles) Fin.revPerm)

noncomputable def slotEquiv {K : ℕ} (ts : Fin K → Quantitative.DerivationTree) :
    FourierSlotOccurrence (CorePhysical.Shapes (reverseTrees ts)) ≃ FourierSlotOccurrence (CorePhysical.Shapes ts) :=
  Equiv.sigmaCongr (incidenceEquiv ts) (fun a =>
    finCongr ((mirrorIso ts a.1).edge a.2.1 a.2.2).symm)

@[simp] theorem slotEquiv_incidence {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (a : FourierSlotOccurrence (CorePhysical.Shapes (reverseTrees ts))) :
    (slotEquiv ts a).1=incidenceEquiv ts a.1 := rfl

@[simp] theorem slotEquiv_block {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (a : FourierSlotOccurrence (CorePhysical.Shapes (reverseTrees ts))) :
    (slotEquiv ts a).1.1=a.1.1.rev := rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection

end

/-! ## `reflection_mates` -/

section

/-! # Actual Wick mates transport through encoded trace reversal -/

open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection

noncomputable def coordinateEquiv {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) :
    OverlapCoordinate (reflected ts p) ≃ OverlapCoordinate p :=
  Equiv.prodCongr (squareClassEquiv ts p) (circleClassEquiv ts p)

@[simp] theorem coordinateEquiv_slot {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts))
    (a : FourierSlotOccurrence (CorePhysical.Shapes (reverseTrees ts))) :
    coordinateEquiv ts p (overlapCoordinateOf (reflected ts p) a.1)=
      overlapCoordinateOf p (slotEquiv ts a).1 := rfl

noncomputable def reflectedMate {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} (W : OverlapWickWitness p) :
    Equiv.Perm (FourierSlotOccurrence (CorePhysical.Shapes (reverseTrees ts))) :=
  (slotEquiv ts).trans (W.mate.trans (slotEquiv ts).symm)

@[simp] theorem reflectedMate_transport {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence (CorePhysical.Shapes (reverseTrees ts))) :
    slotEquiv ts (reflectedMate ts W a)=W.mate (slotEquiv ts a) := by
  simp only [reflectedMate,Equiv.trans_apply,Equiv.apply_symm_apply]

noncomputable def reflectedPairing {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} (W : OverlapWickWitness p) :
    Wick.Pairing (fun a : FourierSlotOccurrence (CorePhysical.Shapes (reverseTrees ts)) => a.1) :=
  ⟨reflectedMate ts W,
    fun a => by
      apply (slotEquiv ts).injective
      rw [reflectedMate_transport,reflectedMate_transport,W.mate_involutive],
    fun a ha => by
      apply W.mate_factor_ne (slotEquiv ts a)
      have he := congrArg (incidenceEquiv ts) ha
      have ht := congrArg Sigma.fst (reflectedMate_transport ts W a)
      exact ht.symm.trans he⟩

theorem reflectedPairing_preserves {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} (W : OverlapWickWitness p) :
    Wick.PreservesPartition (fun a => overlapCoordinateOf (reflected ts p) a.1)
      (reflectedPairing ts W) := by
  intro a
  apply (coordinateEquiv ts p).injective
  change coordinateEquiv ts p
      (overlapCoordinateOf (reflected ts p) (reflectedMate ts W a).1)=
    coordinateEquiv ts p (overlapCoordinateOf (reflected ts p) a.1)
  rw [coordinateEquiv_slot,coordinateEquiv_slot,reflectedMate_transport]
  exact W.mate_coordinate _

noncomputable def witness {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} (W : OverlapWickWitness p) :
    OverlapWickWitness (reflected ts p) :=
  (overlapWickGlobalPairingEquiv (reflected ts p)).symm
    ⟨reflectedPairing ts W,reflectedPairing_preserves ts W⟩

/-- This is the same actual mate, with its actual factor and slot coordinates
transported. No surrogate pairing is inserted. -/
theorem witness_mate {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence (CorePhysical.Shapes (reverseTrees ts))) :
    slotEquiv ts ((witness ts W).mate a)=W.mate (slotEquiv ts a) := by
  have h := congrArg (fun P => P.val.val a)
    ((overlapWickGlobalPairingEquiv (reflected ts p)).apply_symm_apply
      ⟨reflectedPairing ts W,reflectedPairing_preserves ts W⟩)
  rw [overlapWickGlobalPairingEquiv_mate] at h
  change (witness ts W).mate a=reflectedMate ts W a at h
  rw [h,reflectedMate_transport]

/-- The reflected encoded trace is genuinely nonzero whenever the original
actual witness exists and the dimension is positive. -/
theorem overlapMoment_reflected_ne_zero {K d : ℕ}
    (ts : Fin K → Quantitative.DerivationTree) (hd : 0 < d)
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} (W : OverlapWickWitness p) :
    overlapMoment d (reflected ts p)≠0 :=
  overlapMoment_ne_zero_of_witness (reverseTrees ts) hd (reflected ts p) (witness ts W)

end EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection

end

/-! ## `reflection_steps` -/

section

/-! # Reversal swaps actual FIRST and LAST steps and preserves S steps -/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection

private theorem first_eq_iff {A : Type*} [Fintype A] {K : ℕ}
    (r : Setoid A) (block : A → Fin K) (a : A) :
    firstAppearance r block (Quotient.mk r a)=block a ↔
      ∀ b,r.r a b → block a ≤ block b := by
  constructor
  · intro h b hab
    have hc : Quotient.mk r b=Quotient.mk r a := (Quotient.sound hab).symm
    have hh := firstAppearance_le r block b
    rwa [hc,h] at hh
  · intro h
    apply le_antisymm (firstAppearance_le r block a)
    have hm := Finset.min'_mem (appearanceBlocks r block (Quotient.mk r a))
      (appearanceBlocks_nonempty r block _)
    obtain ⟨b,hb,hc⟩ := (Finset.mem_filter.mp hm).2
    simpa only [firstAppearance,hb] using h b (Quotient.exact hc.symm)

private theorem last_eq_iff {A : Type*} [Fintype A] {K : ℕ}
    (r : Setoid A) (block : A → Fin K) (a : A) :
    lastAppearance r block (Quotient.mk r a)=block a ↔
      ∀ b,r.r a b → block b ≤ block a := by
  constructor
  · intro h b hab
    have hc : Quotient.mk r b=Quotient.mk r a := (Quotient.sound hab).symm
    have hh := le_lastAppearance r block b
    rwa [hc,h] at hh
  · intro h
    apply le_antisymm _ (le_lastAppearance r block a)
    have hm := Finset.max'_mem (appearanceBlocks r block (Quotient.mk r a))
      (appearanceBlocks_nonempty r block _)
    obtain ⟨b,hb,hc⟩ := (Finset.mem_filter.mp hm).2
    simpa only [lastAppearance,hb] using h b (Quotient.exact hc.symm)

private theorem first_pullback_iff_last {A B : Type*} [Fintype A] [Fintype B]
    {K : ℕ} (E : A ≃ B) (r : Setoid B) (aBlock : A → Fin K) (bBlock : B → Fin K)
    (hb : ∀ a,bBlock (E a)=(aBlock a).rev) (a : A) :
    firstAppearance (Setoid.comap E r) aBlock (Quotient.mk _ a)=aBlock a ↔
      lastAppearance r bBlock (Quotient.mk _ (E a))=bBlock (E a) := by
  rw [first_eq_iff,last_eq_iff]
  constructor
  · intro h b hab
    obtain ⟨c,rfl⟩ := E.surjective b
    rw [hb c,hb a,Fin.rev_le_rev]
    exact h c hab
  · intro h b hab
    have hh := h (E b) hab
    rwa [hb b,hb a,Fin.rev_le_rev] at hh

private theorem last_pullback_iff_first {A B : Type*} [Fintype A] [Fintype B]
    {K : ℕ} (E : A ≃ B) (r : Setoid B) (aBlock : A → Fin K) (bBlock : B → Fin K)
    (hb : ∀ a,bBlock (E a)=(aBlock a).rev) (a : A) :
    lastAppearance (Setoid.comap E r) aBlock (Quotient.mk _ a)=aBlock a ↔
      firstAppearance r bBlock (Quotient.mk _ (E a))=bBlock (E a) := by
  rw [last_eq_iff,first_eq_iff]
  constructor
  · intro h b hab
    obtain ⟨c,rfl⟩ := E.surjective b
    rw [hb a,hb c,Fin.rev_le_rev]
    exact h c hab
  · intro h b hab
    have hh := h (E b) hab
    rwa [hb a,hb b,Fin.rev_le_rev] at hh

theorem square_first_iff_last {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (i : Fin K)
    (a : Fin (CorePhysical.Shapes (reverseTrees ts) i).squares) :
    squareFirst (reflected ts p) ⟨i,a⟩=i ↔
      squareLast p ⟨i.rev,(mirrorIso ts i).square a⟩=i.rev :=
  first_pullback_iff_last (squareEquiv ts) p.square Sigma.fst Sigma.fst
    (by intro b; cases b; rfl) ⟨i,a⟩

theorem square_last_iff_first {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (i : Fin K)
    (a : Fin (CorePhysical.Shapes (reverseTrees ts) i).squares) :
    squareLast (reflected ts p) ⟨i,a⟩=i ↔
      squareFirst p ⟨i.rev,(mirrorIso ts i).square a⟩=i.rev :=
  last_pullback_iff_first (squareEquiv ts) p.square Sigma.fst Sigma.fst
    (by intro b; cases b; rfl) ⟨i,a⟩

theorem circle_first_iff_last {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (i : Fin K)
    (a : Fin (CorePhysical.Shapes (reverseTrees ts) i).circles) :
    circleFirst (reflected ts p) ⟨i,a⟩=i ↔
      circleLast p ⟨i.rev,(mirrorIso ts i).circle a⟩=i.rev :=
  first_pullback_iff_last (circleEquiv ts) p.circle Sigma.fst Sigma.fst
    (by intro b; cases b; rfl) ⟨i,a⟩

theorem circle_last_iff_first {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (i : Fin K)
    (a : Fin (CorePhysical.Shapes (reverseTrees ts) i).circles) :
    circleLast (reflected ts p) ⟨i,a⟩=i ↔
      circleFirst p ⟨i.rev,(mirrorIso ts i).circle a⟩=i.rev :=
  last_pullback_iff_first (circleEquiv ts) p.circle Sigma.fst Sigma.fst
    (by intro b; cases b; rfl) ⟨i,a⟩

theorem firstBlock_iff_lastBlock {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (i : Fin K) :
    FirstBlockStep (reflected ts p) i ↔ LastBlockStep p i.rev := by
  constructor
  · rintro ⟨hs,hc⟩
    constructor
    · intro b
      obtain ⟨a,rfl⟩ := (mirrorIso ts i).square.surjective b
      exact (square_first_iff_last ts p i a).mp (hs a)
    · intro b hb
      obtain ⟨a,rfl⟩ := (mirrorIso ts i).circle.surjective b
      apply (circle_first_iff_last ts p i a).mp
      apply hc a
      intro he
      apply hb
      rw [he,(mirrorIso ts i).left]
      rfl
  · rintro ⟨hs,hc⟩
    constructor
    · intro a
      exact (square_first_iff_last ts p i a).mpr (hs _)
    · intro a ha
      apply (circle_first_iff_last ts p i a).mpr
      apply hc _
      intro he
      apply ha
      apply (mirrorIso ts i).circle.injective
      exact he.trans (mirrorIso ts i).left.symm

theorem lastBlock_iff_firstBlock {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (i : Fin K) :
    LastBlockStep (reflected ts p) i ↔ FirstBlockStep p i.rev := by
  constructor
  · rintro ⟨hs,hc⟩
    constructor
    · intro b
      obtain ⟨a,rfl⟩ := (mirrorIso ts i).square.surjective b
      exact (square_last_iff_first ts p i a).mp (hs a)
    · intro b hb
      obtain ⟨a,rfl⟩ := (mirrorIso ts i).circle.surjective b
      apply (circle_last_iff_first ts p i a).mp
      apply hc a
      intro he
      apply hb
      rw [he,(mirrorIso ts i).right]
      rfl
  · rintro ⟨hs,hc⟩
    constructor
    · intro a
      exact (square_last_iff_first ts p i a).mpr (hs _)
    · intro a ha
      apply (circle_last_iff_first ts p i a).mpr
      apply hc _
      intro he
      apply ha
      apply (mirrorIso ts i).circle.injective
      exact he.trans (mirrorIso ts i).right.symm

theorem middleBlock_iff {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (i : Fin K) :
    MiddleBlockStep (reflected ts p) i ↔ MiddleBlockStep p i.rev := by
  simp only [MiddleBlockStep,firstBlock_iff_lastBlock,lastBlock_iff_firstBlock,and_comm]

end EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection

end
