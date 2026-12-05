import graph.offdiag.schur.leading
import graph.linear_interval_one_gap
import graph.offdiag.schur.two.walk_clean
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.diagonal_mixed_root_wick
import graph.vertical.initial.local.source
import graph.vertical.initial.source.row_pruning
import graph.wick.copy_partition
import Mathlib.Data.ZMod.Basic
import graph.matching.fiber_uncut_row_label
import graph.finite.quotient.boundary_merge
import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import graph.multi.walk.source_model
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.schur.projected_deficit_decomposition
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.two.slot_row_mate_recovery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import graph.coefficient_contraction
import Mathlib.Data.Fintype.Pi
import graph.finite.incidence
import graph.vertical.stem.row_depth_split
import graph.polynomial.matrix_norm_moments
import graph.projected.identity
import graph.middle.tail_envelope
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.finite.exceptional_count
import graph.vertical.root.pair.generated.continuation_ledger
import graph.wick.matching_edge_chart
import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.finite.uniform_coordinate_restriction
import graph.cycle_ownership
import graph.three
import graph.vertical.initial.mp_defect
import graph.horizontal.source
import Mathlib.Algebra.Order.Ring.Pow
import graph.finite.partition.opened_kernel
import graph.two.matching
import graph.offdiag.schur.root.h2_angular_receiver
import graph.seeded_quartic_row_map_count
import graph.stationary.source_singleton
import graph.stationary.source_singleton_circle_kernel
import graph.offdiag.schur.stationary.source
import graph.stationary.source_terminal_singleton_labels
import graph.finite.quotient.singleton_sector_counts
import graph.offdiag.gram.core.path
import graph.stationary.two_walk_clean
import graph.offdiag.schur.clean.partner_transport

/-!
# Walk clean edge partition

This module collects the following parts, each in its own section:

- `walk_clean_partner_transport`: Exact retained original-cell transport through a distinct-copy clean insertion. All original ports are transported literally, including ports in every unchanged copy. No row or circle hypothesis is ne
- `walk_clean_edge_partition`: Every actual upper Gram edge is either one literal retained old edge or one of the two fresh edges, exactly once. The partition is on original copy/edge indices and makes no generated-support assumpti
-/

/-! ## `walk_clean_partner_transport` -/

section

/-! Exact retained original-cell transport through a distinct-copy
clean insertion. All original ports are transported literally, including
ports in every unchanged copy. No row or circle hypothesis is needed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}

noncomputable def cleanOldEdgeFiber (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (j : I) :
    Fin (setLengths l b c n k j)↪Fin (setLengths l b c (n+1) (k+1) j) := by
  by_cases hjb : j=b
  · subst j
    exact (finCongr (setLengths_left l b c hbc n k)).toEmbedding.trans
      (p.succAboveEmb.trans (finCongr (setLengths_left l b c hbc (n+1) (k+1)).symm).toEmbedding)
  · by_cases hjc : j=c
    · subst j
      exact (finCongr (setLengths_right l b c n k)).toEmbedding.trans
        (q.succAboveEmb.trans (finCongr (setLengths_right l b c (n+1) (k+1)).symm).toEmbedding)
    · exact (finCongr ((setLengths_other l b c j n k hjb hjc).trans
        (setLengths_other l b c j (n+1) (k+1) hjb hjc).symm)).toEmbedding

noncomputable def cleanOldEdge (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) :
    OriginalGramEdge (setLengths l b c n k)↪OriginalGramEdge (setLengths l b c (n+1) (k+1)) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl I) (cleanOldEdgeFiber l b c hbc p q)

omit [Fintype I] in
@[simp] theorem cleanOldEdge_left (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (e : Fin n) :
    cleanOldEdge l b c hbc p q
      ⟨b,⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩⟩=
      ⟨b,⟨(p.succAbove e).val,by
        simpa only [setLengths_left l b c hbc (n+1) (k+1)] using (p.succAbove e).isLt⟩⟩ := by
  change (⟨b,cleanOldEdgeFiber l b c hbc p q b
    ⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩⟩ :
      OriginalGramEdge (setLengths l b c (n+1) (k+1)))=_
  simp only [cleanOldEdgeFiber]
  rfl

omit [Fintype I] in
@[simp] theorem cleanOldEdge_right (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (e : Fin k) :
    cleanOldEdge l b c hbc p q
      ⟨c,⟨e.val,by simpa only [setLengths_right l b c n k] using e.isLt⟩⟩=
      ⟨c,⟨(q.succAbove e).val,by
        simpa only [setLengths_right l b c (n+1) (k+1)] using (q.succAbove e).isLt⟩⟩ := by
  change (⟨c,cleanOldEdgeFiber l b c hbc p q c
    ⟨e.val,by simpa only [setLengths_right l b c n k] using e.isLt⟩⟩ :
      OriginalGramEdge (setLengths l b c (n+1) (k+1)))=_
  simp only [cleanOldEdgeFiber,dite_eq_right (Ne.symm hbc)
    ]
  rfl

omit [Fintype I] in
@[simp] theorem cleanOldEdge_other (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (j : I) (hjb : j≠b) (hjc : j≠c) (e : Fin (l j)) :
    cleanOldEdge l b c hbc p q
      ⟨j,⟨e.val,by simpa only [setLengths_other l b c j n k hjb hjc] using e.isLt⟩⟩=
      ⟨j,⟨e.val,by simpa only [setLengths_other l b c j (n+1) (k+1) hjb hjc] using e.isLt⟩⟩ := by
  change (⟨j,cleanOldEdgeFiber l b c hbc p q j
    ⟨e.val,by simpa only [setLengths_other l b c j n k hjb hjc] using e.isLt⟩⟩ :
      OriginalGramEdge (setLengths l b c (n+1) (k+1)))=_
  simp only [cleanOldEdgeFiber,dite_eq_right hjb,dite_eq_right hjc,Equiv.toEmbedding_apply]
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_edge_partition` -/

section

/-! Every actual upper Gram edge is either one literal retained old
edge or one of the two fresh edges, exactly once. The partition is on
original copy/edge indices and makes no generated-support assumption. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
variable {I : Type} [Fintype I] {n k : ℕ}

noncomputable def cleanFreshEdge (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (j : Fin 2) :
    OriginalGramEdge (setLengths l b c (n+1) (k+1)) :=
  if j=0 then ⟨b,⟨p.val,by simpa only [setLengths_left l b c hbc] using p.isLt⟩⟩
    else ⟨c,⟨q.val,by simpa only [setLengths_right] using q.isLt⟩⟩

omit [Fintype I] in
@[simp] theorem cleanFreshEdge_zero (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) : cleanFreshEdge l b c hbc p q 0=
      ⟨b,⟨p.val,by simpa only [setLengths_left l b c hbc] using p.isLt⟩⟩:=by
  simp only [cleanFreshEdge,ite_true]
omit [Fintype I] in
@[simp] theorem cleanFreshEdge_one (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) : cleanFreshEdge l b c hbc p q 1=
      ⟨c,⟨q.val,by simpa only [setLengths_right] using q.isLt⟩⟩:=by
  simp only [cleanFreshEdge,show (1 : Fin 2)≠0 by decide,ite_false]

omit [Fintype I] in
theorem cleanFreshEdge_injective (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) : Function.Injective (cleanFreshEdge l b c hbc p q) := by
  intro j i he
  fin_cases j <;> fin_cases i
  · rfl
  · change cleanFreshEdge l b c hbc p q (0 : Fin 2)=cleanFreshEdge l b c hbc p q (1 : Fin 2) at he
    rw [cleanFreshEdge_zero,cleanFreshEdge_one] at he
    have hc : b=c:=congrArg Sigma.fst he
    exact (hbc hc).elim
  · change cleanFreshEdge l b c hbc p q (1 : Fin 2)=cleanFreshEdge l b c hbc p q (0 : Fin 2) at he
    rw [cleanFreshEdge_zero,cleanFreshEdge_one] at he
    have hc : c=b:=congrArg Sigma.fst he
    exact (hbc hc.symm).elim
  · rfl

omit [Fintype I] in
theorem cleanOldEdge_ne_fresh (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (a : OriginalGramEdge (setLengths l b c n k)) (j : Fin 2) :
    cleanOldEdge l b c hbc p q a≠cleanFreshEdge l b c hbc p q j := by
  intro he
  fin_cases j
  · change cleanOldEdge l b c hbc p q a=cleanFreshEdge l b c hbc p q (0 : Fin 2) at he
    rw [cleanFreshEdge_zero] at he
    have hc : a.1=b:=by
      have hh:=congrArg Sigma.fst he
      change a.1=b at hh
      exact hh
    rcases a with ⟨i,e⟩
    change i=b at hc
    subst i
    let e0 : Fin n:=⟨e.val,by simpa only [setLengths_left l b c hbc] using e.isLt⟩
    have ha : (⟨b,e⟩ : OriginalGramEdge (setLengths l b c n k))=
        ⟨b,⟨e0.val,by simpa only [setLengths_left l b c hbc] using e0.isLt⟩⟩:=rfl
    rw [ha,cleanOldEdge_left] at he
    exact Fin.succAbove_ne p e0 (Fin.ext (congrArg (fun a : OriginalGramEdge _=>a.2.val) he))
  · change cleanOldEdge l b c hbc p q a=cleanFreshEdge l b c hbc p q (1 : Fin 2) at he
    rw [cleanFreshEdge_one] at he
    have hc : a.1=c:=by
      have hh:=congrArg Sigma.fst he
      change a.1=c at hh
      exact hh
    rcases a with ⟨i,e⟩
    change i=c at hc
    subst i
    let e0 : Fin k:=⟨e.val,by simpa only [setLengths_right] using e.isLt⟩
    have ha : (⟨c,e⟩ : OriginalGramEdge (setLengths l b c n k))=
        ⟨c,⟨e0.val,by simpa only [setLengths_right] using e0.isLt⟩⟩:=rfl
    rw [ha,cleanOldEdge_right] at he
    exact Fin.succAbove_ne q e0 (Fin.ext (congrArg (fun a : OriginalGramEdge _=>a.2.val) he))

omit [Fintype I] in
theorem cleanEdgeSum_injective (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) :
    Function.Injective (Sum.elim (cleanOldEdge l b c hbc p q) (cleanFreshEdge l b c hbc p q)) := by
  intro x y he
  cases x with
  | inl a=>
    cases y with
    | inl d=>exact congrArg Sum.inl ((cleanOldEdge l b c hbc p q).injective he)
    | inr j=>exact (cleanOldEdge_ne_fresh l b c hbc p q a j he).elim
  | inr j=>
    cases y with
    | inl a=>exact (cleanOldEdge_ne_fresh l b c hbc p q a j he.symm).elim
    | inr i=>exact congrArg Sum.inr (cleanFreshEdge_injective l b c hbc p q he)

omit [Fintype I] in
theorem cleanEdgeSum_surjective (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) :
    Function.Surjective (Sum.elim (cleanOldEdge l b c hbc p q) (cleanFreshEdge l b c hbc p q)) := by
  rintro ⟨j,z⟩
  by_cases hjb : j=b
  · subst j
    let z0 : Fin (n+1):=⟨z.val,by simpa only [setLengths_left l b c hbc] using z.isLt⟩
    by_cases hz : z0=p
    · refine ⟨.inr 0,?_⟩
      change cleanFreshEdge l b c hbc p q 0=⟨b,z⟩
      rw [cleanFreshEdge_zero]
      exact congrArg (Sigma.mk b) (Fin.ext (congrArg (fun v : Fin (n+1)=>v.val) hz.symm))
    · obtain ⟨e,he⟩:=Fin.exists_succAbove_eq hz
      refine ⟨.inl ⟨b,⟨e.val,by simpa only [setLengths_left l b c hbc] using e.isLt⟩⟩,?_⟩
      change cleanOldEdge l b c hbc p q ⟨b,_⟩=⟨b,z⟩
      rw [cleanOldEdge_left]
      exact congrArg (Sigma.mk b) (Fin.ext (congrArg (fun v : Fin (n+1)=>v.val) he))
  · by_cases hjc : j=c
    · subst j
      let z0 : Fin (k+1):=⟨z.val,by simpa only [setLengths_right] using z.isLt⟩
      by_cases hz : z0=q
      · refine ⟨.inr 1,?_⟩
        change cleanFreshEdge l b c hbc p q 1=⟨c,z⟩
        rw [cleanFreshEdge_one]
        exact congrArg (Sigma.mk c) (Fin.ext (congrArg (fun v : Fin (k+1)=>v.val) hz.symm))
      · obtain ⟨e,he⟩:=Fin.exists_succAbove_eq hz
        refine ⟨.inl ⟨c,⟨e.val,by simpa only [setLengths_right] using e.isLt⟩⟩,?_⟩
        change cleanOldEdge l b c hbc p q ⟨c,_⟩=⟨c,z⟩
        rw [cleanOldEdge_right]
        exact congrArg (Sigma.mk c) (Fin.ext (congrArg (fun v : Fin (k+1)=>v.val) he))
    · let e : Fin (l j):=⟨z.val,by simpa only [setLengths_other l b c j (n+1) (k+1) hjb hjc] using z.isLt⟩
      refine ⟨.inl ⟨j,⟨e.val,by simpa only [setLengths_other l b c j n k hjb hjc] using e.isLt⟩⟩,?_⟩
      exact cleanOldEdge_other l b c hbc p q j hjb hjc e

noncomputable def cleanOriginalEdgeEquiv (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) :
    OriginalGramEdge (setLengths l b c n k)⊕Fin 2≃OriginalGramEdge (setLengths l b c (n+1) (k+1)):=
  Equiv.ofBijective (Sum.elim (cleanOldEdge l b c hbc p q) (cleanFreshEdge l b c hbc p q))
    ⟨cleanEdgeSum_injective l b c hbc p q,cleanEdgeSum_surjective l b c hbc p q⟩

omit [Fintype I] in
@[simp] theorem cleanOriginalEdgeEquiv_old (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (a : OriginalGramEdge (setLengths l b c n k)) :
    cleanOriginalEdgeEquiv l b c hbc p q (.inl a)=cleanOldEdge l b c hbc p q a:=rfl
omit [Fintype I] in
@[simp] theorem cleanOriginalEdgeEquiv_new (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (j : Fin 2) :
    cleanOriginalEdgeEquiv l b c hbc p q (.inr j)=cleanFreshEdge l b c hbc p q j:=rfl
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end
