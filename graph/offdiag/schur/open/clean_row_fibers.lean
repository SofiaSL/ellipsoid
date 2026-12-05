import graph.stationary.open_clean
import graph.stationary.open_clean_row_fibers
import graph.offdiag.schur.stationary.source
import Mathlib.Data.Fintype.CardEmbedding
import graph.offdiag.schur.two.walk
import graph.offdiag.schur.leading
import graph.linear_interval_one_gap
import graph.offdiag.schur.clean.partner_transport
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
import graph.stationary.source_terminal_singleton_labels
import graph.finite.quotient.singleton_sector_counts
import graph.offdiag.gram.core.path
import graph.offdiag.schur.two.walk_clean
import graph.stationary.two_walk_clean
import graph.offdiag.gram.core.path_finite_weight

/-!
# Clean row fibers

This module collects the following parts, each in its own section:

- `clean_partner_transport`: Literal transport of every retained original Gram cell through the same-copy open insertion. The edge map is injective, and all four ports are transported by the original-slot embedding. No row, circl
- `clean_edge_partition`: Every original Gram edge of a same-copy open insertion is uniquely old or one of the two genuine fresh edges, including terminal gaps. This partition has no generated support or clean-carrier premise.
-/

/-! ## `clean_partner_transport` -/

section

/-! Literal transport of every retained original Gram cell through the
same-copy open insertion. The edge map is injective, and all four ports
are transported by the original-slot embedding. No row, circle or
numerical kernel assumption is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def openCleanOldEdgeFiber (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (j : I) :
    Fin (setLength l b n j)↪Fin (setLength l b (n+2) j) := by
  by_cases hj : j=b
  · subst j
    exact (finCongr (setLength_same l b n)).toEmbedding.trans
      ((Function.Embedding.inl.trans (FiniteOpenDoubleGap.edgeEquiv L).toEmbedding).trans
        (finCongr (setLength_same l b (n+2)).symm).toEmbedding)
  · exact (finCongr ((setLength_other l b j n hj).trans
      (setLength_other l b j (n+2) hj).symm)).toEmbedding

noncomputable def openCleanOldEdge (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) :
    OriginalGramEdge (setLength l b n)↪OriginalGramEdge (setLength l b (n+2)) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl I) (openCleanOldEdgeFiber l b L)

omit [Fintype I] in
@[simp] theorem openCleanOldEdge_selected (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (e : Fin n) :
    openCleanOldEdge l b L ⟨b,⟨e.val,by simpa only [setLength_same] using e.isLt⟩⟩=
      ⟨b,⟨(FiniteOpenDoubleGap.edgeEquiv L (.inl e)).val,by
        simpa only [setLength_same] using (FiniteOpenDoubleGap.edgeEquiv L (.inl e)).isLt⟩⟩ := by
  change (⟨b,openCleanOldEdgeFiber l b L b
    ⟨e.val,by simpa only [setLength_same] using e.isLt⟩⟩ :
      OriginalGramEdge (setLength l b (n+2)))=_
  simp only [openCleanOldEdgeFiber
    ]; rfl

omit [Fintype I] in
@[simp] theorem openCleanOldEdge_other (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (j : I) (hj : j≠b) (e : Fin (l j)) :
    openCleanOldEdge l b L ⟨j,⟨e.val,by simpa only [setLength_other l b j n hj] using e.isLt⟩⟩=
      ⟨j,⟨e.val,by simpa only [setLength_other l b j (n+2) hj] using e.isLt⟩⟩ := by
  change (⟨j,openCleanOldEdgeFiber l b L j
    ⟨e.val,by simpa only [setLength_other l b j n hj] using e.isLt⟩⟩ :
      OriginalGramEdge (setLength l b (n+2)))=_
  simp only [openCleanOldEdgeFiber,dite_eq_right hj,Equiv.toEmbedding_apply]
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_edge_partition` -/

section

/-! Every original Gram edge of a same-copy open insertion is uniquely
old or one of the two genuine fresh edges, including terminal gaps.
This partition has no generated support or clean-carrier premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def openCleanFreshEdge (l : I → ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n)
    (j : Fin 2) : OriginalGramEdge (setLength l b (n+2)) :=
  ⟨b,⟨(FiniteOpenDoubleGap.edgeEquiv L (.inr j)).val,by
    simpa only [setLength_same] using (FiniteOpenDoubleGap.edgeEquiv L (.inr j)).isLt⟩⟩

omit [Fintype I] in
theorem openCleanFreshEdge_injective (l : I → ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n) :
    Function.Injective (openCleanFreshEdge l b L) := by
  intro j i he
  have hi : FiniteOpenDoubleGap.edgeEquiv L (.inr j)=FiniteOpenDoubleGap.edgeEquiv L (.inr i):=
    Fin.ext (congrArg (fun a : OriginalGramEdge (setLength l b (n+2)) => a.2.val) he)
  exact Sum.inr.inj ((FiniteOpenDoubleGap.edgeEquiv L).injective hi)

omit [Fintype I] in
theorem openCleanOldEdge_ne_fresh (l : I → ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n)
    (a : OriginalGramEdge (setLength l b n)) (j : Fin 2) :
    openCleanOldEdge l b L a≠openCleanFreshEdge l b L j := by
  intro he
  have hc : a.1=b:=congrArg Sigma.fst he
  rcases a with ⟨i,e⟩
  change i=b at hc
  subst i
  let e0 : Fin n:=⟨e.val,by simpa only [setLength_same] using e.isLt⟩
  have ha : (⟨b,e⟩ : OriginalGramEdge (setLength l b n))=
      ⟨b,⟨e0.val,by simpa only [setLength_same] using e0.isLt⟩⟩ := rfl
  rw [ha,openCleanOldEdge_selected] at he
  have hi : FiniteOpenDoubleGap.edgeEquiv L (.inl e0)=FiniteOpenDoubleGap.edgeEquiv L (.inr j):=
    Fin.ext (congrArg (fun a : OriginalGramEdge (setLength l b (n+2)) => a.2.val) he)
  have hh:=(FiniteOpenDoubleGap.edgeEquiv L).injective hi
  cases hh

omit [Fintype I] in
theorem openCleanEdgeSum_injective (l : I → ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n) :
    Function.Injective (Sum.elim (openCleanOldEdge l b L) (openCleanFreshEdge l b L)) := by
  intro x y he
  cases x with
  | inl a => cases y with
    | inl d => exact congrArg Sum.inl ((openCleanOldEdge l b L).injective he)
    | inr j => exact (openCleanOldEdge_ne_fresh l b L a j he).elim
  | inr j => cases y with
    | inl a => exact (openCleanOldEdge_ne_fresh l b L a j he.symm).elim
    | inr i => exact congrArg Sum.inr (openCleanFreshEdge_injective l b L he)

omit [Fintype I] in
theorem openCleanEdgeSum_surjective (l : I → ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n) :
    Function.Surjective (Sum.elim (openCleanOldEdge l b L) (openCleanFreshEdge l b L)) := by
  rintro ⟨j,z⟩
  by_cases hj : j=b
  · subst j
    let z0 : Fin (n+2):=⟨z.val,by simpa only [setLength_same] using z.isLt⟩
    obtain ⟨x,hx⟩:=(FiniteOpenDoubleGap.edgeEquiv L).surjective z0
    cases x with
    | inl e =>
      refine ⟨.inl ⟨b,⟨e.val,by simpa only [setLength_same] using e.isLt⟩⟩,?_⟩
      change openCleanOldEdge l b L ⟨b,_⟩=⟨b,z⟩
      rw [openCleanOldEdge_selected]
      exact congrArg (Sigma.mk b) (Fin.ext (congrArg (fun v : Fin (n+2) => v.val) hx))
    | inr i =>
      refine ⟨.inr i,?_⟩
      change openCleanFreshEdge l b L i=⟨b,z⟩
      exact congrArg (Sigma.mk b) (Fin.ext (congrArg (fun v : Fin (n+2) => v.val) hx))
  · let e : Fin (l j):=⟨z.val,by simpa only [setLength_other l b j (n+2) hj] using z.isLt⟩
    refine ⟨.inl ⟨j,⟨e.val,by simpa only [setLength_other l b j n hj] using e.isLt⟩⟩,?_⟩
    exact openCleanOldEdge_other l b L j hj e

noncomputable def openCleanOriginalEdgeEquiv (l : I → ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) :
    OriginalGramEdge (setLength l b n) ⊕ Fin 2 ≃ OriginalGramEdge (setLength l b (n+2)) :=
  Equiv.ofBijective (Sum.elim (openCleanOldEdge l b L) (openCleanFreshEdge l b L))
    ⟨openCleanEdgeSum_injective l b L,openCleanEdgeSum_surjective l b L⟩

omit [Fintype I] in
@[simp] theorem openCleanOriginalEdgeEquiv_old (l : I → ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (a : OriginalGramEdge (setLength l b n)) :
    openCleanOriginalEdgeEquiv l b L (.inl a)=openCleanOldEdge l b L a := rfl
omit [Fintype I] in
@[simp] theorem openCleanOriginalEdgeEquiv_new (l : I → ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (j : Fin 2) :
    openCleanOriginalEdgeEquiv l b L (.inr j)=openCleanFreshEdge l b L j := rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
