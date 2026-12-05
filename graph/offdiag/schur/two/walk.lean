import graph.offdiag.schur.two.walk_clean
import graph.stationary.two_walk_clean_row_fibers
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Data.Fintype.CardEmbedding
import graph.finite.quotient.boundary_merge
import graph.stationary.two_walk_clean
import graph.finite.row_slot_substitution_no_return
import graph.finite.exceptional_count
import graph.vertical.diagonal_mixed_root_wick
import graph.vertical.initial.local.source
import graph.vertical.initial.source.row_pruning
import graph.wick.copy_partition
import Mathlib.Data.ZMod.Basic
import graph.matching.fiber_uncut_row_label
import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import graph.stationary.one_walk_clean_raw
import graph.offdiag.schur.stationary.source
import graph.multi.walk.source_model
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.schur.projected_deficit_decomposition
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.polynomial.matrix_norm_moments
import graph.projected.identity
import graph.middle.tail_envelope
import graph.wick.matching_edge_chart
import graph.two.slot_row_mate_recovery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import graph.coefficient_contraction
import Mathlib.Data.Fintype.Pi
import graph.finite.incidence
import graph.vertical.stem.row_depth_split
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.linear_interval_one_gap
import graph.vertical.root.pair.generated.continuation_ledger
import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.finite.uniform_coordinate_restriction
import graph.cycle_ownership
import graph.three
import graph.horizontal.source
import Mathlib.Algebra.Order.Ring.Pow
import graph.vertical.initial.mp_defect
import graph.finite.partition.opened_kernel
import graph.offdiag.schur.root.h2_angular_receiver
import graph.seeded_quartic_row_map_count
import graph.two.matching
import graph.stationary.source_singleton
import graph.stationary.source_singleton_circle_kernel
import graph.stationary.source_terminal_singleton_labels
import graph.finite.quotient.singleton_sector_counts
import graph.multi.walk.clean.ends
import graph.offdiag.schur.clean.partner_transport

/-!
# Walk

This module collects the following parts, each in its own section:

- `walk_clean_admissible`: Full original-source admissibility in the literal two-walk chart. No extra inequalities between unrelated numerical classes are imposed.
- `walk_clean_label_product`: An actual independent row and ordered unequal coordinate pair are exactly the full admissible label fiber of the distinct-copy clean unit. Original source and output values are retained before any sig
- `walk_clean_no_return`: Exact no-return transport in the original coupled source chart. The physical-row predicate, including every retained source slot, is transported by the full literal slot and row equivalences.
- `walk_clean_row_nonsingleton`: The genuine full physical-row nonsingleton predicate is preserved by the distinct-copy clean cell. The sole new class contains exactly the two fresh positions; every old class has its exact old suppor
-/

/-! ## `walk_clean_admissible` -/

section

/-! Full original-source admissibility in the literal two-walk chart.
No extra inequalities between unrelated numerical classes are imposed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
variable {F R C : Type}
abbrev NumericalLabels (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2)) (fc : F→ C)
    (U : Setoid C) (n k : ℕ) (P : RawPairing r n k) (d m : ℕ) :=
  (Quotient (rowSetoid r a n k P)→ Fin m)×(Quotient (circleSetoid r fc n k U P)→ Fin d)
end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `walk_clean_label_product` -/

section

/-! An actual independent row and ordered unequal coordinate pair are
exactly the full admissible label fiber of the distinct-copy clean unit.
Original source and output values are retained before any signed sum. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open CompressedLiftGram
variable {F R C : Type} {n k d m : ℕ}

structure CleanNumericalLabels (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2)) (fc : F→ C)
    (U : Setoid C) (n k : ℕ) (P : RawPairing r n k) (d m : ℕ) where
  old : NumericalLabels r a fc U n k P d m
  freshRow : Fin m
  freshCircle : Fin 2→ Fin d

@[ext] theorem CleanNumericalLabels.ext
    {r : F→ℕ} {a : F→ R ⊕ (Fin 2×Fin 2)} {fc : F→ C} {U : Setoid C} {P : RawPairing r n k}
    {X Y : CleanNumericalLabels r a fc U n k P d m}
    (ho : X.old=Y.old) (hr : X.freshRow=Y.freshRow) (hc : X.freshCircle=Y.freshCircle) : X=Y := by
  cases X;cases Y;cases ho;cases hr;cases hc;rfl

section Labels
variable (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2)) (fc : F→ C) (U : Setoid C)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n k)
  (hP : CrossMates r e f side P)

noncomputable def cleanNumericalLabelsEquiv :
    NumericalLabels r a fc U (n+1) (k+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P) d m≃
      CleanNumericalLabels r a fc U n k P d m where
  toFun X:={
    old:=(fun q=>X.1 ((rowQuotientEquiv r a e f side π P hP).symm (.inl q)),
      fun q=>X.2 ((circleQuotientEquiv r fc U (endpointIndex e (side 0))
        (endpointIndex f (side 1)) side π P).symm (.inl q)))
    freshRow:=X.1 ((rowQuotientEquiv r a e f side π P hP).symm (.inr 0))
    freshCircle:=fun u=>X.2 ((circleQuotientEquiv r fc U (endpointIndex e (side 0))
      (endpointIndex f (side 1)) side π P).symm (.inr u)) }
  invFun X:=(
    fun q=>Sum.elim X.old.1 (fun _=>X.freshRow) (rowQuotientEquiv r a e f side π P hP q),
    fun q=>Sum.elim X.old.2 X.freshCircle (circleQuotientEquiv r fc U (endpointIndex e (side 0))
      (endpointIndex f (side 1)) side π P q))
  left_inv X:=by
    apply Prod.ext
    · funext q
      obtain ⟨z,rfl⟩:=(rowQuotientEquiv r a e f side π P hP).symm.surjective q
      cases z with
      | inl z=>simp only [Equiv.apply_symm_apply,Sum.elim_inl]
      | inr j=>
        have hj : j=0:=Subsingleton.elim _ _
        subst j
        simp only [Equiv.apply_symm_apply,Sum.elim_inr]
    · funext q
      obtain ⟨z,rfl⟩:=(circleQuotientEquiv r fc U (endpointIndex e (side 0))
        (endpointIndex f (side 1)) side π P).symm.surjective q
      cases z <;> simp only [Equiv.apply_symm_apply,Sum.elim_inl,Sum.elim_inr]
  right_inv X:=by
    apply CleanNumericalLabels.ext
    · apply Prod.ext <;> funext q <;> simp only [Equiv.apply_symm_apply,Sum.elim_inl]
    · simp only [Equiv.apply_symm_apply,Sum.elim_inr]
    · funext u;simp only [Equiv.apply_symm_apply,Sum.elim_inr]

include hP in
theorem cleanLabels_old_circle
    (X : NumericalLabels r a fc U (n+1) (k+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P) d m)
    (v : PhysicalCircle C n k) :
    (cleanNumericalLabelsEquiv r a fc U e f side π P hP X).old.2 (Quotient.mk _ v)=
      X.2 (Quotient.mk _ (circleEquiv (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inl v))) := by
  change X.2 ((circleQuotientEquiv r fc U (endpointIndex e (side 0))
    (endpointIndex f (side 1)) side π P).symm (.inl (Quotient.mk _ v)))=_
  have h:=circleQuotientEquiv_old r fc U (endpointIndex e (side 0))
    (endpointIndex f (side 1)) side π P v
  rw [←h,Equiv.symm_apply_apply]

include hP in
theorem cleanLabels_new_circle
    (X : NumericalLabels r a fc U (n+1) (k+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P) d m)
    (j u : Fin 2) :
    (cleanNumericalLabelsEquiv r a fc U e f side π P hP X).freshCircle
      (gramCorePathNewCoordinateLabel π (j,u))=
      X.2 (Quotient.mk _ (circleEquiv (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inr (j,u)))) := by
  change X.2 ((circleQuotientEquiv r fc U (endpointIndex e (side 0))
    (endpointIndex f (side 1)) side π P).symm (.inr (gramCorePathNewCoordinateLabel π (j,u))))=_
  have h:=circleQuotientEquiv_new r fc U (endpointIndex e (side 0))
    (endpointIndex f (side 1)) side π P (j,u)
  rw [←h,Equiv.symm_apply_apply]
end Labels
end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `walk_clean_no_return` -/

section

/-! Exact no-return transport in the original coupled source chart.
The physical-row predicate, including every retained source slot, is
transported by the full literal slot and row equivalences. -/
namespace EllipsoidFitting.Graph.RowSlotSubstitution

theorem noReturnAt_equiv {A B R S : Type*} (P : A→ A) (Q : B→ B)
    (E : A≃B) (J : R↪S) (row : A→ R) (row' : B→ S)
    (hmate : ∀x,Q (E x)=E (P x)) (hrow : ∀x,row' (E x)=J (row x)) (v : R) :
    NoReturnAt row' Q (J v)↔NoReturnAt row P v := by
  constructor
  · intro h x hx he
    apply h (E x) ((hrow x).trans (congrArg J hx))
    rw [hmate,hrow]
    exact congrArg J he
  · intro h z hz he
    obtain ⟨x,rfl⟩:=E.surjective z
    apply h x (J.injective ((hrow x).symm.trans hz))
    have hh : row' (E (P x))=J v:=by simpa only [hmate] using he
    exact J.injective ((hrow (P x)).symm.trans hh)
end EllipsoidFitting.Graph.RowSlotSubstitution

open scoped Classical

end

/-! ## `walk_clean_row_nonsingleton` -/

section

/-! The genuine full physical-row nonsingleton predicate is preserved
by the distinct-copy clean cell. The sole new class contains exactly
the two fresh positions; every old class has its exact old support. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
variable {F R : Type} {n k : ℕ}
section Rows
variable (r : F→ℕ) (a : F→ R⊕(Fin 2×Fin 2)) (e : Fin n) (f : Fin k)
  (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n k)
  (hP : CrossMates r e f side P)
include hP

theorem noSingletonPhysicalRows_iff :
    (∀v : PhysicalRow R (n+1) (k+1),∃w,w≠v ∧
      (rowSetoid r a (n+1) (k+1)
        (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)).r w v)↔
    (∀v : PhysicalRow R n k,∃w,w≠v ∧ (rowSetoid r a n k P).r w v) := by
  constructor
  · intro h v
    obtain ⟨w,hw,hr⟩:=h (rowEquiv e f (.inl v))
    obtain ⟨z,hz⟩:=(oldRowFiberEquiv r a e f side π P hP v).surjective ⟨w,hr⟩
    refine ⟨z.val,?_,z.property⟩
    intro he
    apply hw
    have hh:=congrArg Subtype.val hz
    change rowEquiv e f (.inl z.val)=w at hh
    rw [he] at hh
    exact hh.symm
  · intro h v
    obtain ⟨z,rfl⟩:=(rowEquiv e f).surjective v
    cases z with
    | inl v=>
      obtain ⟨w,hw,hr⟩:=h v
      refine ⟨rowEquiv e f (.inl w),?_,rowSetoid_old_lift r a e f side π P hP hr⟩
      intro he
      exact hw (Sum.inl.inj ((rowEquiv e f).injective he))
    | inr j=>
      refine ⟨rowEquiv e f (.inr j.rev),?_,fresh_rows_related r a e f side π P j.rev j⟩
      intro he
      have hh:=Sum.inr.inj ((rowEquiv e f).injective he)
      fin_cases j <;> norm_num at hh
end Rows
end EllipsoidFitting.Graph.StationaryTwoWalkSource

end
