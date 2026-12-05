import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.two.walk_clean_end_guards
import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import graph.finite.quotient.singleton_sector_counts

/-!
# Hit index

This module collects the following parts, each in its own section:

- `distinct_writer_chart`: The distinct-copy writer chart is computed solely from the actual ALL-labeled last cell and its mate. Every lower presentation is the literal full retained-source equivalence, with all labels transpor
- `intrinsic_units`: Intrinsic original clean units, without an insertion history. Each unit is the actual noninitial primary strand cell. Its incoming physical row is injective across ALL units and has genuine generated 
-/

/-! ## `distinct_writer_chart` -/

section

/-! The distinct-copy writer chart is computed solely from the actual
ALL-labeled last cell and its mate. Every lower presentation is the
literal full retained-source equivalence, with all labels transported. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left
  setLengths_right setLengths_restore cleanSelectedOriginalEdge
  cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N)

noncomputable def distinctSource : I:=(X.last i).val.1
noncomputable def distinctTarget : I:=(X.mate i).val.1
noncomputable def distinctSourceEdge : Fin (X.length (distinctSource X i)):=(X.last i).val.2
noncomputable def distinctTargetEdge : Fin (X.length (distinctTarget X i)):=(X.mate i).val.2
noncomputable def distinctBaseLength : I→ℕ:=setLengths X.length
  (distinctSource X i) (distinctTarget X i)
  (X.length (distinctSource X i)) (X.length (distinctTarget X i))

theorem distinctBaseLength_eq : distinctBaseLength X i=X.length:=setLengths_restore _ _ _

theorem distinctCopies_ne (hne : X.DistinctAt i) : distinctSource X i≠distinctTarget X i:=
  (X.distinctAt_iff i).mp hne

noncomputable def distinctLengthRaw : RawPairing r (distinctBaseLength X i):=
  rawLengthCast r (distinctBaseLength_eq X i).symm X.raw
noncomputable def distinctLengthLabels : CleanRunLabels r α (distinctBaseLength X i)
    (distinctLengthRaw X i) N:=
  cleanRunLabelsLengthCastEquiv r α (distinctBaseLength_eq X i).symm X.raw N X.labels

variable (hne : X.DistinctAt i)
noncomputable def distinctStationaryRaw :
    StationaryTwoWalkSource.RawPairing
      (TwoWalk.retainedDegree r X.length (distinctSource X i) (distinctTarget X i))
      (X.length (distinctSource X i)) (X.length (distinctTarget X i)):=
  (TwoWalk.rawPairingEquiv r X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i hne) _ _).symm (distinctLengthRaw X i)

noncomputable def distinctBaseRaw : RawPairing r (distinctBaseLength X i):=
  TwoWalk.rawPairingEquiv r X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i hne) _ _ (distinctStationaryRaw X i hne)

theorem distinctBaseRaw_eq : distinctBaseRaw X i hne=distinctLengthRaw X i:=
  Equiv.apply_symm_apply _ _

noncomputable def distinctBaseLabels : CleanRunLabels r α (distinctBaseLength X i)
    (distinctBaseRaw X i hne) N:=
  cleanRunLabelsRawEqEquiv r α (distinctBaseLength X i)
    (distinctBaseRaw_eq X i hne).symm N (distinctLengthLabels X i)
noncomputable def distinctBaseLast : CleanEdge r (distinctBaseLength X i) (distinctBaseRaw X i hne):=
  cleanActiveLast r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
    (distinctBaseLabels X i hne) i
noncomputable def distinctBaseAnchor (j : Fin 2) :
    CleanEdge r (distinctBaseLength X i) (distinctBaseRaw X i hne):=
  cleanActiveAnchor r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
    (distinctBaseLabels X i hne) i j
noncomputable def distinctBaseSide (j : Fin 2) : Fin 2:=
  cleanActiveSide r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
    (distinctBaseLabels X i hne) i j

theorem distinctBaseLast_eq : distinctBaseLast X i hne=
    cleanEdgeRawEqEquiv r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
      (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.last i)):=by
  unfold distinctBaseLast distinctBaseLabels
  rw [cleanActiveLast_rawEq]
  congr 1
  exact cleanActiveLast_lengthCast r α (distinctBaseLength_eq X i).symm X.raw X.labels i

theorem distinctBaseLast_val : (distinctBaseLast X i hne).val=
    cleanSelectedOriginalEdge X.length (distinctSource X i) (distinctTarget X i)
      (distinctCopies_ne X i hne) (distinctSourceEdge X i) (distinctTargetEdge X i) 0:=by
  have hv:=congrArg Subtype.val (distinctBaseLast_eq X i hne)
  have hr:=cleanEdgeRawEqEquiv_val r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
    (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.last i))
  have hl:=cleanEdgeLengthCast_val r (distinctBaseLength_eq X i).symm X.raw (X.last i)
  apply (hv.trans (hr.trans hl)).trans
  rw [cleanSelectedOriginalEdge_zero]
  exact congrArg (Sigma.mk (distinctSource X i)) (Fin.ext rfl)

theorem distinctBaseMate_val :
    (cleanMate r (distinctBaseLength X i) (distinctBaseRaw X i hne)
      (distinctBaseLast X i hne)).val=
    cleanSelectedOriginalEdge X.length (distinctSource X i) (distinctTarget X i)
      (distinctCopies_ne X i hne) (distinctSourceEdge X i) (distinctTargetEdge X i) 1:=by
  have h0:=congrArg (cleanMate r (distinctBaseLength X i) (distinctBaseRaw X i hne))
    (distinctBaseLast_eq X i hne)
  have h1:=cleanEdgeRawEqEquiv_mate r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
    (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.last i))
  have h2:=congrArg (cleanEdgeRawEqEquiv r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm)
    (cleanEdgeLengthCast_mate r (distinctBaseLength_eq X i).symm X.raw (X.last i))
  have hv:=congrArg Subtype.val (h0.trans (h1.trans h2))
  have hr:=cleanEdgeRawEqEquiv_val r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
    (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.mate i))
  have hl:=cleanEdgeLengthCast_val r (distinctBaseLength_eq X i).symm X.raw (X.mate i)
  apply (hv.trans (hr.trans hl)).trans
  rw [cleanSelectedOriginalEdge_one]
  exact congrArg (Sigma.mk (distinctTarget X i)) (Fin.ext rfl)

theorem distinctBaseAnchor_val (j : Fin 2) : (distinctBaseAnchor X i hne j).val=
    cleanSelectedOriginalEdge X.length (distinctSource X i) (distinctTarget X i)
      (distinctCopies_ne X i hne) (distinctSourceEdge X i) (distinctTargetEdge X i) j:=by
  fin_cases j
  · exact distinctBaseLast_val X i hne
  · exact distinctBaseMate_val X i hne

theorem distinctBaseSide_primary : distinctBaseSide X i hne=
    TwoWalk.primarySide (cleanCellData r (distinctBaseLength X i) (distinctBaseRaw X i hne)
      (distinctBaseLast X i hne)).2:=rfl

theorem distinctBase_crossMates :
    StationaryTwoWalkSource.CrossMates
      (TwoWalk.retainedDegree r X.length (distinctSource X i) (distinctTarget X i))
      (distinctSourceEdge X i) (distinctTargetEdge X i) (distinctBaseSide X i hne)
      (distinctStationaryRaw X i hne):=by
  have h:=TwoWalk.crossMates_of_cleanCell r X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i hne) (distinctSourceEdge X i) (distinctTargetEdge X i)
    (distinctBaseRaw X i hne) (distinctBaseLast X i hne)
    (distinctBaseLast_val X i hne) (distinctBaseMate_val X i hne)
  have hh : StationaryTwoWalkSource.CrossMates
      (TwoWalk.retainedDegree r X.length (distinctSource X i) (distinctTarget X i))
      (distinctSourceEdge X i) (distinctTargetEdge X i) (distinctBaseSide X i hne)
      ((TwoWalk.rawPairingEquiv r X.length (distinctSource X i) (distinctTarget X i)
        (distinctCopies_ne X i hne) _ _).symm (distinctBaseRaw X i hne)):=h
  simpa only [distinctBaseRaw,Equiv.symm_apply_apply] using hh

theorem distinctBaseAnchor_label (j : Fin 2) :
    (distinctBaseLabels X i hne).val (Quotient.mk _ (distinctBaseAnchor X i hne j))=(i,j):=by
  rw [show Quotient.mk _ (distinctBaseAnchor X i hne j)=
    cleanLabeledStrand r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
      (distinctBaseLabels X i hne) i j from
    cleanActiveAnchor_class r α _ _ _ i j]
  exact (distinctBaseLabels X i hne).val.apply_symm_apply _

theorem distinctBaseAnchor_stopped (j : Fin 2)
    (d : CleanEdge r (distinctBaseLength X i) (distinctBaseRaw X i hne)) :
    ¬(CleanGoodEnd r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
        (distinctBaseAnchor X i hne j,distinctBaseSide X i hne j) ∧
      gramChronologicalNeighbor (distinctBaseLength X i) (distinctBaseAnchor X i hne j).val
        (distinctBaseSide X i hne j)=some d.val):=by
  rintro ⟨hG,hn⟩
  exact cleanActiveAnchor_no_enabled r α _ _ _ i j d hG hn

theorem distinctBase_rows : NoSingletonRows r α (distinctBaseLength X i) (distinctBaseRaw X i hne):=by
  apply (noSingletonRows_rawEq_iff r α _ (distinctBaseRaw_eq X i hne).symm).mpr
  exact (noSingletonRows_lengthCast_iff r α (distinctBaseLength_eq X i).symm X.raw).mpr X.rows

theorem distinctBase_units (j : Fin N) :
    cleanRunUnits r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
      (distinctBaseLabels X i hne) j=X.units j:=by
  rw [distinctBaseLabels,cleanRunUnits_rawEq]
  exact cleanRunUnits_lengthCast r α (distinctBaseLength_eq X i).symm X.raw X.labels j

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `intrinsic_units` -/

section

/-! Intrinsic original clean units, without an insertion history. Each
unit is the actual noninitial primary strand cell. Its incoming physical
row is injective across ALL units and has genuine generated support two.
Thus collisions can touch only rank-many such units, on any walk tags. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite FiniteCollision
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N)

abbrev IntrinsicUnit := Σi : Fin N,Fin (X.units i)

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
