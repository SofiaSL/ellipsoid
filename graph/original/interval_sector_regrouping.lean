import graph.original.interval_kernel
import graph.core.physical_circle

/-!
# Interval sector regrouping

Actual interval sectors and original-slot Wick regrouping
-/

/-! ## `interval_sector_regrouping` -/

section

/-!
# Actual interval sectors and original-slot Wick regrouping

A literal interval specification chooses the actual nonbacktracking or matched
sector.  Its original-pattern filter constructs the unique injective chain
labeling; no interval-labeling witness is an extra assumption.  Canonical
adjacent marked groups then identify the compensated squares, with all other
original factors retained pointwise, and give the exact surviving Wick sum.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open HorizontalInterval HorizontalJoin

/-- A positive tail and its preceding source in the original, unwrapped word. -/
structure OriginalCollisionInterval (K : ℕ) where
  start : ℕ
  tailPred : ℕ
  end_lt : start+tailPred+1 < K
  centered : Bool

namespace OriginalCollisionInterval

variable {K : ℕ}

abbrev source (I : OriginalCollisionInterval K) : Fin K :=
  sourceBlock I.start I.tailPred I.end_lt

abbrev first (I : OriginalCollisionInterval K) : Fin K :=
  firstBlock I.start I.tailPred I.end_lt

abbrev last (I : OriginalCollisionInterval K) : Fin K :=
  lastBlock I.start I.tailPred I.end_lt

/-- Literal original-pattern support of one of the two random collision
sectors.  The norm correction is treated separately. -/
def Sector (ts : Fin K → Quantitative.DerivationTree) (I : OriginalCollisionInterval K)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) : Prop :=
  OriginalTailKernel ts I.start I.tailPred I.end_lt p ∧
    if I.centered then QuotientReversedIso ts p I.source I.first else
      IntervalNonfresh p I.source I.first I.last ∧
        ¬QuotientReversedIso ts p I.source I.first

/-- This uses the actual finite PairLabeling sector, including its actual
injective tail, rather than a supplied compatibility witness. -/
def ActualSector {d m : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (I : OriginalCollisionInterval K)
    (l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m) : Prop :=
  ∃ L : IntervalLabeling ts l I.start I.tailPred I.end_lt,
    if I.centered then L.labels.BacktracksHead else ¬L.labels.Fresh ∧ ¬L.labels.BacktracksHead

/-- The original filter is exactly the actual product-label sector. -/
theorem actualSector_iff {d m : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (I : OriginalCollisionInterval K)
    (l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m) :
    I.ActualSector ts l ↔ I.Sector ts l.pattern := by
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨L.originalTailKernel ts l I.start I.tailPred I.end_lt,?_⟩
    cases hc : I.centered
    · simp only [hc,Bool.false_eq_true,ite_false] at hL ⊢
      exact ⟨L.nonfresh_iff.mp hL.1,fun h => hL.2 (L.backtracksHead_iff.mpr h)⟩
    · simp only [hc,ite_true] at hL ⊢
      exact L.backtracksHead_iff.mp hL
  · rintro ⟨hK,h⟩
    let L := IntervalLabeling.of_originalTailKernel ts l I.start I.tailPred I.end_lt hK
    refine ⟨L,?_⟩
    cases hc : I.centered
    · simp only [hc,Bool.false_eq_true,ite_false] at h ⊢
      exact ⟨L.nonfresh_iff.mpr h.1,fun hB => h.2 (L.backtracksHead_iff.mp hB)⟩
    · simp only [hc,ite_true] at h ⊢
      exact L.backtracksHead_iff.mpr h

end OriginalCollisionInterval

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
