import graph.block.appearances
import random_matrix.hermite_wick
import graph.overlap.dimension_bound
import graph.dimension_deficit
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Rough count

This module collects the following parts, each in its own section:

- `positivity`: Nonnegative Gaussian overlap weights
- `rotation`: Cyclic reindexing of actual trace overlap patterns
- `rough_count`: Finite upper bounds on actual Wick contraction counts
-/

/-! ## `positivity` -/

section

/-!
# Nonnegative Gaussian overlap weights

The full finite-family Hermite Wick formula makes each scalar coordinate
moment nonnegative. The descending factorials counting injective quotient
labels are nonnegative as well. No dimension or graph-degree restriction is
needed for these facts.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem overlapCoordinateMoment_nonneg {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (s : Quotient p.square) (c : Quotient p.circle) :
    0 ≤ overlapCoordinateMoment d p s c := by
  classical
  let I := Σ i : Fin k, Fin (τ i).squares × Fin (τ i).circles
  let degree (a : I) : ℕ :=
    if Quotient.mk p.square ⟨a.1, a.2.1⟩ = s ∧
        Quotient.mk p.circle ⟨a.1, a.2.2⟩ = c
    then (τ a.1).index a.2.1 a.2.2 else 0
  have h := Wick.integral_hermite_product_nonneg d degree
  simpa only [overlapCoordinateMoment, I, degree, Fintype.prod_sigma,
    Fintype.prod_prod_type, apply_ite, sampleHermite_zero, eval_one] using h

theorem overlapMoment_nonneg {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) : 0 ≤ overlapMoment d p := by
  unfold overlapMoment
  exact Finset.prod_nonneg (fun s _ =>
    Finset.prod_nonneg (fun c _ => overlapCoordinateMoment_nonneg d p s c))

theorem overlapWeight_nonneg {k : ℕ} {τ : Fin k → BipartiteShape}
    (d m : ℕ) (p : TraceOverlapPattern τ) : 0 ≤ overlapWeight d m p := by
  unfold overlapWeight
  change 0 ≤ (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
    (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * overlapMoment d p
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (overlapMoment_nonneg d p)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `rotation` -/

section

/-!
# Cyclic reindexing of actual trace overlap patterns

A permutation commuting with the cyclic successor pulls an overlap pattern
back to the reordered blocks. The construction transports the occurrence
setoids themselves, retaining their quotient classes and scalar moments.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

/-- The reordered square occurrences map to their original occurrences. -/
def reindexSquareOccurrence {k : ℕ} (τ : Fin k → BipartiteShape)
    (e : Fin k ≃ Fin k) : SquareOccurrence (fun i => τ (e i)) ≃ SquareOccurrence τ :=
  Equiv.sigmaCongrLeft (β := fun i => Fin (τ i).squares) e

/-- The reordered circle occurrences map to their original occurrences. -/
def reindexCircleOccurrence {k : ℕ} (τ : Fin k → BipartiteShape)
    (e : Fin k ≃ Fin k) : CircleOccurrence (fun i => τ (e i)) ≃ CircleOccurrence τ :=
  Equiv.sigmaCongrLeft (β := fun i => Fin (τ i).circles) e

@[simp] theorem reindexSquareOccurrence_apply {k : ℕ} (τ : Fin k → BipartiteShape)
    (e : Fin k ≃ Fin k) (i : Fin k) (b : Fin (τ (e i)).squares) :
    reindexSquareOccurrence τ e ⟨i, b⟩ = ⟨e i, b⟩ := rfl

@[simp] theorem reindexCircleOccurrence_apply {k : ℕ} (τ : Fin k → BipartiteShape)
    (e : Fin k ≃ Fin k) (i : Fin k) (c : Fin (τ (e i)).circles) :
    reindexCircleOccurrence τ e ⟨i, c⟩ = ⟨e i, c⟩ := rfl

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- The cyclic successor used by trace patterns is addition by one. -/
theorem nextIndex_eq_add_one {k : ℕ} [NeZero k] (i : Fin k) : nextIndex i = i + 1 := by
  apply Fin.ext
  simp only [nextIndex, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- Every cyclic translation commutes with the trace successor. -/
theorem finCycle_nextIndex {k : ℕ} (s i : Fin k) :
    finCycle s (nextIndex i) = nextIndex (finCycle s i) := by
  let : NeZero k := s.neZero
  simp only [finCycle_apply, nextIndex_eq_add_one]
  ac_rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `rough_count` -/

section

/-!
# Finite upper bounds on actual Wick contraction counts

These bounds forget the pairing restrictions and then the overlap deficit.
They give an unconditional finite envelope; they do not replace the sharper
deficit-indexed reconstruction count needed for the uniform scalar bias.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.Wick

theorem pairing_card_le_factorial {α ι : Type*} [Fintype α] (color : α → ι) :
    Nat.card (Pairing color) ≤ (Fintype.card α).factorial := by
  have h : Nat.card (Pairing color) ≤ Nat.card (Equiv.Perm α) :=
    Nat.card_le_card_of_injective (f := fun p : Pairing color => p.val) Subtype.val_injective
  simpa only [Nat.card_perm, Nat.card_eq_fintype_card (α := α)] using h

theorem pairing_card_le_pow {α ι : Type*} [Fintype α] (color : α → ι) :
    Nat.card (Pairing color) ≤ Fintype.card α ^ Fintype.card α :=
  (pairing_card_le_factorial color).trans (Nat.factorial_le_pow _)

end EllipsoidFitting.Graph.Wick

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable local instance overlap_rough_countFintype0 {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance overlap_rough_countFintype1 {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

theorem overlapCoordinateContractions_le_factorial {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) :
    overlapCoordinateContractions p q ≤ (overlapCoordinateTotal p q).factorial := by
  simpa only [overlapCoordinateContractions, overlapCoordinateTotal,
    Fintype.card_sigma, Fintype.card_fin] using
    Wick.pairing_card_le_factorial
      (fun s : Σ a : OverlapIncidence τ, Fin (overlapCoordinateDegree p q a) => s.1)

theorem overlapCoordinateContractions_le_pow {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) :
    overlapCoordinateContractions p q ≤
      overlapCoordinateTotal p q ^ overlapCoordinateTotal p q :=
  (overlapCoordinateContractions_le_factorial p q).trans (Nat.factorial_le_pow _)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
