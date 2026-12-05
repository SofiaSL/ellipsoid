import graph.exceptional.zero
import graph.square.endpoint_balance
import quantitative.decorations
import graph.overlap.dimension_bound
import graph.overlap.rough_count
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.unrestricted_wick_pairing_count
import graph.overlap.wick_witness

/-!
# Defect port cut

Actual Fourier cuts with a deficit-only port budget
-/

/-! ## `defect_port_cut` -/

section

/-!
# Actual Fourier cuts with a deficit-only port budget

Cut all exceptional square occurrences and only middle circle occurrences
at S blocks. The repeated F-left/R-right backbone circles remain. Encoded
degrees four and at most two give at most 32 Fourier ports per integer
deficit. This is a concrete cut-set bound, not an injective decoder claim.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Middle circle occurrences at actual S steps; F/R backbone middles are
excluded from this cut. -/
noncomputable def middleStepCircleOccurrences {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (CircleOccurrence τ) :=
  Finset.univ.filter (fun a => MiddleBlockStep p a.1 ∧ BlockMiddleCircle p a.1 a.2)

private theorem defectPort_sigma_filter_card {k : ℕ} {ν : Fin k → ℕ}
    (P : (i : Fin k) → Fin (ν i) → Prop) :
    (Finset.univ.filter (fun a : Σ i, Fin (ν i) => P a.1 a.2)).card =
      ∑ i, (Finset.univ.filter (P i)).card := by
  classical
  rw [show (Finset.univ.filter (fun a : Σ i, Fin (ν i) => P a.1 a.2)).card =
      ∑ a : Σ i, Fin (ν i), if P a.1 a.2 then 1 else 0 by
    simpa only [Nat.cast_id] using
      (Finset.sum_boole (R := ℕ) (fun a : Σ i, Fin (ν i) => P a.1 a.2)
        Finset.univ).symm]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Nat.cast_id] using Finset.sum_boole (R := ℕ) (P i) Finset.univ

theorem middleStepCircleOccurrences_card {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    (middleStepCircleOccurrences p).card =
      ∑ i, if MiddleBlockStep p i then (middleCircles p i).card else 0 := by
  classical
  unfold middleStepCircleOccurrences
  calc
    _ = ∑ i, (Finset.univ.filter (fun c : Fin (τ i).circles =>
        MiddleBlockStep p i ∧ BlockMiddleCircle p i c)).card := by
      have hh := defectPort_sigma_filter_card (ν := fun i => (τ i).circles)
        (fun i c => MiddleBlockStep p i ∧ BlockMiddleCircle p i c)
      convert hh using 1 <;> congr!
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hS : MiddleBlockStep p i <;> simp [hS, middleCircles]

theorem middleStepCircleOccurrences_card_le_middleStepWeight {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    (middleStepCircleOccurrences p).card ≤ middleStepWeight p := by
  classical
  rw [middleStepCircleOccurrences_card, middleStepWeight]
  apply Finset.sum_le_sum
  intro i _
  by_cases hS : MiddleBlockStep p i <;> simp only [hS, ite_true, ite_false] <;> omega

theorem middleStepCircleOccurrences_card_le_four_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((middleStepCircleOccurrences p).card : ℤ) ≤ 4 * dimensionDeficit ts p := by
  have hc : ((middleStepCircleOccurrences p).card : ℤ) ≤ (middleStepWeight p : ℤ) := by
    exact_mod_cast middleStepCircleOccurrences_card_le_middleStepWeight p
  exact hc.trans (middleStepWeight_le_four_deficit ts d p h)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
