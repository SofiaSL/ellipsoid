import graph.middle.gap_budget
import graph.exceptional.zero
import graph.first.reuse

/-!
# Endpoint balance

Square middle occurrences spend only dimension deficit
-/

/-! ## `defect_budget` -/

section

/-!
# Square middle occurrences spend only dimension deficit

Trace-boundary middle appearances belong to circles. Every middle square
forces its block to be S, so square middles and repeatedly occurring square
classes have a deficit budget without the arity baseline.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem middleSquare_forces_middleBlock {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (b : Fin (τ i).squares)
    (hb : BlockMiddleSquare p i b) : MiddleBlockStep p i := by
  constructor
  · intro hF
    have hfirst := hF.1 b
    exact (ne_of_lt hb.1) hfirst
  · intro hR
    have hlast := hR.1 b
    exact (ne_of_lt hb.2) hlast.symm

theorem twice_middleSquares_le_middleStepWeight {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    2 * (∑ i, (middleSquares p i).card) ≤ middleStepWeight p := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hS : MiddleBlockStep p i
  · simp only [hS, ite_true]
    omega
  · have hz : middleSquares p i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hS (middleSquare_forces_middleBlock p i b (Finset.mem_filter.mp hb).2)
    simp [hz, hS]

/-- No factor depending on the trace arity is charged for square middles. -/
theorem middleSquares_total_le_twice_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((∑ i, (middleSquares p i).card : ℕ) : ℤ) ≤ 2 * dimensionDeficit ts p := by
  have hs : 2 * ((∑ i, (middleSquares p i).card : ℕ) : ℤ) ≤ middleStepWeight p := by
    exact_mod_cast twice_middleSquares_le_middleStepWeight p
  have hg := middleStepWeight_le_four_deficit ts d p h
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
