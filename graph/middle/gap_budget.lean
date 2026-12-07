import graph.block.peak_existence
import graph.dimension_deficit

/-!
# Global capacity of actual S-step last-appearance witnesses

Only middle vertices at S steps are charged. Ordinary F/R trace-boundary
middles pay the trace baseline and are excluded. Their baseline contribution
and the exact dimension-deficit identity bound the total S-middle weight by
four times the actual integer deficit.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Actual middle vertices at S steps cost at most four units per integer
dimension deficit. No middle vertex from an F/R baseline is included. -/
theorem middleStepWeight_le_four_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (middleStepWeight p : ℤ) ≤ 4 * dimensionDeficit ts p := by
  have hbase : (middleStepWeight p : ℤ) + (k : ℤ) ≤
      (weightedMiddleTotal p : ℤ) + (middleStepCount p : ℤ) + 2 := by
    exact_mod_cast middleStepWeight_add_arity_le ts d p h
  have heq := weightedMiddleTotal_eq_deficit ts d p h
  have hcount := middleStepCount_le_twice_deficit ts d p h
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof
