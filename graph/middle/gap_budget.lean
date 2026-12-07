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

/-- The entire weighted middle capacity at actual S steps. -/
noncomputable def middleStepWeight {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : ℕ :=
  ∑ i, if MiddleBlockStep p i then
    2 * (middleSquares p i).card + (middleCircles p i).card else 0

/-- The non-S steps pay the ordinary trace-boundary baseline; the full
remaining S-middle weight fits in the exact excess budget. -/
theorem middleStepWeight_add_arity_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) :
    middleStepWeight p + k ≤ weightedMiddleTotal p + middleStepCount p + 2 := by
  classical
  have hpoint (i : Fin k) :
      (if MiddleBlockStep p i then
        2 * (middleSquares p i).card + (middleCircles p i).card else 0) + 1 ≤
      (2 * (middleSquares p i).card + (middleCircles p i).card) +
        (if MiddleBlockStep p i then 1 else 0) +
        (if i.val = 0 then 1 else 0) + (if i.val + 1 = k then 1 else 0) := by
    by_cases hS : MiddleBlockStep p i
    · simp only [hS, ite_true]
      omega
    · simp only [hS, ite_false, zero_add, add_zero]
      by_cases hzero : i.val = 0
      · simp only [hzero, ite_true]
        omega
      · by_cases hlast : i.val + 1 = k
        · simp only [hlast, ite_true]
          omega
        · have hi : 0 < i.val := by omega
          have hi' : i.val + 1 < k := by have := i.isLt; omega
          have hmid : 1 ≤ 2 * (middleSquares p i).card + (middleCircles p i).card := by
            rcases blockStep_trichotomy p i with hF | hR | hS'
            · have hm := F_incoming_middle ts d p h i hi hF
              have hc : 0 < (middleCircles p i).card := Finset.card_pos.mpr
                ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
              omega
            · have hm := R_outgoing_middle ts d p h i hi' hR
              have hc : 0 < (middleCircles p i).card := Finset.card_pos.mpr
                ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
              omega
            · exact False.elim (hS hS')
          simp only [hzero, hlast, ite_false, add_zero]
          exact hmid
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id] at hsum
  have hzeroCard : (Finset.univ.filter (fun i : Fin k => i.val = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply Fin.ext
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    omega
  have hlastCard : (Finset.univ.filter (fun i : Fin k => i.val + 1 = k)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply Fin.ext
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    omega
  have htotal : (∑ i, 2 * (middleSquares p i).card) +
      (∑ i, (middleCircles p i).card) = weightedMiddleTotal p := by
    simp only [weightedMiddleTotal, Finset.sum_add_distrib]
  rw [htotal] at hsum
  change middleStepWeight p + k ≤ weightedMiddleTotal p + middleStepCount p + _ + _ at hsum
  omega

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
