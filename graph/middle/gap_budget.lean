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

private theorem gapBudget_F_incoming_middle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hi : 0 < i.val)
    (hF : FirstBlockStep p i) :
    BlockMiddleCircle p i (Cactus.encode (ts i)).toShape.left := by
  let j : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
  have hji : j < i := by change i.val - 1 < i.val; omega
  have hnext : nextIndex j = i := by
    apply Fin.ext
    change (i.val - 1 + 1) % k = i.val
    have hp : i.val - 1 + 1 = i.val := by omega
    rw [hp, Nat.mod_eq_of_lt i.isLt]
  have hrel := p.trace_boundary j
  rw [hnext] at hrel
  have heq : circleFirst p ⟨j, (Cactus.encode (ts j)).toShape.right⟩ =
      circleFirst p ⟨i, (Cactus.encode (ts i)).toShape.left⟩ :=
    congrArg (firstAppearance p.circle Sigma.fst) (Quotient.sound hrel)
  have hpast := circleFirst_le_block p j (Cactus.encode (ts j)).toShape.right
  rw [heq] at hpast
  obtain ⟨b, hb⟩ := Cactus.encode_circle_not_isolated (ts i)
    (Cactus.encode (ts i)).toShape.left
  exact ⟨hpast.trans_lt hji, first_square_forces_circle_future d p
    (fun j => Cactus.encode_index_le_two (ts j)) h i b _
    (Nat.pos_of_ne_zero hb) (hF.1 b)⟩

private theorem gapBudget_R_outgoing_middle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hi : i.val + 1 < k)
    (hR : LastBlockStep p i) :
    BlockMiddleCircle p i (Cactus.encode (ts i)).toShape.right := by
  have hij : i < nextIndex i := by
    change i.val < (i.val + 1) % k
    rw [Nat.mod_eq_of_lt hi]
    omega
  have heq : circleLast p ⟨i, (Cactus.encode (ts i)).toShape.right⟩ =
      circleLast p ⟨nextIndex i, (Cactus.encode (ts (nextIndex i))).toShape.left⟩ :=
    congrArg (lastAppearance p.circle Sigma.fst) (Quotient.sound (p.trace_boundary i))
  have hfuture := block_le_circleLast p (nextIndex i)
    (Cactus.encode (ts (nextIndex i))).toShape.left
  rw [← heq] at hfuture
  obtain ⟨b, hb⟩ := Cactus.encode_circle_not_isolated (ts i)
    (Cactus.encode (ts i)).toShape.right
  exact ⟨last_square_forces_circle_past d p
    (fun j => Cactus.encode_index_le_two (ts j)) h i b _
    (Nat.pos_of_ne_zero hb) (hR.1 b), hij.trans_le hfuture⟩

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
            · have hm := gapBudget_F_incoming_middle ts d p h i hi hF
              have hc : 0 < (middleCircles p i).card := Finset.card_pos.mpr
                ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
              omega
            · have hm := gapBudget_R_outgoing_middle ts d p h i hi' hR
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
