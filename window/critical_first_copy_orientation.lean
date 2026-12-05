import window.critical_remainder_first_centering

/-!
# Orientation of the copies in a minimum-deficit survivor at the first collision level

In every surviving sector at collision level one, the two trees of a copy share a vertex
other than their glue circle: a backtracking copy shares all of its rows, and a nonfresh copy
shares a row or a circle pair different from the glue pair. A vertex shared with the later
block prevents the earlier block from being a last step, and a vertex shared with the earlier
block prevents the later block from being a first step. At the minimum deficit each copy has
exactly one middle block, so every copy is either an opener, a first step followed by a middle
step, or a closer, a middle step followed by a last step.

At the minimum deficit the trace-boundary baseline is saturated, so every block carries exactly
its forced middle weight: an interior first step has only its
incoming boundary circle as a middle vertex, an interior last step only its outgoing one, and a
middle step has weight two and is never the first or last block. Consequently every positive
incidence recurs in exactly one other block: at the middle one of three active blocks both
endpoints would be middle, a weight of three (`active_three_block_weight`).
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Window.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical
  ActualMixedCollision HorizontalJoin HorizontalChainMoments

open private localRow mapRow mapRow_block from graph.polynomial.horizontal.chain
open private circleMap_block from graph.polynomial.horizontal.chain

/-! ## Saturated block weights

At equality in the trace-boundary baseline every block carries exactly its forced middle weight.
An interior first step has only its incoming boundary circle as a middle vertex, an interior
last step only its outgoing boundary circle, and a middle step has weight exactly two and is
neither the first nor the last block. -/

open private F_incoming_middle R_outgoing_middle from graph.dimension_deficit

private theorem boundary_index_sum {k : ℕ} (hk : 0 < k) :
    (∑ i : Fin k, (if i.val = 0 then 1 else 0 : ℕ)) = 1 ∧
      (∑ i : Fin k, (if i.val + 1 = k then 1 else 0 : ℕ)) = 1 := by
  classical
  simp only [Finset.sum_boole, Nat.cast_id]
  constructor
  · have he : (Finset.univ.filter fun i : Fin k => i.val = 0) = {⟨0, hk⟩} := by
      ext i; simp [Fin.ext_iff]
    rw [he, Finset.card_singleton]
  · have he : (Finset.univ.filter fun i : Fin k => i.val + 1 = k) = {⟨k - 1, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [he, Finset.card_singleton]

/-- The local contribution to the trace boundary budget, before summing over blocks. -/
theorem block_baseline_le_weight {k d : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun j => (Cactus.encode (ts j)).toShape)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) :
    1 + (if MiddleBlockStep p i then 1 else 0) ≤
      2 * (middleSquares p i).card + (middleCircles p i).card + (if i.val = 0 then 1 else 0) +
        (if i.val + 1 = k then 1 else 0) := by
  classical
  by_cases hS : MiddleBlockStep p i
  · have hsep := encoded_S_step_weighted_middle_separator ts d p h i hS
    simp only [hS, ite_true]
    omega
  · simp only [hS, ite_false, add_zero]
    by_cases hzero : i.val = 0
    · simp only [hzero, ite_true]; omega
    · by_cases hlast : i.val + 1 = k
      · simp only [hlast, ite_true]; omega
      · have hi : 0 < i.val := by omega
        have hi' : i.val + 1 < k := by have := i.isLt; omega
        simp only [hzero, hlast, ite_false, add_zero]
        rcases blockStep_trichotomy p i with hF | hR | hM
        · have hm := F_incoming_middle ts d p h i hi hF
          have hc : 0 < (middleCircles p i).card := Finset.card_pos.mpr
            ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
          omega
        · have hm := R_outgoing_middle ts d p h i hi' hR
          have hc : 0 < (middleCircles p i).card := Finset.card_pos.mpr
            ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
          omega
        · exact (hS hM).elim

private theorem middle_of_three {ι : Type*} [Fintype ι] {k : ℕ} {r : Setoid ι} {block : ι → Fin k} {a a1 a3 : ι}
    (h1 : r.r a1 a) (h3 : r.r a a3) (h12 : block a1 < block a) (h23 : block a < block a3) :
    firstAppearance r block (Quotient.mk r a) < block a ∧
      block a < lastAppearance r block (Quotient.mk r a) := by
  constructor
  · have hf := firstAppearance_le r block a1
    rw [Quotient.sound h1] at hf
    exact lt_of_le_of_lt hf h12
  · have hl := le_lastAppearance r block a3
    rw [← Quotient.sound h3] at hl
    exact lt_of_lt_of_le h23 hl

section Saturated
variable {k d : ℕ} (ts : Fin k → DerivationTree)
  (p : TraceOverlapPattern (fun j => (Cactus.encode (ts j)).toShape)) (h : overlapMoment d p ≠ 0)
  (hk : 0 < k) (hsat : k + middleStepCount p = weightedMiddleTotal p + 2)
include h hk hsat

omit h hk hsat in
/-- A block strictly between two other appearances of the same positive coordinate
pays for a middle row and a middle column. -/
theorem active_three_block_weight (s : Quotient p.square) (c : Quotient p.circle)
    {j1 j2 j3 : Fin k} (h12 : j1 < j2) (h23 : j2 < j3) (ha1 : ActiveCoordinateAt p s c j1)
    (ha2 : ActiveCoordinateAt p s c j2) (ha3 : ActiveCoordinateAt p s c j3) :
    3 ≤ 2 * (middleSquares p j2).card + (middleCircles p j2).card := by
  obtain ⟨b1, e1, -, hs1, hc1⟩ := ha1
  obtain ⟨b, e, -, hs, hc⟩ := ha2
  obtain ⟨b3, e3, -, hs3, hc3⟩ := ha3
  have hsq : BlockMiddleSquare p j2 b :=
    middle_of_three (block := Sigma.fst) (Quotient.exact (hs1.trans hs.symm))
      (Quotient.exact (hs.trans hs3.symm)) h12 h23
  have hci : BlockMiddleCircle p j2 e :=
    middle_of_three (block := Sigma.fst) (Quotient.exact (hc1.trans hc.symm))
      (Quotient.exact (hc.trans hc3.symm)) h12 h23
  have hs' : 0 < (middleSquares p j2).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq⟩⟩
  have hc' : 0 < (middleCircles p j2).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩⟩
  omega

end Saturated

end EllipsoidFitting.Window.ShortCollision
