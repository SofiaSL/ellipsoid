import graph.polynomial.terminal_chain
import graph.norm.backtrack
import graph.weighted.offdiag_measurement_response
import graph.sharpened_truncation

/-! # Exact retained coefficients supported on bare stems -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Window.Backtrack
open Quantitative EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion

open EllipsoidFitting.Graph.HorizontalJoin EllipsoidFitting.Graph.BipartiteShape
open EllipsoidFitting.Graph.OriginalEstimatesProof

/-- The covariance of a retained family with an arbitrary graph-class multiplier
is its ordered squared coefficient measure with that same multiplier. -/
theorem retained_covariance (γ : ℝ) (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1 = 0)
    (r : Cactus.GraphClass → ℝ) :
    let f := retained b L D S
    weightedCovariance γ f r = ∑ t ∈ f.support, (γ^t.cost*(f t)^2)*r (Cactus.graphClass t) := by
  intro f
  have hp := retained_support_proper b L D S hb
  apply Finset.sum_congr rfl
  intro t ht
  have hclosed : ∀ u, Cactus.Proper u →
      Nonempty (Iso (Cactus.encode t).toShape (Cactus.encode u).toShape) → u ∈ f.support := by
    rintro u hu ⟨e⟩
    apply Finsupp.mem_support_iff.mpr
    rw [←show f t = f u from Cactus.retainedCoefficient_eq_of_iso (hp t ht) hu e b L D S]
    exact Finsupp.mem_support_iff.mp ht
  calc
    _ = ∑ u ∈ f.support, ((f t)^2*r (Cactus.graphClass t))*Cactus.leadingCovariance γ t u := by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases h : Nonempty (Iso (Cactus.encode t).toShape (Cactus.encode u).toShape)
      · rw [←show f t = f u from Cactus.retainedCoefficient_eq_of_iso (hp t ht) (hp u hu) h.some b L D S,
          show Cactus.graphClass t = Cactus.graphClass u from Quotient.sound h]
        ring
      · have hz := Fintype.card_eq_zero_iff.mpr (show IsEmpty (Iso (Cactus.encode t).toShape
            (Cactus.encode u).toShape) from ⟨fun e => h ⟨e⟩⟩)
        simp [Cactus.leadingCovariance,hz]
    _ = _ := by rw [←Finset.mul_sum,Cactus.leadingCovariance_row_eq γ t f.support hp hclosed]; ring

end EllipsoidFitting.Window.Backtrack
