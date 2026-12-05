import graph.overlap.rough_count
import graph.defect_port_cut
import graph.cactus_separator
import graph.partial_matching_contraction

/-!
# Square excess

This module collects the following parts, each in its own section:

- `wick_degree`: Fourier degree at actual exceptional square classes
- `square_excess`: Appearance excess of actual exceptional square classes
-/

/-! ## `wick_degree` -/

section

/-!
# Fourier degree at actual exceptional square classes

Every coordinate contains at most two slots from each block. The complete
Fourier degree at exceptional square classes is four times their actual
occurrence count, hence at most twenty-four times the dimension deficit.
Circle classes are unrestricted throughout.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable local instance exceptionalWickDegreeSquareFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance exceptionalWickDegreeCircleFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- Summing out the circle quotient leaves precisely the incidences of one
square class, including incidences with zero Fourier degree. -/
theorem sum_circle_overlapCoordinateTotal {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) :
    (∑ C : Quotient p.circle, overlapCoordinateTotal p (s, C)) =
      ∑ a : OverlapIncidence τ,
        if Quotient.mk p.square ⟨a.1, a.2.1⟩ = s then
          (τ a.1).index a.2.1 a.2.2 else 0 := by
  classical
  unfold overlapCoordinateTotal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hs : Quotient.mk p.square ⟨a.1, a.2.1⟩ = s
  · simp [overlapCoordinateDegree, overlapCoordinateOf, Prod.mk.injEq, hs]
  · simp [overlapCoordinateDegree, overlapCoordinateOf, Prod.mk.injEq, hs]

/-- Total degree on an actual set of square classes counts exactly the row
degrees of their original occurrences. -/
theorem sum_overlapCoordinateTotal_square_set {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (S : Finset (Quotient p.square)) :
    (∑ s ∈ S, ∑ C : Quotient p.circle, overlapCoordinateTotal p (s, C)) =
      ∑ a : SquareOccurrence τ,
        if Quotient.mk p.square a ∈ S then
          ∑ c : Fin (τ a.1).circles, (τ a.1).index a.2 c else 0 := by
  classical
  calc
    _ = ∑ a : OverlapIncidence τ,
        if Quotient.mk p.square ⟨a.1, a.2.1⟩ ∈ S then
          (τ a.1).index a.2.1 a.2.2 else 0 := by
      simp_rw [sum_circle_overlapCoordinateTotal]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Finset.sum_ite_eq]
    _ = _ := by
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : Quotient.mk p.square ⟨i, b⟩ ∈ S
      · simp only [hb, ite_true]
      · simp only [hb, ite_false, Finset.sum_const_zero]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `square_excess` -/

section

/-!
# Appearance excess of actual exceptional square classes

The first and last appearances of a class cost no middle occurrence. Every
remaining appearance supplies a different actual middle occurrence. This
gives a deficit budget for the sum of the class appearance counts minus two,
rather than only for the number of classes or all their occurrences.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable local instance exceptionalSquareExcessSquareFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance exceptionalSquareExcessCircleFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

theorem exceptionalExcess_middle_occurrence_card {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    (middleOccurrences p.square Sigma.fst).card = ∑ i, (middleSquares p i).card := by
  classical
  have hh := (Finset.sum_boole (R := ℕ)
    (fun a : SquareOccurrence τ =>
      MiddleAppearance p.square Sigma.fst (Quotient.mk p.square a) a.1)
    Finset.univ).symm
  change (middleOccurrences p.square Sigma.fst).card = _ at hh
  rw [hh, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have hfilter : Finset.univ.filter (fun b : Fin (τ i).squares =>
      MiddleAppearance p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) i) =
        middleSquares p i := by
    ext b
    constructor
    · intro hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    · intro hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
  simpa only [Nat.cast_id, hfilter] using Finset.sum_boole (R := ℕ)
    (fun b : Fin (τ i).squares =>
      MiddleAppearance p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) i) Finset.univ

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
