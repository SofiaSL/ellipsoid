import refactor.graph_matrices.partition
import refactor.graph_matrices.overlap_core

/-!
# Overlap patterns

An overlap pattern of a family of vertex occurrences records which occurrences receive the same
label. It is a pair of equivalence relations, one on the square (sample) occurrences `X` and one on
the circle (coordinate) occurrences `Y`, subject to constraints:

* pairs that must stay distinct (labelings are injective within a copy);
* pairs that must be identified (a product or trace glues boundaries).

A labeling assigns labels to the occurrences under the same constraints. Every labeling is uniquely
its overlap pattern together with an injective label of each class (`classLabelingEquiv`). So a sum
over labelings is a sum over patterns of sums over injective class labels
(`sum_overlapLabelings`), and a sum of a function of the pattern alone picks up two descending
factorials (`sum_overlapLabelings_pattern`).

For a shape, a sum over the constrained labelings of its vertices of the boundary-indicated weight
is the sum over patterns of the graph matrices of the quotient shapes
(`Shape.sum_overlapLabelings_matrix`). This is the engine behind the product and trace identities.
-/

open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

namespace Shape

variable (τ : Shape) {m d : ℕ}

/-- **Constrained labelings of a shape.** For constraints that make labelings injective within the
shape, the sum over constrained labelings of the boundary-indicated weight is the sum, over overlap
patterns, of the graph matrices of the quotient shapes. -/
theorem sum_overlapLabelings_matrix (E : OverlapConstraints τ.S τ.C) (v : Fin m → Fin d → ℝ)
    (r : τ.L → Label m d) (q : τ.R → Label m d) :
    (∑ l : OverlapLabeling E d m, if τ.leftLabel l.square l.circle = r ∧
        τ.rightLabel l.square l.circle = q then τ.weight v l.square l.circle else 0) =
      ∑ p : OverlapPattern E, (τ.quotient p.square p.circle).matrix v r q := by
  rw [sum_overlapLabelings E d m (fun s c => if τ.leftLabel s c = r ∧ τ.rightLabel s c = q then
    τ.weight v s c else 0)]
  apply Finset.sum_congr rfl
  intro p _
  rw [matrix_quotient_apply]

/-- The total-value version of `sum_overlapLabelings_matrix`. -/
theorem sum_overlapLabelings_value (E : OverlapConstraints τ.S τ.C) (v : Fin m → Fin d → ℝ) :
    (∑ l : OverlapLabeling E d m, τ.weight v l.square l.circle) =
      ∑ p : OverlapPattern E, (τ.quotient p.square p.circle).value v := by
  rw [sum_overlapLabelings E d m (fun s c => τ.weight v s c)]
  apply Finset.sum_congr rfl
  intro p _
  unfold value
  symm
  apply Fintype.sum_equiv (Equiv.refl _)
  intro s
  apply Fintype.sum_equiv (Equiv.refl _)
  intro c
  exact weight_quotient τ p.square p.circle v s c

end Shape

end EllipsoidFitting.GraphMatrix
