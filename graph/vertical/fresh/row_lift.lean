import graph.vertical.mp_collision_recurrence

/-!
# Removing the previous root row after its pair contraction

The root of a wrapped labeling is a genuinely fresh sample label.  Summing
its two contracted coordinate labels leaves the fresh-sample part of the
actual lifted constraint product, including every coordinate coincidence.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalRepeatedRowSplit

open WrapProductBridge SeedFirstWrapContractions

/-- The exact fresh-sample part of the lifted constraint product. -/
theorem freshRowLift_add_repeated (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    freshRowLift τ v + repeatedSampleCollision τ v =
      SeedAlgebra.seedOffDiag (liftMap v (constraintMap v (τ.toShape.matrix v))) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [freshRowLift, repeatedSampleCollision, SeedAlgebra.seedOffDiag,
      Matrix.add_apply, ite_true, add_zero]
  · simp only [freshRowLift, repeatedSampleCollision, SeedAlgebra.seedOffDiag,
      Matrix.add_apply, ite_eq_right hij]
    rw [lift_constraint_graph_apply]
    rw [WrapProductBridge.sum_head_tail (fun (a : Fin m) (s : Fin τ.squares ↪ Fin m) =>
      ∑ c : Fin (τ.interior + 2) ↪ Fin d, interaction τ v a s c i j)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases ha : a ∈ Set.range s <;> simp [ha]

/-- Eliminating the previous root preserves all older coordinate collisions. -/
theorem freshRowLift_eq_wrap_add_fresh (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    freshRowLift τ v =
      τ.wrap.toShape.matrix v + freshSampleCoordinateCollision τ v := by
  have hf := freshRowLift_add_repeated τ v
  rw [wrap_matrix_eq_offdiag_lift_constraint_sub,
    wrapCollision_eq_repeated_add_fresh]
  rw [← hf]
  abel

/-- The actual previous-root contraction at arbitrary stem length. -/
theorem rootRepeatedSampleCollision_eq_wrap_add_fresh (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    rootRepeatedSampleCollision τ v =
      rootPairCoefficient τ d •
        (τ.wrap.toShape.matrix v + freshSampleCoordinateCollision τ v) +
      rootPairRemainder τ v := by
  rw [rootRepeatedSampleCollision_eq, freshRowLift_eq_wrap_add_fresh]

end EllipsoidFitting.Graph.VerticalRepeatedRowSplit
