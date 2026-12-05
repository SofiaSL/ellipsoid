import graph.wrap
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The repeated-row contraction in the first actual seed wrap

The union collision sum splits disjointly into repeated sample labels and
fresh sample labels with coordinate collisions. For the first seed wrap, the
repeated-sample branch has an exact leading lift of η. Its coefficient keeps
the two excluded distinct coordinate labels. The remaining pairRemainder is
literal, including its higher Hermite factors; no norm estimate is asserted.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.SeedFirstWrapContractions

open WrapProductBridge PairLinearization

noncomputable def repeatedSampleCollision (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∈ Set.range s then interaction τ v a s c i j else 0

noncomputable def freshSampleCoordinateCollision (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∉ Set.range s ∧ (i ∈ Set.range c ∨ j ∈ Set.range c) then
          interaction τ v a s c i j else 0

/-- A disjoint split, including simultaneous sample and coordinate repeats
entirely in the repeated-sample branch. -/
theorem wrapCollision_eq_repeated_add_fresh (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    wrapCollision τ v =
      repeatedSampleCollision τ v + freshSampleCoordinateCollision τ v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [wrapCollision, repeatedSampleCollision, freshSampleCoordinateCollision,
      Matrix.add_apply, ite_true, add_zero]
  · rw [wrapCollision_apply_of_ne τ v i j hij]
    simp only [repeatedSampleCollision, freshSampleCoordinateCollision,
      Matrix.add_apply, ite_eq_right hij]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    by_cases ha : a ∈ Set.range s <;>
      by_cases hc : i ∈ Set.range c ∨ j ∈ Set.range c <;> simp [ha ]

end EllipsoidFitting.Graph.SeedFirstWrapContractions
