import graph.coarse.semicircle_bound
import graph.lifted_inverse_energy_event

/-!
# Completion

This module collects the following parts, each in its own section:

- `inverse_bound`
- `correction_bound`
- `completion`: Completion of the finite-budget graph-estimate record
-/

/-! ## `inverse_bound` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion VerticalRawEvaluation

theorem measurable_liftMap_entry {d m : ℕ}
    (w : (Fin m → Fin d → ℝ) → Fin m → ℝ)
    (hw : ∀ k, Measurable (fun v => w v k)) (i j : Fin d) :
    Measurable (fun v => liftMap v (w v) i j) := by
  simp only [liftMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  apply Finset.measurable_fun_sum
  intro k hk
  have hi : Measurable (fun v : Fin m → Fin d → ℝ => v k i) := by fun_prop
  have hj : Measurable (fun v : Fin m → Fin d → ℝ => v k j) := by fun_prop
  exact (hw k).fun_mul (hi.fun_mul hj)

theorem measurable_inverse_mulVec_entry {d m : ℕ}
    (w : (Fin m → Fin d → ℝ) → Fin m → ℝ)
    (hw : ∀ k, Measurable (fun v => w v k)) (i : Fin m) :
    Measurable (fun v => ((gramMatrix v)⁻¹ *ᵥ w v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.measurable_fun_sum
  intro j hj
  exact (measurable_gramMatrix_inv_entry d m i j).fun_mul (hw j)

theorem measurable_constraintMap_entry {d m : ℕ} (X : Mat d) (i : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ => constraintMap v X i) := by
  change Measurable (fun v : Fin m → Fin d → ℝ => v i ⬝ᵥ (X *ᵥ v i))
  exact (show Continuous (fun v : Fin m → Fin d → ℝ => v i ⬝ᵥ (X *ᵥ v i)) by fun_prop).measurable

@[fun_prop] theorem measurable_projS_entry {d m : ℕ} (X : Mat d) (i j : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ => projS v X i j) := by
  change Measurable (fun v : Fin m → Fin d → ℝ =>
    liftMap v ((gramMatrix v)⁻¹ *ᵥ constraintMap v X) i j)
  apply measurable_liftMap_entry
  intro k
  exact measurable_inverse_mulVec_entry (fun v => constraintMap v X)
    (fun l => measurable_constraintMap_entry X l) k

@[fun_prop] theorem measurable_calR_entry {d m : ℕ} (i j : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ => calR v i j) := by
  apply measurable_liftMap_entry
  intro k
  apply measurable_inverse_mulVec_entry
  intro l
  change Measurable (fun v : Fin m → Fin d → ℝ => constraintMap v 1 l - 1)
  exact (measurable_constraintMap_entry 1 l).fun_sub measurable_const

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `correction_bound` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph

namespace FramedShape

theorem wrap_vertexCount (τ : FramedShape) :
    τ.wrap.toShape.vertexCount = τ.toShape.vertexCount + 3 := by
  simp only [BipartiteShape.vertexCount, toShape_squares, toShape_circles, wrap]
  omega

theorem stem_vertexCount (l : ℕ) (τ : FramedShape) :
    (stem l τ).toShape.vertexCount = τ.toShape.vertexCount + 3 * l := by
  induction l with
  | zero => simp [stem]
  | succ l ih => rw [stem, wrap_vertexCount, ih]; omega

end FramedShape

end EllipsoidFitting.Graph

end
