import graph.polynomial.vertical.column_influence
import proof.polynomial.vertical.feedback
import graph.polynomial.vertical.diagonal

/-!
# Response

This module collects the following parts, each in its own section:

- `pins`: Removing the independent part of every physical-column pin
- `response`: The diagonal receiver from restoring one physical column
-/

/-! ## `pins` -/

section

/-! # Removing the independent part of every physical-column pin -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram GramRankOne PolynomialDiagonal

noncomputable def directSourceWeight {d m : ℕ} (H : FramedCombination) (p : ℝ[X])
    (v : Fin m → Fin d → ℝ) := aeval (offdiagGram v) p *ᵥ constraintMap v (evaluateFramed v H)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `response` -/

section

/-! # The diagonal receiver from restoring one physical column -/

open Matrix Polynomial Filter Topology MeasureTheory Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram GramRankOne PolynomialDiagonal
noncomputable def centerPin {d : ℕ} (y : Fin d → ℝ) : Fin d → ℝ := fun i => y i-(∑j,y j)/(d:ℝ)

theorem centerPin_sub {d : ℕ} (x y : Fin d → ℝ) : centerPin (x-y)=centerPin x-centerPin y := by
  ext i
  simp only [centerPin,Pi.sub_apply,Finset.sum_sub_distrib,sub_div];abel

theorem actual_coordinates_centered_pins {d m : ℕ} (hd : 0< d) (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w=centerPin (fun i => columnPin d w (fun t => v t i)) := by
  let L := fun r i => centeredSquareCoordinate v (r,i)
  have hL (i : Fin d) : columnPin d w (fun r => v r i)=∑r,L r i*w r := by
    simp only [columnPin_eq,L,centeredSquareCoordinate,one_div]
  ext i
  calc
    _ = ∑r,(L r i-(d:ℝ)⁻¹*∑j,L r j)*w r := by
      simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,traceFreeDiagonalCoordinates,L,
        traceFreeDiagonalCoordinate_eq_centered_square_sub_mean (by omega : d≠0)]
    _ = ∑r,L r i*w r - (d:ℝ)⁻¹*(∑j,∑r,L r j*w r) := by
      rw [Finset.sum_comm (f:=fun j r=>L r j*w r),Finset.mul_sum,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [←Finset.sum_mul];ring
    _ = _ := by simp only [centerPin,hL,div_eq_mul_inv];ring

end EllipsoidFitting.Quantitative.polynomialWitness

end
