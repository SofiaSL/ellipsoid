import graph.vertical.row.number

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianGraphEnergy

variable {d m : ℕ}

theorem rowNumber_occupiedSourceMatrix (τ : FramedShape) (hτ : τ.DegreeFourRows) (r : Fin m) :
    rowNumberPolyMatrix r (occupiedSourceMatrixPolynomial (d:=d) τ r)=
      (4 : ℝ) • occupiedSourceMatrixPolynomial τ r := by
  simp only [occupiedSourceMatrixPolynomial,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hr : r∈Set.range s
  · simp only [map_sum,rowNumberPolyMatrix_single,
      rowNumberOperator_sourceLabel_degreeFour r τ hτ,ite_eq_left hr,
      Finset.smul_sum,Matrix.smul_single]
  · simp only [ite_eq_right hr,map_zero,smul_zero]

theorem doubleCreationRow_occupied (τ : FramedShape) (r : Fin m) :
    doubleCreationRow (d:=d) r (occupiedSourceMatrixPolynomial τ r)=
      sourceNormalOccupiedPolynomial τ r := by
  simp only [occupiedSourceMatrixPolynomial,map_sum,sourceNormalOccupiedPolynomial]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hr : r∈Set.range s
  · simp only [ite_eq_left hr,map_sum,doubleCreationRow_single]
  · simp only [ite_eq_right hr,map_zero]

noncomputable def normalOccupiedSampleWeight (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=fun r=>
  MvPolynomial.eval (fun rc=>v rc.1 rc.2) (sourceNormalOccupiedPolynomial τ r)

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
