import graph.vertical.gram_column_number
import graph.vertical.angular.matrix_insertion
import graph.vertical.row.number_occupancy

/-!
# Occupied receiver transfer

This module collects the following parts, each in its own section:

- `number_operator_matrix_chain`
- `column_occupancy_commutator`
- `occupied_receiver_transfer`
-/

/-! ## `occupied_receiver_transfer` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy

variable {d m : ℕ}

/-- Exact Gaussian Dirichlet identity on one literal sample row. -/
theorem expectation_mul_rowNumber (r : Fin m) (P Q : SamplePoly d m) :
    expectation d m (P*rowNumberOperator r Q)=
      (d : ℝ)⁻¹*∑a : Fin d,
        expectation d m (MvPolynomial.pderiv (r,a) P*MvPolynomial.pderiv (r,a) Q) := by
  unfold rowNumberOperator
  rw [Finset.mul_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have h:=expectation_X_mul (r,a) (P*MvPolynomial.pderiv (r,a) Q)
  rw [MvPolynomial.pderiv_mul,map_add] at h
  have he : P*(MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,a) Q-
      (d : ℝ)⁻¹ • MvPolynomial.pderiv (r,a) (MvPolynomial.pderiv (r,a) Q))=
      MvPolynomial.X (r,a)*(P*MvPolynomial.pderiv (r,a) Q)-
        (d : ℝ)⁻¹ • (P*MvPolynomial.pderiv (r,a) (MvPolynomial.pderiv (r,a) Q)) := by
    simp only [mul_sub,mul_smul_comm]
    ring
  rw [he,map_sub,map_smul]
  simp only [smul_eq_mul]
  linarith only [h]

theorem expectation_rowNumber_mul (r : Fin m) (P Q : SamplePoly d m) :
    expectation d m (rowNumberOperator r P*Q)=expectation d m (P*rowNumberOperator r Q) := by
  calc
    _=expectation d m (Q*rowNumberOperator r P):=congrArg (expectation d m) (mul_comm _ _)
    _=(d : ℝ)⁻¹*∑a : Fin d,
        expectation d m (MvPolynomial.pderiv (r,a) Q*MvPolynomial.pderiv (r,a) P):=
      expectation_mul_rowNumber r Q P
    _=(d : ℝ)⁻¹*∑a : Fin d,
        expectation d m (MvPolynomial.pderiv (r,a) P*MvPolynomial.pderiv (r,a) Q):=by
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_comm]
    _=_:=(expectation_mul_rowNumber r P Q).symm

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
