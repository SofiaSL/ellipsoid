import graph.vertical.used.boundary_words
import graph.vertical.used.boundary
import graph.vertical.normal.vector_moment_tools

/-!
# Boundary source transport

This module collects the following parts, each in its own section:

- `boundary_branch_encoding`
- `boundary_branch_scalars`
- `boundary_word_moments`
- `boundary_branch_moments`
- `boundary_finite_moment`
- `boundary_encoded_moment`
- `boundary_source_transport`
-/

/-! ## `boundary_finite_moment` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
variable {d m : ℕ}

theorem expectation_hs_smul {A : Type*} [Fintype A]
    (c : ℝ) (P : A→ SamplePoly d m) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (fun a=>c • P a)^q)=
      (c^2)^q*expectation d m (hilbertEnergyPolynomial P^q) := by
  simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,map_pow,map_sum,MvPolynomial.smul_eval,
    mul_pow,←Finset.mul_sum,integral_const_mul]

end EllipsoidFitting.Graph.UsedBoundaryMoments

end

/-! ## `boundary_encoded_moment` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
variable {d m : ℕ}

theorem hilbertEnergyPolynomial_transpose
    (K : Fin d × Fin d→ SamplePoly d m) :
    hilbertEnergyPolynomial (fun ij : Fin d × Fin d=>K (ij.2,ij.1))=hilbertEnergyPolynomial K :=by
  simp only [hilbertEnergyPolynomial,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

end EllipsoidFitting.Graph.UsedBoundaryMoments

end
