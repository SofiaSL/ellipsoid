import graph.vertical.initial.derivative.terminal
import graph.vertical.actual.nonroot_comparison
import graph.vertical.used.boundary_words
import graph.vertical.used.boundary_source_transport

/-!
# Source moment

This module collects the following parts, each in its own section:

- `coordinate_moment`
- `source_moment`
-/

/-! ## `coordinate_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP UsedBoundaryMoments
variable {d m : ℕ}

noncomputable def initialDerivativeCoordinatesPolynomial
    (K : Fin d×Fin d→ SamplePoly d m) (r : Fin m) : SamplePoly d m :=
  (d : ℝ)⁻¹ • ∑ij : Fin d×Fin d,
    (creationOperator d (r,ij.1) (MvPolynomial.pderiv (r,ij.2) (K ij))+
      creationOperator d (r,ij.2) (MvPolynomial.pderiv (r,ij.1) (K ij)))

theorem initialDerivativeCoordinatesPolynomial_sum {I : Type*} (s : Finset I)
    (K : I→ Fin d×Fin d→ SamplePoly d m) (r : Fin m) :
    initialDerivativeCoordinatesPolynomial (fun ij=>∑i∈s,K i ij) r=
      ∑i∈s,initialDerivativeCoordinatesPolynomial (K i) r :=by
  simp only [initialDerivativeCoordinatesPolynomial,map_sum]
  simp_rw [←Finset.sum_add_distrib]
  rw [Finset.sum_comm,Finset.smul_sum]

theorem initialDerivativeCoordinatesPolynomial_eq_sourceSingle
    (K : Fin d×Fin d→ SamplePoly d m) (r : Fin m)
    (hz : sourceDoubleDerivativeRow r (fun i j=>K (i,j))=0) :
    initialDerivativeCoordinatesPolynomial K r=
      (d : ℝ)⁻¹ • sourceSingleDerivativeRow r (fun i j=>K (i,j)) :=by
  let M : PolyMat (Fin m×Fin d) d :=fun i j=>K (i,j)
  change initialDerivativeCoordinatesPolynomial K r=(d : ℝ)⁻¹ • sourceSingleDerivativeRow r M
  rw [sourceSingleDerivativeRow_eq_creation r M,show sourceDoubleDerivativeRow r M=0 from hz,smul_zero,add_zero]
  simp only [initialDerivativeCoordinatesPolynomial,Fintype.sum_prod_type]
  rfl

/-- The polynomial field is the literal coordinate vector of the actual
signed initial; the original-source mixed Hessian vanishes exactly. -/
theorem sourceDerivativeInitialCoordinates_eq_creation_eval (H : FramedCombination)
    (hH : H∈horizontalSpace) (v : Fin m→ Fin d→ℝ) (r : Fin m) :
    sourceDerivativeInitialCoordinates H v r=
      -MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (initialDerivativeCoordinatesPolynomial (fun ij=>framedPolynomial d m H ij.1 ij.2) r) :=by
  have hz :=horizontalSource_mixed_boundary_hessian_zero H hH (d:=d) (m:=m) r
  have hp :=initialDerivativeCoordinatesPolynomial_eq_sourceSingle (d:=d) (m:=m)
    (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r hz
  rw [hp,MvPolynomial.smul_eval]
  have hs : MvPolynomial.eval (fun rc=>v rc.1 rc.2) (sourceSingleDerivativeRow r (framedPolynomial d m H))=
      ∑τ∈H.support,H τ*MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (sourceSingleDerivativeRow r (τ.toShape.matrixPolynomial d m)) :=by
    simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
      MvPolynomial.smul_eval]
  rw [hs,Finset.mul_sum]
  simp only [sourceDerivativeInitialCoordinates,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro τ hτ
  have hτz :=proper_source_matrix_mixed_boundary_hessian_zero τ
    (HorizontalSpaceSupport.horizontalSpace_support hH τ hτ) (d:=d) (m:=m) r
  simp only [sourceDerivativeWeight,hτz,map_zero,mul_zero,sub_zero]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `source_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP HomogeneousSourceSlices
  HorizontalSpaceSupport UsedBoundaryMoments CompressedLiftGram
variable {d m Dv T : ℕ}

theorem sourceDerivativeInitialCoordinates_isPolyFn
    (H : FramedCombination) (hH : H∈horizontalSpace) (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>sourceDerivativeInitialCoordinates H v r) := by
  refine ⟨-initialDerivativeCoordinatesPolynomial
    (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r,?_⟩
  intro v
  simpa only [map_neg] using sourceDerivativeInitialCoordinates_eq_creation_eval H hH v r

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
