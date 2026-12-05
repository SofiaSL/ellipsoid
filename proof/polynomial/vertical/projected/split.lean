import proof.polynomial.vertical.projected.hessian_energy
import proof.vertical.long_single_ward
import graph.vertical.universal_wrap_differential
import graph.vertical.occupied_receiver_transfer
import graph.vertical.source.boundary_derivatives
import graph.compressed.mp_inverse_identity
import graph.horizontal.mp_signed_graph_telescope
import proof.vertical.long_single_normal
import proof.vertical.long_single_defect_moment
import proof.polynomial.vertical.derivative
import graph.vertical.signed_normal_occupied_high_moment
import proof.polynomial.vertical.double
import proof.polynomial.vertical.diagonal_response
import proof.polynomial.vertical.single
import graph.offdiag.lift
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Split

Removing the mixed contraction from the true inverse image
-/

/-! ## `receiver` -/

section

/-! # Removing the mixed contraction from the true inverse image -/
open Filter Topology Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  VerticalLongNormalOccupied DoubleHitMoments SingleHitMoments ProperRecursion CompressedLiftGram

variable {d m : ℕ}

/-- The two pure contractions, creation–creation and annihilation–annihilation,
of the exact same measured polynomial. -/
noncomputable def pureCoordinates (K : PolyMat (Fin m × Fin d) d) (r : Fin m) : SamplePoly d m :=
  doubleCreationRow r K+((d:ℝ)⁻¹)^2 • sourceDoubleDerivativeRow r K

theorem constraint_row_eq_pure_add_mixed (K : PolyMat (Fin m × Fin d) d) (hz : ∀i,K i i=0) (r : Fin m) :
    sourceConstraintRow r K=pureCoordinates K r+mixedCoordinates K r := by
  simp only [sourceConstraintRow,pureCoordinates,doubleCreationRow,sourceDoubleDerivativeRow,
    mixedCoordinates,initialDerivativeCoordinatesPolynomial,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.sum_prod_type,Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i=j
  · subst j
    simp [hz,gaussianCreation]
  · have hh := gaussianCreation_twice (r,i) (r,j) (by simpa using hij) (K i j)
    rw [hh]
    change _=(_+_)+_ • (gaussianCreation (r,i) _+gaussianCreation (r,j) _)
    unfold gaussianCreation
    rw [pderiv_comm (r,j) (r,i)]
    simp only [MvPolynomial.smul_eq_C_mul,map_pow]
    ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
