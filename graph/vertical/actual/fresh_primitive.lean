import graph.vertical.occupied_receiver_transfer
import graph.vertical.row.number
import graph.vertical.universal_wrap_differential
import graph.fresh_boundary_pair_contractions
import graph.horizontal.mp_signed_graph_telescope
import graph.vertical.gaussian.gradient_smoothing
import graph.vertical.other.collision

/-!
# Fresh primitive

This module collects the following parts, each in its own section:

- `constraint_receiver`
- `fresh_response_ward`
- `fresh_primitive`
-/

/-! ## `constraint_receiver` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy CompressedLiftGram HorizontalMPEvolution WrapTelescope
variable {d m : ℕ}

private theorem eval_offdiagConstraintPoly_pow (n : ℕ)
    (K : PolyMat (Fin m×Fin d) d) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) ((offdiagConstraintPoly^n) K)=
      ((offdiagLiftConstraint v)^n) (evalPolyMatrix (fun rc=>v rc.1 rc.2) K) := by
  induction n with
  | zero => simp only [pow_zero,one_apply_eq_self]
  | succ n ih =>
    simp only [pow_succ',mul_apply_eq_comp,offdiagConstraintPoly_eval,ih]

theorem eval_offdiagConstraintPoly_aeval (p : ℝ[X])
    (K : PolyMat (Fin m×Fin d) d) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (aeval offdiagConstraintPoly p K)=
      aeval (offdiagLiftConstraint v) p (evalPolyMatrix (fun rc=>v rc.1 rc.2) K) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add,LinearMap.add_apply,ihp,ihq]
  | monomial n c =>
    simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      LinearMap.smul_apply,map_smul,eval_offdiagConstraintPoly_pow]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `fresh_primitive` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof SeedFirstWrapContractions
  WrapTelescope HorizontalMPEvolution FreshBoundaryCovariance VerticalRepeatedRowSplit
  MPForcedRecurrence VerticalLongNormalOccupied VerticalLongFiniteCoefficients
variable {d m : ℕ}

/-- The actual full fresh-coordinate sector, including both boundary pair
records and every other old-coordinate hit. -/
noncomputable def actualFreshCoordinateRawResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive
    (boundaryInitialOf H (fun τ=>freshSampleCoordinateCollision τ v))
    (boundaryForcingOf H (fun τ=>freshSampleCoordinateCollision τ v))) T

/-- Original signed source polynomials drive exactly the same primitive.
The finite root-return coefficient is retained on every actual stem. -/
noncomputable def actualFreshSourceForcingPolynomial (H : FramedCombination)
    (n : ℕ) : PolyMat (Fin m×Fin d) d :=
  -(∑τ∈H.support,H τ •
    (rootPairCoefficient (FramedShape.stem n τ) d •
      (FramedShape.stem n τ).toShape.matrixPolynomial d m+
      (FramedShape.stem n τ).wrap.toShape.matrixPolynomial d m))

noncomputable def actualFreshSourcePrimitivePolynomial (H : FramedCombination)
    (n : ℕ) : PolyMat (Fin m×Fin d) d :=
  forcingPrimitive (-framedPolynomial d m H) (actualFreshSourceForcingPolynomial H) n

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
