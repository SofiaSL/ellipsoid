import proof.polynomial.vertical.derivative
import proof.polynomial.vertical.diagonal_response
import proof.polynomial.vertical.rsc.probability
import proof.polynomial.vertical.single
import graph.offdiag.lift
import graph.polynomial.vertical.recurrent_normal
import model.invariance

/-!
# Leading

This module collects the following parts, each in its own section:

- `receiver`: Removing the initial derivative cutoff on the actual Gaussian sample
- `leading`: The explicit leading old-row receiver of the initial derivative
-/

/-! ## `receiver` -/

section

/-! # Removing the initial derivative cutoff on the actual Gaussian sample -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied CompressedLiftGram
  MPInverse WrapTelescope MPInsertion MPInsertion.GaussianIBP

local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def derivativeInverseReceiver {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹ *ᵥ sourceDerivativeInitialCoordinates H v)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `leading` -/

section

/-! # The explicit leading old-row receiver of the initial derivative

On the off-diagonal Gram window the exact inverse derivative splits into the
occupied-normal receiver, two leading boundary-rooted terms, and the
remaining old-row receiver. The first and last have polynomially small
energy on the actual horizontal source. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied CompressedLiftGram
  MPInverse MPInsertion MPInsertion.GaussianIBP InitialSourceDerivative

noncomputable def leadingDerivativeReceiver {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Mat d :=
  -JacobiKernel.offdiagReceiver v (rscLeadSequence H v 0)

end EllipsoidFitting.Quantitative.polynomialWitness

end
