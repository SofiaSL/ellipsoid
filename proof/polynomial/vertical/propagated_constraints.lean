import proof.polynomial.vertical.shared
import proof.polynomial.vertical.diagonal_response
import proof.polynomial.vertical.single
import graph.offdiag.lift
import proof.polynomial.vertical.derivative.leading
import proof.vertical.long_single_ward
import proof.polynomial.vertical.feedback
import proof.polynomial.vertical.created.witness
import proof.polynomial.vertical.column.response
import proof.polynomial.vertical.scalar.mean

/-!
# Propagated constraints

The remaining initial and kernel terms of the polynomial vertical estimate
-/

/-! ## `kernel` -/

section

/-! # The remaining initial and kernel terms of the polynomial vertical estimate -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport
  VerticalLongNormalOccupied RemainingScaffold.VerticalLong RemainingScaffold.VerticalLong.SingleHitDefect
  MPInsertion.GaussianIBP CompressedLiftGram

local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The initial derivative and root responses, the signed single-coordinate
source projected onto the constraint kernel, and their common-sample diagonal. -/
noncomputable def verticalKernelRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  verticalTraceFreePart (sourceDerivativeInitialRawResponse H v γ (T d) +
    rootSingleCombinedRawResponse H v γ (T d) + (1/(1-γ)) • principalSignedCreatedKernel H v (T d) -
    (1-γ)⁻¹ • verticalDiagonalTrial v γ H)

theorem shared_sub_kernel_eq {d m : ℕ} (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : γ ≠ 1)
    (hG : IsUnit (offdiagGram v).det) (H : FramedCombination) (hH : H∈horizontalSpace) :
    verticalSharedRemainder v γ H-verticalKernelRemainder v γ H =
      verticalTraceFreePart (principalImageResponse H v γ (T d)+principalKernelEndpoint H v γ (T d)+
        centeredFiniteDefectResponse H v γ (T d)) := by
  have hg := horizontalSpace_support hH
  have he := single_sub_two_leading_eq_principal_created_add_defect H
    (fun τ hτ => InitialWrapHermite.degreeFourRows_of_horizontalShape (hg τ hτ))
    (fun τ hτ => InitialRootedWick.horizontal_source_regularColumns (hg τ hτ)) v γ (T d)
  rw [principalCreatedResponse_eq_kernel_add_image H v hG,
    principalKernelResponse_eq_signedCreatedKernel_add_endpoint H v hγ] at he
  unfold verticalSharedRemainder verticalKernelRemainder
  rw [←verticalTraceFreePart_sub]
  congr 1
  linear_combination (norm := module) he

/-- The common-sample remainder after removing the complete newest-root response
and taking the true Gram inverse on the initial derivative. -/
noncomputable def verticalReceiverRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  verticalTraceFreePart (derivativeInverseReceiver H v+
    (1/(1-γ)) • principalSignedCreatedKernel H v (T d)-
    (1-γ)⁻¹ • verticalDiagonalTrial v γ H)

private theorem kernel_sub_receiver {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) :
    verticalKernelRemainder v γ H-verticalReceiverRemainder v γ H =
      verticalTraceFreePart ((sourceDerivativeInitialRawResponse H v γ (T d)-derivativeInverseReceiver H v)+
        rootSingleCombinedRawResponse H v γ (T d)) := by
  unfold verticalKernelRemainder verticalReceiverRemainder
  rw [←verticalTraceFreePart_sub]
  congr 1
  abel

end EllipsoidFitting.Quantitative.polynomialWitness

end
