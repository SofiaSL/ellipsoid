import graph.h2.centered_generated_label_equiv
import graph.vertical.original_source_ibp
import graph.polynomial.matrix_norm_moments
import proof.vertical.long_single_initial_covariance_algebra
import graph.vertical.fresh.boundary_unrestricted_response
import graph.vertical.finite.forcing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import graph.vertical.tail_variance
import proof.vertical.long_single_image_probability
import graph.offdiag.inverse_projection_energy
import proof.vertical.long_single
import proof.common
import proof.vertical.long_single_defect_moment
import graph.vertical.occupied_receiver_transfer
import graph.vertical.row.number
import graph.vertical.universal_wrap_differential
import graph.fresh_boundary_pair_contractions

/-!
# Long single ward

This module collects the following parts, each in its own section:

- `long_single_initial_covariance_probability`
- `long_single_initial_inverse_source_bound`
- `long_single_initial_number_reduction`
- `long_single_kernel_collapse`
- `long_single_kernel_endpoint`
- `long_single_kernel_assembly`
- `long_single_ward`
-/

/-! ## `long_single_kernel_collapse` -/

section

open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion GaussianPolynomialEnergy MPInsertion.GaussianIBP CompressedLiftGram
  HorizontalMPEvolution MPInverse
variable {d m : ℕ}

/-- The literal signed actual stems, including both j=0 and j=T. -/
noncomputable def finiteSignedActualStemPolynomial (H : FramedCombination) (T : ℕ) :
    PolyMat (Fin m×Fin d) d :=
  ∑j∈Finset.range (T+1),(-1 : ℝ)^j • stemSourcePolynomial H j

/-- On the constraint kernel every nonterminal raw primitive has one
constant coefficient. The exceptional final coefficient is kept exactly. -/
theorem rawPrimitive_kernel_sum_collapse {V : Type*} [AddCommGroup V] [Module ℝ V]
    (γ : ℝ) (hγ : γ≠1) (T : ℕ) (f : ℕ→ V) :
    (∑j∈Finset.range (T+1),(-1 : ℝ)^j •
      ((rawMPPrimitivePolynomial γ (T-j)).coeff 0 •f j))=
      (1/(1-γ)) • (∑j∈Finset.range (T+1),(-1 : ℝ)^j •f j)+
      (γ/(1-γ)^2) • ((-1 : ℝ)^T •f T) := by
  have hzero : (rawMPPrimitivePolynomial γ 0).coeff 0=1/(1-γ)^2 := by
    rw [rawMPPrimitivePolynomial_zero_formula,signedOrthogonalMode_zero]
    simp only [AddMonoidAlgebra.coeff_smul_apply,coeff_one,ite_true,smul_eq_mul,mul_one]
  have hmain : (∑j∈Finset.range T,(-1 : ℝ)^j •
      ((rawMPPrimitivePolynomial γ (T-j)).coeff 0 •f j))=
      (1/(1-γ)) • (∑j∈Finset.range T,(-1 : ℝ)^j •f j) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjT : j< T := Finset.mem_range.mp hj
    have hpos : T-j=(T-j-1)+1 := by omega
    rw [hpos,rawMPPrimitivePolynomial_succ_coeff_zero γ hγ]
    simp only [smul_smul,mul_comm]
  have hden : 1-γ≠0 := sub_ne_zero.mpr (Ne.symm hγ)
  have hc : 1/(1-γ)^2=1/(1-γ)+γ/(1-γ)^2 := by
    field_simp
    ring
  simp only [Finset.sum_range_succ,Nat.sub_self,hzero,smul_add]
  rw [hmain,hc,add_smul,smul_add]
  simp only [smul_smul]
  module

/-- The signed created sources are the same linear creation operator on
the finite actual signed stem sum; no MP replacement of the stems occurs. -/
theorem sum_principalCreatedSource_eq_jointCreated_finite_signed_stem
    (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (T : ℕ) :
    (∑j∈Finset.range (T+1),(-1 : ℝ)^j •principalCreatedSource H v j)=
      evalPolyMatrix (fun rc=>v rc.1 rc.2)
        (jointCreatedOperator (-finiteSignedActualStemPolynomial H T)) := by
  simp only [finiteSignedActualStemPolynomial,map_neg,map_sum,map_smul,
    principalCreatedSource,smul_neg,Finset.sum_neg_distrib]

/-- The complete zero-mode response is one creation operator applied to
the finite signed actual stem sum, plus the literal final endpoint. This
identity also holds for T=0, so no artificial endpoint exception is needed. -/
theorem principalKernelResponse_eq_collapsed_signed_stem
    (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (γ : ℝ) (hγ : γ≠1) (T : ℕ) :
    principalKernelResponse H v γ T=
      (1/(1-γ)) • (((LinearMap.id : Mat d→ₗ[ℝ] Mat d)-constraintImage v)
        (evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (jointCreatedOperator (-finiteSignedActualStemPolynomial H T))))+
      (γ/(1-γ)^2) • ((-1 : ℝ)^T •
        (principalCreatedSource H v T-constraintImage v (principalCreatedSource H v T))) := by
  rw [principalKernelResponse,rawPrimitive_kernel_sum_collapse γ hγ]
  congr 1
  rw [LinearMap.sub_apply,LinearMap.id_apply]
  rw [←sum_principalCreatedSource_eq_jointCreated_finite_signed_stem]
  simp only [smul_sub,Finset.sum_sub_distrib,map_sum,map_smul]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_kernel_endpoint` -/

section

open Matrix Polynomial Filter MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  CompressedLiftGram MPInverse WrapTelescope HorizontalMPEvolution MPInsertion
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied Quantitative DoubleHit
  HorizontalSpaceSupport HomogeneousSourceSlices SingleHitMoments
  GaussianCreationMoment DoubleHitMoments
variable {d m : ℕ}

/-- The exact terminal correction in the collapsed principal kernel. -/
noncomputable def principalKernelEndpoint (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  (γ/(1-γ)^2) • ((-1 : ℝ)^T •
    (principalCreatedSource H v T-constraintImage v (principalCreatedSource H v T)))

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_kernel_assembly` -/

section

open Matrix Polynomial Filter MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse MPInsertion WrapTelescope MPInsertion.GaussianIBP
variable {d m : ℕ}

/-- The projected finite signed actual created source, before its bounded scalar coefficient. -/
noncomputable def principalSignedCreatedKernel (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (T : ℕ) : Mat d :=
  ((LinearMap.id : Mat d →ₗ[ℝ] Mat d)-constraintImage v)
    (evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (jointCreatedOperator (-finiteSignedActualStemPolynomial H T)))

theorem principalKernelResponse_eq_signedCreatedKernel_add_endpoint
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : γ≠1) (T : ℕ) :
    principalKernelResponse H v γ T =
      (1/(1-γ)) • principalSignedCreatedKernel H v T + principalKernelEndpoint H v γ T :=
  principalKernelResponse_eq_collapsed_signed_stem H v γ hγ T

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
