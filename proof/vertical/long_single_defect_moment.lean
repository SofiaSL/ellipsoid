import proof.vertical.long_single_normal
import proof.vertical.long_double_source_transport
import proof.vertical.long_single_occupied_branch_moments
import graph.vertical.universal_wrap_differential
import proof.vertical.long_single_defect_response

/-!
# Long single defect moment

This module collects the following parts, each in its own section:

- `long_single_centered_join`
- `long_single_boundary_number`
- `long_single_defect_moment`
-/

/-! ## `long_single_centered_join` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  GaussianMehler GaussianCreationMoment DoubleHit SingleHitMoments
  WrapProductBridge SeedFirstWrapContractions FreshBoundaryCovariance
  HorizontalMPEvolution MPForcedRecurrence VerticalLongFiniteCoefficients
  VerticalLongNormalOccupied WrapTelescope CompressedLiftGram
variable {d m : ℕ}

theorem freshSingleBCollision_eq_transpose_singleA (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    freshSingleBCollision τ v = (freshSingleACollision τ v)ᵀ := by
  apply Matrix.ext
  intro i j
  by_cases hij : i=j
  · subst j
    simp only [freshSingleACollision,freshSingleBCollision,Matrix.transpose_apply,ite_true]
  · simp only [freshSingleACollision,freshSingleBCollision,Matrix.transpose_apply,
      ite_eq_right hij,ite_eq_right (Ne.symm hij)]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    split_ifs
    · simp only [interaction]
      ring
    · rfl

theorem boundaryPairLeadingMatrix_transpose (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    (boundaryPairLeadingMatrix τ v)ᵀ = boundaryPairLeadingMatrix τ v := by
  simp only [boundaryPairLeadingMatrix,Matrix.transpose_smul,Matrix.transpose_add,
    Matrix.transpose_transpose,add_comm]

/-- The two single-hit branches, with both literal finite zero-creation
counterterms removed before the source primitive is decomposed. -/
noncomputable def jointCreatedOperator :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] PolyMat (Fin m×Fin d) d where
  toFun K := fun i j => oneCreatedFull i j K + oneCreatedFull j i K
  map_add' K L := by
    apply Matrix.ext
    intro i j
    change oneCreatedFull i j (K+L)+oneCreatedFull j i (K+L)=
      (oneCreatedFull i j K+oneCreatedFull j i K)+(oneCreatedFull i j L+oneCreatedFull j i L)
    simp only [map_add]
    abel
  map_smul' a K := by
    apply Matrix.ext
    intro i j
    change oneCreatedFull i j (a • K)+oneCreatedFull j i (a • K)=
      a • (oneCreatedFull i j K+oneCreatedFull j i K)
    simp only [map_smul,smul_add]

theorem jointCreatedOperator_source_eval (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (jointCreatedOperator (τ.toShape.matrixPolynomial d m)) =
      freshSingleACollision τ v+freshSingleBCollision τ v-
        (boundaryPairLeadingMatrix τ v+boundaryPairLeadingMatrix τ v) := by
  apply Matrix.ext
  intro i j
  change MvPolynomial.eval (fun rc=>v rc.1 rc.2)
    (oneCreatedFull i j (τ.toShape.matrixPolynomial d m)+
      oneCreatedFull j i (τ.toShape.matrixPolynomial d m))=_
  rw [map_add,←singleCreatedPolynomial_eq_full,←singleCreatedPolynomial_eq_full,
    singleCreatedPolynomial_source_eval τ hrow hcol v i j,
    singleCreatedPolynomial_source_eval τ hrow hcol v j i,
    freshSingleBCollision_eq_transpose_singleA]
  have hj := congrArg (fun M : Mat d=>M i j) (boundaryPairLeadingMatrix_transpose τ v)
  simp only [Matrix.transpose_apply] at hj
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply,hj]
  ring

/-- General exact transport from the original signed polynomial primitive
to the corresponding native source response. -/
theorem polynomial_operator_eval_actualPrimitive
    (F : PolyMat (Fin m×Fin d) d →ₗ[ℝ] PolyMat (Fin m×Fin d) d)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (F (actualFreshSourcePrimitivePolynomial H n)) =
      forcingPrimitive
        (boundaryInitialOf H (fun τ=>evalPolyMatrix (fun rc=>v rc.1 rc.2) (F (τ.toShape.matrixPolynomial d m))))
        (boundaryForcingOf H (fun τ=>evalPolyMatrix (fun rc=>v rc.1 rc.2) (F (τ.toShape.matrixPolynomial d m)))) n := by
  induction n with
  | zero =>
    simp only [actualFreshSourcePrimitivePolynomial,forcingPrimitive_zero,boundaryInitialOf,
      framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,map_neg,map_sum,map_smul]
  | succ n ih =>
    change evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (F (actualFreshSourceForcingPolynomial H n-actualFreshSourcePrimitivePolynomial H n))=_
    rw [map_sub,map_sub,ih,forcingPrimitive_succ]
    congr 1
    simp only [actualFreshSourceForcingPolynomial,map_neg,map_sum,map_smul,map_add]
    cases n with
    | zero => rfl
    | succ n => simp only [boundaryForcingOf,VerticalLongNormalOccupied.root_stem_succ]

noncomputable def jointCreatedRawResponse (P : ℕ → PolyMat (Fin m×Fin d) d)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  evalPolyMatrix (fun rc=>v rc.1 rc.2)
    (∑j∈Finset.range (T+1),(-1 : ℝ)^j •
      aeval offdiagConstraintPoly (rawMPPrimitivePolynomial γ (T-j)) (jointCreatedOperator (P j)))

theorem jointCreatedRawResponse_eq_native (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (hcol : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    jointCreatedRawResponse (actualFreshSourcePrimitivePolynomial H) v γ T =
      EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse H v γ T (fun τ=>freshSingleACollision τ v+freshSingleBCollision τ v-
        (boundaryPairLeadingMatrix τ v+boundaryPairLeadingMatrix τ v)) := by
  simp only [jointCreatedRawResponse,map_sum,map_smul,eval_offdiagConstraintPoly_aeval,
    polynomial_operator_eval_actualPrimitive,EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse,rawPrimitiveConvolution]
  apply Finset.sum_congr rfl
  intro j hj
  clear hj
  congr 2
  induction j with
  | zero =>
    simp only [forcingPrimitive_zero,boundaryInitialOf]
    congr 1
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [jointCreatedOperator_source_eval τ (hrow τ hτ) (hcol τ hτ)]
  | succ j ih =>
    rw [forcingPrimitive_succ,forcingPrimitive_succ,ih]
    congr 1
    cases j with
    | zero =>
      simp only [boundaryForcingOf]
      congr 1
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [jointCreatedOperator_source_eval τ (hrow τ hτ) (hcol τ hτ),
        jointCreatedOperator_source_eval τ.wrap
          (FramedShape.wrap_degreeFourRows (hrow τ hτ))
          (FramedShape.wrap_regularColumns (hcol τ hτ))]
    | succ j =>
      simp only [boundaryForcingOf]
      congr 1
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [jointCreatedOperator_source_eval _
          (FramedShape.stem_degreeFourRows j (FramedShape.wrap_degreeFourRows (hrow τ hτ)))
          (FramedShape.stem_regularColumns j (FramedShape.wrap_regularColumns (hcol τ hτ))),
        jointCreatedOperator_source_eval _
          (FramedShape.wrap_degreeFourRows (FramedShape.stem_degreeFourRows j (FramedShape.wrap_degreeFourRows (hrow τ hτ))))
          (FramedShape.wrap_regularColumns (FramedShape.stem_regularColumns j (FramedShape.wrap_regularColumns (hcol τ hτ))))]

theorem jointCreatedRawResponse_eq_single_sub_two_leading (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (hcol : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    jointCreatedRawResponse (actualFreshSourcePrimitivePolynomial H) v γ T =
      singleARaw H v γ T+singleBRaw H v γ T-
        (2 : ℝ) • boundaryPairLeadingRawResponse H v γ T := by
  rw [jointCreatedRawResponse_eq_native H hrow hcol, nativeFreshResponse_add_sub]
  have hh:=nativeFreshResponse_add_sub H v γ T
    (fun τ=>boundaryPairLeadingMatrix τ v) (fun τ=>boundaryPairLeadingMatrix τ v)
    (fun _=>0)
  simp only [sub_zero,nativeFreshResponse_zero_field] at hh
  rw [hh]
  change singleARaw H v γ T+singleBRaw H v γ T-
      (boundaryPairLeadingRawResponse H v γ T+boundaryPairLeadingRawResponse H v γ T)=_
  module

noncomputable def principalCreatedResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  jointCreatedRawResponse (fun j=>-stemSourcePolynomial H j) v γ T

noncomputable def centeredFiniteDefectResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  jointCreatedRawResponse (signedRootReturnDefectPrefix H) v γ T

/-- The finite boundary counterterms cancel inside the same actual
primitive, before separating its principal stem and finite root defect. -/
theorem single_sub_two_leading_eq_principal_created_add_defect
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    singleARaw H v γ T+singleBRaw H v γ T-
        (2 : ℝ) • boundaryPairLeadingRawResponse H v γ T =
      principalCreatedResponse H v γ T+centeredFiniteDefectResponse H v γ T := by
  rw [←jointCreatedRawResponse_eq_single_sub_two_leading H hrow hcol]
  simp only [jointCreatedRawResponse,principalCreatedResponse,centeredFiniteDefectResponse,
    actualFreshSourcePrimitivePolynomial_eq_stem_and_finite_defect,
    map_add,smul_add,Finset.sum_add_distrib]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_defect_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  SingleHitMoments DoubleHitMoments UsedBoundaryMoments VerticalLongNormalOccupied HomogeneousSourceSlices
  DoubleHit HorizontalSpaceSupport HorizontalMPEvolution MPForcedRecurrence
  VerticalLongFiniteCoefficients CompressedLiftGram
variable {d m : ℕ}

theorem jointCreatedOperator_eq_single_add_transpose (K : PolyMat (Fin m × Fin d) d) :
    jointCreatedOperator K = singleCreatedPolynomial K + (singleCreatedPolynomial K)ᵀ := by
  apply Matrix.ext
  intro i j
  change oneCreatedFull i j K + oneCreatedFull j i K = _
  rw [←singleCreatedPolynomial_eq_full, ←singleCreatedPolynomial_eq_full]
  rfl

/-- The root-return defect is still a scalar multiple of the same whole
signed source after centering both single-hit branches. -/
theorem jointCreated_rootDefect_squareSlice (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hcol : ∀τ∈H.support, τ.RegularColumns)
    (n j : ℕ) :
    jointCreatedOperator (rootReturnDefectPolynomial (d:=d) (m:=m) (framedSquareSlice H n) j) =
      (rootReturnCoefficientAt d n j-1) •
        jointCreatedOperator (stemSourcePolynomial (framedSquareSlice H n) j) := by
  rw [rootReturnDefectPolynomial_squareSlice H hrow hcol, map_smul]

private theorem stem_succ_eq (τ : FramedShape) (j : ℕ) :
    FramedShape.stem (j+1) τ = FramedShape.stem j τ.wrap := by
  induction j with
  | zero => rfl
  | succ j ih => change (FramedShape.stem (j+1) τ).wrap = (FramedShape.stem j τ.wrap).wrap; rw [ih]

theorem stemSourcePolynomial_eq_sourceMap (H : FramedCombination) (j : ℕ) :
    stemSourcePolynomial (d:=d) (m:=m) H j =
      framedPolynomial d m (sourceMap H (FreshBoundaryCovariance.boundarySourceDepth j)) := by
  unfold framedPolynomial sourceMap
  rw [Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,stemSourcePolynomial]
  cases j with
  | zero => rfl
  | succ j => simp only [FreshBoundaryCovariance.boundarySourceDepth,Function.comp_apply,sourceShape,stem_succ_eq]

noncomputable def centeredDefectSourceLinear (v : Fin m → Fin d → ℝ) (j : ℕ) :
    FramedCombination →ₗ[ℝ] Mat d :=
  (evalPolyMatrix (fun rc=>v rc.1 rc.2)).toLinearMap.comp
    (jointCreatedOperator.comp (Finsupp.linearCombination ℝ (fun τ : FramedShape =>
      (VerticalRepeatedRowSplit.rootPairCoefficient (FramedShape.stem j τ) d-1) •
        (FramedShape.stem j τ).toShape.matrixPolynomial d m)))

theorem centeredDefectSourceLinear_apply (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    centeredDefectSourceLinear v j H =
      evalPolyMatrix (fun rc=>v rc.1 rc.2) (jointCreatedOperator (rootReturnDefectPolynomial H j)) := rfl

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
