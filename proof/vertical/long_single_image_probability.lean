import proof.vertical.long_double_decomposition
import proof.vertical.long_single_defect_moment
import graph.vertical.finite.forcing
import graph.vertical.initial.derivative.terminal

/-!
# Long single image probability

This module collects the following parts, each in its own section:

- `long_single_created_geometric`
- `long_single_defect_transfer`
- `long_single_image`
- `long_single_image_probability`
-/

/-! ## `long_single_created_geometric` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  SingleHitMoments DoubleHitMoments UsedBoundaryMoments VerticalLongNormalOccupied HomogeneousSourceSlices
  DoubleHit HorizontalSpaceSupport HorizontalMPEvolution MPForcedRecurrence
  VerticalLongFiniteCoefficients CompressedLiftGram
variable {d m Dv T : ℕ}

private theorem singleHitMomentNumerator_nonneg (D : ℕ) : 0 ≤ singleHitMomentNumerator D := by
  unfold singleHitMomentNumerator freshRowMomentConstant columnOccupancyMomentConstant
  positivity

/-- The geometric source coefficient has fixed polynomial metadata growth. -/
theorem jointCreated_geometric_coefficient_le (Dv T : ℕ) :
    (Dv+1 : ℝ)*8*(singleHitMomentNumerator (4*(Dv+T))+1) ≤
      (2 : ℝ)^145*(Dv+T+2 : ℝ)^15 := by
  let D := 4*(Dv+T)
  let W : ℝ := Dv+T+2
  have hc : 1 ≤ columnOccupancyMomentConstant D := by
    unfold columnOccupancyMomentConstant
    have h : 1 ≤ 512*(D+1 : ℝ)^2+1 := by nlinarith [sq_nonneg (D+1 : ℝ)]
    nlinarith [sq_nonneg (512*(D+1 : ℝ)^2)]
  have hcn : 0 ≤ columnOccupancyMomentConstant D := by linarith
  have hsd : singleHitMomentNumerator D ≤ doubleHitMomentNumerator D := by
    unfold singleHitMomentNumerator doubleHitMomentNumerator
    apply mul_le_mul_of_nonneg_left _ (by unfold freshRowMomentConstant; positivity)
    nlinarith
  have hW : 1 ≤ W := by dsimp [W]; linarith [Nat.cast_nonneg Dv (α:=ℝ),Nat.cast_nonneg T (α:=ℝ)]
  have hD : (D+4 : ℝ) ≤ 4*W := by
    dsimp [D,W]
    push_cast
    linarith
  have hmd : 4*(singleHitMomentNumerator D+1) ≤ 4*(doubleHitMomentNumerator D+1) := by
    linarith
  have hNum : 4*(singleHitMomentNumerator D+1) ≤ (2:ℝ)^144*W^14 :=
    hmd.trans (doubleHit_source_constant_le hW hD)
  have hDv : (Dv+1:ℝ) ≤ W := by dsimp [W]; linarith [Nat.cast_nonneg T (α:=ℝ)]
  have hsN : 0 ≤ singleHitMomentNumerator D := singleHitMomentNumerator_nonneg D
  calc
    _ = (Dv+1:ℝ)*2*(4*(singleHitMomentNumerator D+1)) := by dsimp [D]; ring
    _ ≤ W*2*((2:ℝ)^144*W^14) := by
      gcongr
    _ = _ := by dsimp [W]; ring

noncomputable def principalCreatedStemSourceLinear (v : Fin m → Fin d → ℝ) (j : ℕ) :
    FramedCombination →ₗ[ℝ] Mat d :=
  (evalPolyMatrix (fun rc=>v rc.1 rc.2)).toLinearMap.comp
    (jointCreatedOperator.comp (Finsupp.linearCombination ℝ (fun τ : FramedShape =>
      (FramedShape.stem j τ).toShape.matrixPolynomial d m)))

theorem principalCreatedStemSourceLinear_apply (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    principalCreatedStemSourceLinear v j H =
      evalPolyMatrix (fun rc=>v rc.1 rc.2) (jointCreatedOperator (stemSourcePolynomial H j)) := rfl

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_defect_transfer` -/

section

open Polynomial Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  VerticalLongFiniteCoefficients HorizontalMPEvolution CompressedLiftGram MPForcedRecurrence
  GaussianMehler GaussianCreationMoment DoubleHit
variable {d m : ℕ}

/-- The actual centered root-return defect source, retaining both orientations. -/
noncomputable def centeredDefectSource (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : Mat d :=
  evalPolyMatrix (fun rc => v rc.1 rc.2)
    (jointCreatedOperator (rootReturnDefectPolynomial H j))

theorem centeredDefectSource_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : (centeredDefectSource H v j).IsSymm := by
  apply Matrix.ext
  intro a b
  change MvPolynomial.eval _ (oneCreatedFull b a _+oneCreatedFull a b _)=
    MvPolynomial.eval _ (oneCreatedFull a b _+oneCreatedFull b a _)
  rw [add_comm]

theorem centeredDefectSource_diag (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) (a : Fin d) : centeredDefectSource H v j a a=0 := by
  change MvPolynomial.eval _ (oneCreatedFull a a _+oneCreatedFull a a _)=0
  simp [oneCreatedFull]

theorem centeredDefectSource_isPolyFn (H : FramedCombination) (j : ℕ) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredDefectSource H v j a b) :=
  ⟨jointCreatedOperator (rootReturnDefectPolynomial H j) a b, fun _ => rfl⟩

/-- The alternating defect prefix is the zero-initial response to its literal
negative centered root-return forcing. No source hypothesis is introduced. -/
theorem eval_jointCreated_signedPrefix_eq_forcingPrimitive
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (j : ℕ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2)
      (jointCreatedOperator (signedRootReturnDefectPrefix H j))=
      forcingPrimitive 0 (fun i => -centeredDefectSource H v i) j := by
  induction j with
  | zero => simp only [signedRootReturnDefectPrefix_zero, map_zero, forcingPrimitive_zero]
  | succ j ih =>
    rw [signedRootReturnDefectPrefix_succ, map_sub, map_neg, map_sub, map_neg,
      ih, forcingPrimitive_succ]
    rfl

theorem centeredFiniteDefectResponse_eq_forcing_response
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    centeredFiniteDefectResponse H v γ T=
      rawPrimitiveConvolution v γ
        (forcingPrimitive 0 (fun j => -centeredDefectSource H v j)) T := by
  simp only [centeredFiniteDefectResponse, jointCreatedRawResponse, map_sum, map_smul,
    eval_offdiagConstraintPoly_aeval, eval_jointCreated_signedPrefix_eq_forcingPrimitive,
    rawPrimitiveConvolution]

theorem centeredFiniteDefectResponse_isSymm
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    (centeredFiniteDefectResponse H v γ T).IsSymm := by
  rw [centeredFiniteDefectResponse_eq_forcing_response]
  apply rawPrimitiveConvolution_isSymm
  intro j _
  apply forcingPrimitive_isSymm
  · simp [Matrix.IsSymm]
  · intro r _
    exact (centeredDefectSource_isSymm H v r).neg

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_image` -/

section

open Matrix Polynomial Filter MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  CompressedLiftGram MPInverse WrapTelescope HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied
variable {d m : ℕ}

/-- The literal positive-spectrum projection, with the actual sample Gram inverse. -/
noncomputable def constraintImage (v : Fin m → Fin d → ℝ) : Mat d →ₗ[ℝ] Mat d :=
  (offdiagLift v).comp ((offdiagGram v)⁻¹.mulVecLin.comp (constraintMap v))

theorem constraintImage_apply (v : Fin m → Fin d → ℝ) (K : Mat d) :
    constraintImage v K=offdiagLift v ((offdiagGram v)⁻¹*ᵥconstraintMap v K) := rfl

theorem constraintImage_polynomial (v : Fin m → Fin d → ℝ) (p : ℝ[X]) (K : Mat d) :
    aeval (offdiagLiftConstraint v) p (constraintImage v K)=
      offdiagLift v ((aeval (offdiagGram v) p*(offdiagGram v)⁻¹)*ᵥconstraintMap v K) := by
  rw [constraintImage_apply,offdiagLift_matrix_polynomial_intertwine,Matrix.mulVec_mulVec]

/-- The zero mode is retained exactly, rather than assigned MP decay. -/
theorem polynomial_response_eq_kernel_add_image (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (p : ℝ[X]) (K : Mat d) :
    aeval (offdiagLiftConstraint v) p K=
      p.coeff 0 • (K-constraintImage v K)+
        aeval (offdiagLiftConstraint v) p (constraintImage v K) := by
  rw [offdiagLiftConstraint_polynomial_split,aeval_divX_eq_inverse_mul _ hG,
    constraintImage_polynomial,constraintImage_apply]
  have hc : (offdiagGram v)⁻¹*aeval (offdiagGram v) p=
      aeval (offdiagGram v) p*(offdiagGram v)⁻¹ := by
    have hcomm : aeval (offdiagGram v) p*offdiagGram v=
        offdiagGram v*aeval (offdiagGram v) p := by
      simpa only [map_mul,aeval_X] using congrArg
        (fun q : ℝ[X]=>aeval (offdiagGram v) q) (mul_comm p X)
    calc
      _ = ((offdiagGram v)⁻¹*aeval (offdiagGram v) p)*
          (offdiagGram v*(offdiagGram v)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hG,mul_one]
      _ = (offdiagGram v)⁻¹*(aeval (offdiagGram v) p*offdiagGram v)*
          (offdiagGram v)⁻¹ := by noncomm_ring
      _ = _ := by rw [hcomm,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hG,one_mul]
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mulVec,
    Matrix.smul_mulVec,map_sub,map_smul,hc,smul_sub]
  abel

theorem image_polynomial_frob_le (v : Fin m → Fin d → ℝ) {γ B : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (p : ℝ[X])
    (hB : 0≤ B) (hp : ‖aeval (offdiagGram v) p‖≤ B)
    (K : Mat d) (hK : offdiagProjection d K=K) :
    frobInner (aeval (offdiagLiftConstraint v) p (constraintImage v K))
      (aeval (offdiagLiftConstraint v) p (constraintImage v K))≤(400*B)^2*frobInner K K := by
  rw [constraintImage_polynomial]
  have hn : ‖aeval (offdiagGram v) p*(offdiagGram v)⁻¹‖≤ B*100 :=
    (norm_mul_le _ _).trans (mul_le_mul hp (norm_inverse_le_of_mp_window hγ hγ1 hG)
      (norm_nonneg _) hB)
  have hf := offdiagLift_mulVec_frob_le_of_mp_window v hγ hγ1 hG
    (aeval (offdiagGram v) p*(offdiagGram v)⁻¹) (constraintMap v K)
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by norm_num : (0 : ℝ)≤4))
    (constraintMap_energy_le_frob_of_mp_window v hγ hγ1 hG K hK)
    (by simpa using dotProduct_star_self_nonneg (constraintMap v K)) (by positivity)
  apply hf.trans
  convert hm using 1
  ring

/-- All primitive cutoffs, including zero and one, have the same positive-band envelope. -/
theorem norm_rawPrimitive_le_geometric {G : Mat m} {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (n : ℕ) : ‖aeval G (rawMPPrimitivePolynomial γ n)‖≤
      20000*(n+1 : ℝ)*(15/16 : ℝ)^n := by
  have hb : ‖aeval G (rawMPPrimitivePolynomial γ n)‖≤17440 :=
    norm_rawMPPrimitivePolynomial_le_of_zero_or_window (isSymm_of_shifted_qfBound hG)
      hγ hγ1 (fun x hx => Or.inr (spectrum_abs_sub_le_of_shifted_qfBound hG hx)) n
  rcases n with _ | n
  · norm_num at hb ⊢; exact hb.trans (by norm_num)
  rcases n with _ | n
  · norm_num at hb ⊢; exact hb.trans (by norm_num)
  have hh := norm_rawMPPrimitive_add_two_le_of_mp_window hγ hγ1 hG n
  apply hh.trans
  simp only [show n+1+1=n+2 by omega,pow_add,pow_two]
  push_cast
  nlinarith [mul_nonneg (show (0 : ℝ)≤ n+3 by positivity)
    (show (0 : ℝ)≤(15/16)^n by positivity)]

noncomputable def principalCreatedSource (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : Mat d :=
  evalPolyMatrix (fun rc=>v rc.1 rc.2) (jointCreatedOperator (-stemSourcePolynomial H j))

theorem principalCreatedSource_diag (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) (a : Fin d) : principalCreatedSource H v j a a=0 := by
  change MvPolynomial.eval _ (oneCreatedFull a a _+oneCreatedFull a a _)=0
  simp [oneCreatedFull]

noncomputable def principalImageResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  ∑j∈Finset.range (T+1),(-1 : ℝ)^j •
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (T-j))
      (constraintImage v (principalCreatedSource H v j))

noncomputable def principalKernelResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  ∑j∈Finset.range (T+1),(-1 : ℝ)^j •
    ((rawMPPrimitivePolynomial γ (T-j)).coeff 0 •
      (principalCreatedSource H v j-constraintImage v (principalCreatedSource H v j)))

/-- The split is for the actual signed stems at the literal finite cutoff. -/
theorem principalCreatedResponse_eq_kernel_add_image
    (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (T : ℕ) :
    principalCreatedResponse H v γ T=
      principalKernelResponse H v γ T+principalImageResponse H v γ T := by
  simp only [principalCreatedResponse,jointCreatedRawResponse,map_sum,map_smul,
    eval_offdiagConstraintPoly_aeval,principalImageResponse,principalKernelResponse,
    ←Finset.sum_add_distrib,←smul_add]
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun K : Mat d => (-1 : ℝ)^j • K)
    (polynomial_response_eq_kernel_add_image v hG _ (principalCreatedSource H v j))

/-- Decay from both ends of the actual convolution: the positive receiver
controls early stems, and the source decay controls the late stems. -/
theorem principalImageResponse_frob_le (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) {γ B : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (T : ℕ) (hB : 0≤ B)
    (hsource : ∀j≤ T, frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)≤
      B*((15/16 : ℝ)^j)^2) :
    frobInner (principalImageResponse H v γ T) (principalImageResponse H v γ T)≤
      (8000000*(T+1 : ℝ)^2*(15/16 : ℝ)^T)^2*B := by
  let term := fun j => (-1 : ℝ)^j •
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (T-j))
      (constraintImage v (principalCreatedSource H v j))
  have he (j : ℕ) (hj : j∈Finset.range (T+1)) :
      frobInner (term j) (term j)≤(8000000*(T+1 : ℝ)*(15/16 : ℝ)^T)^2*B := by
    have hjT : j≤ T := by have := Finset.mem_range.mp hj; omega
    have hOff : offdiagProjection d (principalCreatedSource H v j)=principalCreatedSource H v j :=
      offdiagProjection_eq_self_of_diag_zero _ (principalCreatedSource_diag H v j)
    have hh := image_polynomial_frob_le v hγ hγ1 hG
      (rawMPPrimitivePolynomial γ (T-j)) (by positivity)
      (norm_rawPrimitive_le_geometric hγ hγ1 hG (T-j)) _ hOff
    have hsign : ((-1 : ℝ)^j)^2=1 := by
      rw [←pow_mul,Nat.mul_comm j 2,pow_mul]; norm_num
    dsimp only [term]
    rw [EllipsoidFitting.frobInner_smul_smul,hsign,one_mul]
    apply hh.trans
    have hn : ((T-j : ℕ)+1 : ℝ)≤ T+1 := by exact_mod_cast (show T-j+1≤ T+1 by omega)
    have hp : (15/16 : ℝ)^(T-j)*(15/16 : ℝ)^j=(15/16 : ℝ)^T := by
      rw [←pow_add,Nat.sub_add_cancel hjT]
    calc
      _ ≤ (400*(20000*((T-j : ℕ)+1 : ℝ)*(15/16 : ℝ)^(T-j)))^2*
          (B*((15/16 : ℝ)^j)^2) :=
        mul_le_mul_of_nonneg_left (hsource j hjT) (sq_nonneg _)
      _ = (8000000*((T-j : ℕ)+1 : ℝ)*((15/16 : ℝ)^(T-j)*(15/16 : ℝ)^j))^2*B := by ring
      _ = (8000000*((T-j : ℕ)+1 : ℝ)*(15/16 : ℝ)^T)^2*B := by rw [hp]
      _ ≤ _ := by gcongr
  have hs := frob_sum_le_card (Finset.range (T+1)) term
  have hh := mul_le_mul_of_nonneg_left (Finset.sum_le_sum he)
    (show (0 : ℝ)≤(Finset.range (T+1)).card by positivity)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh hs
  change frobInner (principalImageResponse H v γ T) (principalImageResponse H v γ T)≤_ at hs
  apply hs.trans
  convert hh using 1
  push_cast
  ring

theorem principalCreatedSource_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : (principalCreatedSource H v j).IsSymm := by
  apply Matrix.ext
  intro a b
  change MvPolynomial.eval _ (oneCreatedFull b a _+oneCreatedFull a b _)=
    MvPolynomial.eval _ (oneCreatedFull a b _+oneCreatedFull b a _)
  rw [add_comm]

theorem principalImageResponse_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : (principalImageResponse H v γ T).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  simp only [principalImageResponse,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have ht : (aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (T-j))
      (constraintImage v (principalCreatedSource H v j))).IsSymm := by
    rw [constraintImage_polynomial]
    exact offdiagLift_isSymm v _
  rw [ht.apply a b]

theorem principalCreatedSource_isPolyFn (H : FramedCombination) (j : ℕ) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>principalCreatedSource H v j a b) :=
  ⟨jointCreatedOperator (-stemSourcePolynomial H j) a b, fun _=>rfl⟩

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
