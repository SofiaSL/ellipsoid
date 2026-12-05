import proof.polynomial.vertical.trace
import graph.polynomial.finite_forcing
import graph.offdiag.projected.diagonal_padded_eventual
import graph.polynomial.vertical.diagonal
import graph.offdiag.schur.original.source

/-!
# Diagonal response

This module collects the following parts, each in its own section:

- `forcing`: Removing finite-label forcing from the polynomial vertical residual
- `diagonal`: Projected polynomial diagonal at the calibrated vertical cutoff
- `diagonal_response`: Two-step diagonal response of the actual polynomial witness
-/

/-! ## `forcing` -/

section

/-! # Removing finite-label forcing from the polynomial vertical residual

The complete primitive response to finite-label exclusions has a vanishing
operator tail at inverse fourth-power degree. Its diagonal vanishes exactly.
The remainder consists of positive initial collisions, later contraction
remainders, and the projected diagonal.
-/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients CompressedLiftGram VerticalRawEvaluation MPInverse WrapTelescope
  MPForcedRecurrence

local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The centered positive initial and subsequent collision remainders together
with their projected-diagonal correction. -/
noncomputable def verticalTraceFreeRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let M := rawPrimitiveConvolution v γ
    (forcingPrimitive (-horizontalPositiveInitialCollision H v) (collisionRemainderForcing H v)) (T d) -
    (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H))
  M - (M.trace/d) • (1 : Mat d)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `diagonal` -/

section

/-! # Projected polynomial diagonal at the calibrated vertical cutoff

Replacing the inverse in the diagonal lift by the polynomial of degree
`T-2` costs a vanishing radius for the complete retained source.  The
estimate includes the projection, the scalar multiplier, and the trace
subtraction used in the vertical comparison. -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse VerticalLongFiniteCoefficients VerticalRawEvaluation WrapTelescope MPForcedRecurrence

local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def verticalTraceFreePart {d : ℕ} (M : Mat d) :=
  M - (M.trace / d) • (1 : Mat d)

theorem verticalTraceFreePart_sub {d : ℕ} (X Y : Mat d) :
    verticalTraceFreePart (X-Y) = verticalTraceFreePart X - verticalTraceFreePart Y := by
  simp only [verticalTraceFreePart,Matrix.trace_sub,sub_div,sub_smul]
  abel

theorem verticalTraceFreePart_qf {d : ℕ} (hd : 0< d) {M : Mat d} {r : ℝ}
    (h : QFBound M r) : QFBound (verticalTraceFreePart M) (2*r) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht : |M.trace/d| ≤ r := by
    rw [abs_div,abs_of_nonneg hd'.le,div_le_iff₀ hd',mul_comm]
    exact MiddleTailSourceVariance.abs_trace_le_of_qfBound h
  have hI : QFBound (1 : Mat d) 1 := by
    refine ⟨Matrix.isSymm_one,fun x => ?_⟩
    have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
    simp [abs_of_nonneg hx]
  exact (h.sub (hI.smul (M.trace/d))).mono (by simpa only [mul_one,two_mul] using add_le_add_right ht r)

noncomputable def verticalDiagonalPolynomial {d : ℕ} (γ : ℝ) :=
  mpInversePolynomial γ (T d - 2)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `diagonal_response` -/

section

/-! # Two-step diagonal response of the actual polynomial witness -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse VerticalLongFiniteCoefficients VerticalRawEvaluation WrapTelescope
  MPForcedRecurrence GramRankOne PolynomialDiagonal

local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def verticalDiagonalTrial {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := aeval (offdiagGram v) p *ᵥ constraintMap v (evaluateFramed v H)
  trialResponse v w (trialWeights v γ p w) (trialCoordinates v γ p w)

noncomputable def verticalDiagonalTrialRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  verticalTraceFreePart (rawPrimitiveConvolution v γ
    (forcingPrimitive (-horizontalPositiveInitialCollision H v) (collisionRemainderForcing H v)) (T d) -
    (1-γ)⁻¹ • verticalDiagonalTrial v γ H)

theorem diagonal_trial_source_gates {d m : ℕ} (hd : 1≤ d) (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ' : γ≤3/4) (H : FramedCombination)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (hC : ‖H2Covariance.h2Gram v‖ ≤ 2)
    (hP : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ ((d:ℝ)⁻¹)^2)
    {U : ℝ} (hU : 0≤ U) (hE : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ U^2) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    let G := offdiagGram v
    let w := aeval G p *ᵥ constraintMap v (evaluateFramed v H)
    ‖1-G*aeval G p‖ ≤ 4*((d:ℝ)⁻¹)^2 ∧ ‖traceFreeDiagonalCoordinates v‖ ≤ 2 ∧
      euclidean ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w) ≤ 404*U ∧ euclidean w ≤ 202*U := by
  let p := verticalDiagonalPolynomial (d:=d) γ
  let G := offdiagGram v
  let P := aeval G p
  let X := evaluateFramed v H
  let g := constraintMap v X
  let w := P *ᵥ g
  let C := traceFreeDiagonalCoordinates v
  have hd' : 1≤(d:ℝ) := by exact_mod_cast hd
  have hδ1 : ((d:ℝ)⁻¹)^2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd')
  have hP' : ‖P‖ ≤ 101 := by
    calc
      _=‖(P-G⁻¹)+G⁻¹‖ := by rw [sub_add_cancel]
      _≤‖P-G⁻¹‖+‖G⁻¹‖ := norm_add_le _ _
      _≤1+100 := add_le_add (by rw [norm_sub_rev];exact hP.trans hδ1)
        (norm_inverse_le_of_mp_window hγ hγ' hG)
      _=_ := by norm_num
  have hη : ‖1-G*P‖ ≤ 4*((d:ℝ)⁻¹)^2 := by
    have hi : G*G⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_det_of_mp_window hγ hγ' hG)
    calc
      _=‖G*(G⁻¹-P)‖ := by rw [Matrix.mul_sub,hi]
      _≤‖G‖*‖G⁻¹-P‖ := norm_mul_le _ _
      _≤_ := mul_le_mul (norm_offdiagGram_le_four_of_window v hγ hγ' hG) hP (norm_nonneg _) (by norm_num)
  have hC2 := traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2 (by omega) v hC
  have hCT : ‖Cᵀ‖ ≤ 2 := by change ‖Cᵀ‖^2≤2 at hC2; nlinarith
  have hC' : ‖C‖ ≤ 2 := by simpa only [realMatrix_l2_opNorm_transpose] using hCT
  have hoff : offdiagProjection d X=X := by
    have hz (i : Fin d) : X i i=0 := by
      simp only [X,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,
        Matrix.smul_apply,smul_eq_mul,FramedShape.matrix_diag_eq_zero,mul_zero,Finset.sum_const_zero]
    ext i j
    by_cases hij : i=j
    · subst j; simp [offdiagProjection_apply,SeedAlgebra.seedOffDiag,hz]
    · simp [offdiagProjection_apply,SeedAlgebra.seedOffDiag,hij]
  have he : euclidean g ≤ 2*U := by
    apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity : 0≤2*U)).mp
    rw [euclidean_sq]
    exact (constraintMap_energy_le_frob_of_mp_window v hγ hγ' hG X hoff).trans
      ((mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤4)).trans_eq (by ring))
  have hw : euclidean w ≤ 202*U :=
    (euclidean_mulVec P g).trans ((mul_le_mul hP' he (euclidean_nonneg _) (by norm_num)).trans_eq (by ring))
  have hu : euclidean (Cᵀ *ᵥ w) ≤ 404*U :=
    (euclidean_mulVec _ _).trans ((mul_le_mul hCT hw (euclidean_nonneg _) (by norm_num)).trans_eq (by ring))
  exact ⟨hη,hC',hu,hw⟩

theorem diagonal_kernel_rate :
    ∀ᶠ d : ℕ in atTop,
      schurPaddedFixedCenteredInverseRadius*(sharpenedTraceOrder 0 d:ℝ)^2*(d:ℝ)^(-1/2:ℝ)
        ≤ (d:ℝ)^(-1/3:ℝ) := by
  let C := schurPaddedFixedCenteredInverseRadius
  have hlog := ((isLittleO_log_rpow_rpow_atTop (6:ℝ) (by norm_num : (0:ℝ)<1/6)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul |C|
  rw [mul_zero] at hlog
  filter_upwards [(sharpenedTraceOrder_isLittleO_log_cube 0).def zero_lt_one,
    hlog.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (1:ℕ)] with d hq hlog hd
  have hd' : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd'
  have hq' : (sharpenedTraceOrder 0 d:ℝ) ≤ Real.log (d:ℝ)^3 := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hd') 3),one_mul] using hq
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hq' 2
  have hC : |C| *(Real.log (d:ℝ)^6) ≤ (d:ℝ)^(1/6:ℝ) := by
    have hh : |C| * (Real.log (d:ℝ)^6)/(d:ℝ)^(1/6:ℝ) ≤ 1 := by
      simpa only [Function.comp_apply,Real.rpow_ofNat,mul_div_assoc] using hlog
    simpa only [one_mul] using (div_le_iff₀ (Real.rpow_pos_of_pos hd0 _)).mp hh
  calc
    _ ≤ (|C| *(Real.log (d:ℝ)^6))*(d:ℝ)^(-1/2:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (le_abs_self C) (by simpa only [←pow_mul] using hpow) (sq_nonneg _) (abs_nonneg _)
    _ ≤ (d:ℝ)^(1/6:ℝ)*(d:ℝ)^(-1/2:ℝ) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [←Real.rpow_add hd0];norm_num

end EllipsoidFitting.Quantitative.polynomialWitness

end
