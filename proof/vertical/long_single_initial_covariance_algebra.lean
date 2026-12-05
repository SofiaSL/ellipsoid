import proof.vertical.long_single_image_probability
import proof.vertical.long_masked_creation_moment
import graph.vertical.initial.derivative.terminal
import graph.vertical.tail_variance
import proof.vertical.long_double_decomposition
import proof.vertical.long_single_normal
import proof.vertical.long_single_defect_moment
import Mathlib.Algebra.MvPolynomial.Funext
import graph.vertical.occupied_receiver_transfer
import graph.vertical.angular.matrix_insertion
import graph.vertical.source.boundary_derivatives
import graph.h2.centered_generated_label_equiv
import graph.vertical.original_source_ibp
import graph.polynomial.matrix_norm_moments
import graph.vertical.fresh.boundary
import graph.offdiag.lift

/-!
# Long single initial covariance algebra

This module collects the following parts, each in its own section:

- `long_single_image_bound`
- `long_single_initial_fresh_rows`
- `long_single_initial_angular_source_contraction`
- `long_single_initial_fresh_derivative`
- `long_single_initial_covariance_algebra`
-/

/-! ## `long_single_image_bound` -/

section

open Matrix Polynomial Filter MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  CompressedLiftGram MPInverse WrapTelescope HorizontalMPEvolution MPInsertion
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied Quantitative DoubleHit
  HorizontalSpaceSupport HomogeneousSourceSlices SingleHitMoments GaussianCreationMoment DoubleHitMoments
variable {d m : ℕ}

/-- The original logarithmic cap absorbs the entire geometric convolution. -/
theorem eventually_principalImage_receiver_decay (κ : ℝ) (hκ : 1280≤κ) :
    ∀ᶠ d : ℕ in atTop, ∀N : ℕ,
      8000000*(mpLongInverseCap κ d N+1 : ℝ)^2*(15/16 : ℝ)^(mpLongInverseCap κ d N)≤
        (d : ℝ)^(-10 : ℝ) := by
  filter_upwards [eventually_mpInsertion_cubic_tail_sub_two_le κ hκ,
    tendsto_log_dimension.eventually_ge_atTop (1 : ℝ)] with d htail hlog N
  let T := mpLongInverseCap κ d N
  have hTceil : κ*Real.log (d : ℝ)≤(T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast
      (le_max_right N (Nat.ceil (κ*Real.log (d : ℝ)))))
  have hT : (640 : ℝ)≤ T := by nlinarith only [hTceil,hlog,hκ]
  have hTn : 2≤ T := by exact_mod_cast (show (2 : ℝ)≤ T by linarith)
  have hp : (15/16 : ℝ)^T≤(15/16 : ℝ)^(T-2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le T 2)
  have hfactor : 8000000*(T+1 : ℝ)^2≤50000*(T : ℝ)^3 := by
    have h1 : (T+1 : ℝ)^2≤4*(T : ℝ)^2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right hT (sq_nonneg (T : ℝ))
    nlinarith only [h1,h2]
  have hb := mul_le_mul hfactor hp (by positivity : (0 : ℝ)≤(15/16)^T) (by positivity)
  exact hb.trans (by simpa only [T,Nat.sub_add_cancel hTn] using htail N)

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_initial_fresh_rows` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
variable {d m : ℕ}

noncomputable def freshSourceLinear (r : Fin m) :
    PolyMat (Fin m×Fin d) d→ₗ[ℝ]PolyMat (Fin m×Fin d) d :=
  LinearMap.id-(1/4 : ℝ) • rowNumberPolyMatrix r

theorem freshSourceLinear_apply (r : Fin m) (K : PolyMat (Fin m×Fin d) d) :
    freshSourceLinear r K=K-(1/4 : ℝ) • rowNumberPolyMatrix r K := rfl

theorem freshSourceLinear_source (τ : FramedShape) (hrow : τ.DegreeFourRows) (r : Fin m) :
    freshSourceLinear r (τ.toShape.matrixPolynomial d m)=
      ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r∉Set.range s then Matrix.single (c 0) (c 1) (sourceLabelPolynomial τ s c) else 0 := by
  rw [source_matrixPolynomial_eq_label_singles, map_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  rw [freshSourceLinear_apply, rowNumberPolyMatrix_single,
    rowNumberOperator_sourceLabel_degreeFour r τ hrow s c]
  by_cases hr : r∈Set.range s
  · simp only [ite_eq_left hr, ite_eq_right (not_not.mpr hr), Matrix.smul_single]
    norm_num only [smul_smul, show (1/4 : ℝ)*4=1 by norm_num, one_smul, sub_self]
  · simp only [ite_eq_right hr, ite_eq_left hr, zero_smul, Matrix.single_zero, smul_zero, sub_zero]

theorem freshSourceLinear_source_derivative_zero (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (r : Fin m) (a i j : Fin d) :
    MvPolynomial.pderiv (r,a) (freshSourceLinear r (τ.toShape.matrixPolynomial d m) i j)=0 := by
  rw [freshSourceLinear_source τ hrow r]
  simp only [Matrix.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro c _
  by_cases hr : r∉Set.range s
  · rw [ite_eq_left hr]
    simp only [Matrix.single_apply]
    split_ifs
    · exact sourceLabelPolynomial_pderiv_fresh τ s c r a hr
    · exact map_zero _
  · simp only [ite_eq_right hr, Matrix.zero_apply, map_zero]

theorem freshSourceLinear_framed_derivative_zero (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (r : Fin m) (a i j : Fin d) :
    MvPolynomial.pderiv (r,a) (freshSourceLinear r (framedPolynomial d m H) i j)=0 := by
  simp only [framedPolynomial, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, Derivation.map_smul]
  apply Finset.sum_eq_zero
  intro τ hτ
  rw [freshSourceLinear_source_derivative_zero τ (hrow τ hτ) r a i j, smul_zero]

theorem freshSourceLinear_framed_eq_source_sub_occupied (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (r : Fin m) :
    freshSourceLinear r (framedPolynomial d m H)=
      framedPolynomial d m H-signedOccupiedSourceMatrix H r := by
  rw [freshSourceLinear_apply, signedOccupiedSourceMatrix_eq_quarter_rowNumber H hrow r]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
