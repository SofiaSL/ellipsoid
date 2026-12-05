import graph.offdiag.schur.random.centered_inverse_probability
import graph.offdiag.gram.unscaled_inverse_mean_bias
import graph.middle.tail_envelope
import graph.offdiag.gram.two.trace_inverse_covariance_bound

/-!
# Fixed

This module collects the following parts, each in its own section:

- `center_failure_union`
- `center_variance_failure`
- `center_inverse_probability`
-/

/-! ## `center_failure_union` -/

section

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne

/-- The exact random-center split costs only the scalar centering error. -/
theorem norm_schurPolynomialKernel_fixed_center_le_random
    {d m : ℕ} (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ) (p : ℝ[X]) (β : ℝ) :
    ‖traceFreeDiagonalSchurPolynomialKernel v p-β • diagonalCoordinateProjector d‖  ≤ 
      ‖schurRandomCenteredKernel v p‖+|schurRandomTraceCenter v p-β| := by
  rw [traceFreeDiagonalSchurPolynomialKernel_centered_split]
  calc
    _  ≤  ‖schurRandomCenteredKernel v p‖+
        ‖(schurRandomTraceCenter v p-β) • diagonalCoordinateProjector d‖ := norm_add_le _ _
    _ = ‖schurRandomCenteredKernel v p‖+
        |schurRandomTraceCenter v p-β| *‖diagonalCoordinateProjector d‖ := by
      rw [norm_smul,Real.norm_eq_abs]
    _  ≤  _ := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (diagonalCoordinateProjector_norm_le_one hd)
        (abs_nonneg _)).trans_eq (mul_one _))

/-- These are the literal failure events for the same original polynomial
and random center; no independence is needed. -/
theorem schurPolynomialKernel_fixed_center_failure_subset
    {d m : ℕ} (hd : d  ≠  0) (p : ℝ[X]) (β R S : ℝ) :
    {v : Fin m  →  Fin d  →  ℝ |
      R+S < ‖traceFreeDiagonalSchurPolynomialKernel v p-β • diagonalCoordinateProjector d‖} ⊆
      {v | R < ‖schurRandomCenteredKernel v p‖} ∪
        {v | S < |schurRandomTraceCenter v p-β|} := by
  intro v hv
  by_cases hR : R < ‖schurRandomCenteredKernel v p‖
  · exact Or.inl hR
  · by_cases hS : S < |schurRandomTraceCenter v p-β|
    · exact Or.inr hS
    · have hb := norm_schurPolynomialKernel_fixed_center_le_random hd v p β
      have hsum := add_le_add (le_of_not_gt hR) (le_of_not_gt hS)
      exact False.elim (not_lt_of_ge (hb.trans hsum) hv)

theorem schurPolynomialKernel_fixed_center_failure_measure_le
    {d m : ℕ} (hd : d  ≠  0) (p : ℝ[X]) (β R S : ℝ)
    (μ : Measure (Fin m  →  Fin d  →  ℝ)) :
    μ {v | R+S < ‖traceFreeDiagonalSchurPolynomialKernel v p-β • diagonalCoordinateProjector d‖}  ≤ 
      μ {v | R < ‖schurRandomCenteredKernel v p‖}+
        μ {v | S < |schurRandomTraceCenter v p-β|} :=
  (measure_mono (schurPolynomialKernel_fixed_center_failure_subset hd p β R S)).trans
    (measure_union_le _ _)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `center_inverse_probability` -/

section

open Filter Matrix MeasureTheory Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne OriginalEstimatesProof Quantitative MPInverse
open TwoTraceLeading.FlatTwoPath.CleanNumeric

noncomputable def schurFixedInverseScalarRadius : ℝ :=
  8*nativeInverseTraceVarianceConstant+1

theorem schurFixedInverseScalarRadius_pos : 0 < schurFixedInverseScalarRadius := by
  have hc := nativeInverseTraceVarianceConstant_pos
  unfold schurFixedInverseScalarRadius
  linarith

end EllipsoidFitting.Graph.CompressedLiftGram

end
