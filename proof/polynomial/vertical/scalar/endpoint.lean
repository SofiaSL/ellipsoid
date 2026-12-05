import proof.polynomial.vertical.scalar.transport
import quantitative.polynomial
import proof.polynomial.vertical.initial_hilbert
import proof.polynomial.vertical.raw

/-! # The full direct scalar correction at polynomial degree -/

open Filter Topology Matrix Polynomial MeasureTheory Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  HorizontalSourceMoments VerticalLongNormalOccupied CompressedLiftGram ProjectedIdentityRotation
  VerticalLongFiniteCoefficients FreshBoundaryCovariance

local notation "Horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The fourth power of the rounded MP horizon costs at most any fixed positive
power of the dimension. -/
theorem horizon_fourth_rpow {t : ℝ} (ht : 0 < t) :
    ∀ᶠ d : ℕ in atTop, ((Horizon d : ℝ) + 2)^4 ≤ (d : ℝ)^t := by
  have he : 0 < t/4 := by positivity
  have hl := (isLittleO_log_rpow_atTop he).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have hx := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.bound (by norm_num : (0 : ℝ) < 1/2560), hx.eventually_ge_atTop 6,
    eventually_ge_atTop (1 : ℕ)] with d hl hx hd
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd)
  change ‖Real.log (d : ℝ)‖ ≤ (1/2560) * ‖(d : ℝ)^(t/4)‖ at hl
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _)] at hl
  change 6 ≤ (d : ℝ)^(t/4) at hx
  have hceil := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1280) hlog)
  have hT : (Horizon d : ℝ) + 2 ≤ (d : ℝ)^(t/4) := by dsimp only; linarith only [hl, hx, hceil]
  apply (pow_le_pow_left₀ (by positivity) hT 4).trans_eq
  rw [← Real.rpow_mul_natCast hd0.le]
  norm_num

end EllipsoidFitting.Quantitative.polynomialWitness
