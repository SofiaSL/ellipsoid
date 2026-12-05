import quantitative.quadratic_parameters

/-!
# Polynomial

Scalar witness calibration for a polynomial threshold window
-/

/-! ## `polynomial_parameters` -/

section

/-! # Scalar witness calibration for a polynomial threshold window

At degree schedule `⌈1024·d^(1/201)⌉`, the inverse-cubic activation gap gives relative
slack of order `d^(-1/67)`. These statements construct the sample sizes and
scalar witness parameters for the primal and dual graph estimates.
-/

open Filter Topology Asymptotics
namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph.ProperRecursion

/-- The constant of the activation gap: the witness width is `4` times this, and the half-width
is this times `K⁻³ d²`. -/
noncomputable def activationWindowConstant : ℝ := 1074135081 / 8

end EllipsoidFitting.Quantitative

end
