import graph.vertical.failure
import graph.unrestricted_wick_pairing_count

/-! # Vanishing padded-path tails and proper vertical errors

Polynomial degree factors do not spoil geometric MP decay. The actual two
finite graph tails therefore have norm radius smaller than the sharpened
slack. Finite failure transfer then converts the original raw seed and
vertical estimates into the proper cutoff estimates.
-/

open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Quantitative

/-- Bounded conversion factors in the primal or dual correction preserve a
radius negligible relative to the final slack. -/
theorem bounded_mul_isLittleO (slack : ℕ → ℝ) {c e : ℕ → ℝ} {B : ℝ}
    (hc : ∀ᶠ d in atTop, |c d| ≤ B) (he : e =o[atTop] slack) :
    (fun d => c d * e d) =o[atTop] slack := by
  have hbound : (fun d => c d * e d) =O[atTop] e := by
    apply IsBigO.of_bound B
    filter_upwards [hc] with d hd
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  exact hbound.trans_isLittleO he

/-- The finite union bound needs no independence hypothesis. -/
theorem failure_tendsto_zero_of_le_add {F G H : ℕ → ENNReal}
    (hG : Tendsto G atTop (𝓝 0)) (hH : Tendsto H atTop (𝓝 0))
    (hF : ∀ᶠ d in atTop, F d ≤ G d + H d) : Tendsto F atTop (𝓝 0) := by
  have hs : Tendsto (fun d => G d + H d) atTop (𝓝 0) := by simpa using hG.add hH
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall (fun _ => zero_le)) hF

end EllipsoidFitting.Quantitative

namespace EllipsoidFitting.Graph.VerticalTailVariance
open Quantitative ProperRecursion

/-- The actual primal correction radius is negligible once the two primitive
proper radii are, using only the uniform activation coefficient bound. -/
theorem primalStepRadius_isLittleO (slack : ℕ → ℝ) {b : ℕ → ℕ → ℝ}
    {eSeed eVertical : ℕ → ℝ} (hb : ∀ᶠ d in atTop, |b d 0| ≤ 5)
    (hseed : eSeed =o[atTop] slack) (hvertical : eVertical =o[atTop] slack) :
    (fun d => |b d 0| * eSeed d + eVertical d) =o[atTop] slack :=
  (bounded_mul_isLittleO slack (by simpa only [abs_abs] using hb) hseed).add hvertical

/-- Both scalar conversion factors in the dual correction are uniformly
bounded on the admissible aspect-ratio interval. -/
theorem dualStepRadius_isLittleO (slack : ℕ → ℝ) {C c γ eSeed eVertical : ℕ → ℝ}
    (hc : ∀ᶠ d in atTop, |C d * c d| ≤ 5)
    (hρ : ∀ᶠ d in atTop, |dualRatio (γ d)| ≤ 1)
    (hseed : eSeed =o[atTop] slack) (hvertical : eVertical =o[atTop] slack) :
    (fun d => |C d * c d| * eSeed d + |dualRatio (γ d)| * eVertical d)
      =o[atTop] slack :=
  (bounded_mul_isLittleO slack (by simpa only [abs_abs] using hc) hseed).add
    (bounded_mul_isLittleO slack (by simpa only [abs_abs] using hρ) hvertical)

/-- Probability transfer to the actual dual step error, with its exact
constant and positive-arity conversion identities explicit. -/
theorem dualStepError_failure_tendsto_zero (m L D S : ℕ → ℕ) (γ C c eSeed eVertical : ℕ → ℝ)
    (b bDual : ℕ → ℕ → ℝ)
    (hgood : ∀ᶠ d in atTop, γ d ≠ 0 ∧ γ d ≠ 1 ∧ bDual d 1 = 0 ∧
      bDual d 0 = C d * c d ∧ ∀ j, 2 ≤ j → bDual d j = dualRatio (γ d) * b d j)
    (hseed : Tendsto (fun d => gaussianSample d (m d)
      {v | ¬ QFBound (seedError v (L d)) (eSeed d)}) atTop (𝓝 0))
    (hvertical : Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
      (verticalError v (γ d) (L d)
        (properHorizontalPolynomial (b d) (D d) (retained (bDual d) (L d) (D d) (S d))))
      (eVertical d)}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
      (dualStepError v (γ d) (C d) (c d)
        (evaluateFramed v (properHorizontalPolynomial (b d) (D d)
          (retained (bDual d) (L d) (D d) (S d))))
        (bDual d) (L d) (D d) (S d))
      (|C d * c d| * eSeed d + |dualRatio (γ d)| * eVertical d)}) atTop (𝓝 0) := by
  apply failure_tendsto_zero_of_le_add hseed hvertical
  filter_upwards [hgood] with d hd
  exact dualStepError_failure_le hd.1 hd.2.1 (C d) (c d) (b d) (bDual d) hd.2.2.1
    hd.2.2.2.1 hd.2.2.2.2 (L d) (D d) (S d) (eSeed d) (eVertical d)

end EllipsoidFitting.Graph.VerticalTailVariance
