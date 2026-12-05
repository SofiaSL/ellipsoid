import quantitative.polynomial
import graph.polynomial.random_collision_mean
import proof.endpoint
import proof.dual
import proof.seed.trace_bound
import proof.seed.middle
import graph.polynomial.horizontal.envelope
import graph.polynomial.spectral_escape
import model.invariance
import proof.polynomial.dual.objective

/-!
# Vertical

This module collects the following parts, each in its own section:

- `witness_bounds`: Gaussian estimates for the two polynomial-degree witnesses
- `vertical`: Reduction of the vertical correction to logarithmic path length
-/

/-! ## `witness_bounds` -/

section

/-! # Gaussian estimates for the two polynomial-degree witnesses -/

open Filter Topology Asymptotics MeasureTheory
namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
  EllipsoidFitting.Graph.OriginalEstimatesProof EllipsoidFitting.Graph.RemainingScaffold

namespace polynomialWitness

theorem tendsto_zero_of_inverse_dimension {f : ℕ → ENNReal}
    (h : ∀ᶠ d in atTop, f d ≤ ENNReal.ofReal (1/(d : ℝ))) : Tendsto f atTop (𝓝 0) := by
  have hlim : Tendsto (fun d : ℕ => 1/(d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ENNReal.tendsto_ofReal hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ht) (.of_forall fun _ => zero_le) h

end polynomialWitness
end EllipsoidFitting.Quantitative

end

/-! ## `vertical` -/

section

/-! # Reduction of the vertical correction to logarithmic path length -/

open Filter Topology Asymptotics MeasureTheory
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
  EllipsoidFitting.Graph.VerticalRawEvaluation EllipsoidFitting.Graph.VerticalTailVariance

/-- Raw Marchenko–Pastur approximation at the logarithmic path cutoff,
including the exact projection correction. -/
noncomputable def rawVerticalError {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  rawVerticalLeading v γ ⌈1280 * Real.log (d : ℝ)⌉₊ H + corrPrimal v γ (evaluateFramed v H)

end EllipsoidFitting.Quantitative.polynomialWitness

end
