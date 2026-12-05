import graph.offdiag.schur.whole.inverse_strip_bound
import graph.finite.paired

/-!
# Cross clean inverse

This module collects the following parts, each in its own section:

- `cross_clean_inverse_response`
- `cross_clean_inverse_box`
-/

/-! ## `cross_clean_inverse_response` -/

section

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

noncomputable def gramPhysicalInverseStripResponse
    (d m : ℕ) (γ : ℝ) (N c b s t : ℕ) : ℝ :=
  (Real.sqrt (gramFiniteFeatureScale d*γ))^(c+b)*
    mpSeriesRootFunctional (mpInversePolynomial γ N)
      (gramActualLocalStripWeightSeries d m γ c b s t)

end EllipsoidFitting.Graph.CompressedLiftGram

end
