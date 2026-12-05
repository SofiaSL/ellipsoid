import quantitative.variance_chebyshev
import graph.first.exit
import linalg.psd
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
import quantitative.calibration

/-!
# Coefficient bounds

Coefficient bounds for the concrete size-truncated proper expansion
-/

/-! ## `coefficient_bounds` -/

section

/-!
# Coefficient bounds for the concrete size-truncated proper expansion

Uniformly bounded activation coefficients give an exponential bound in total
decorated size for each signed derivation coefficient. The degree-independent
tree count then bounds the absolute coefficient sum of
any signed tree vector at a size cap `U` by `(2 U + 1) * 80^U`, and
`3 (2 S + 1) 80^S ≤ exp(85 (S + 1))`.

The actual nonlinear coefficients `activationCoefficients` of the positive localized
activation are defined in `quantitative/localized_positive.lean` and bounded by
five in `quantitative/calibration.lean`.
-/

namespace EllipsoidFitting.Graph

open Quantitative
open scoped Classical BigOperators

namespace ProperRecursion

/-- The zero linear coefficient excludes unary terminal attachments from
every nonzero derivation of the signed recursion. -/
theorem fullCoefficient_nonzero_proper (b : ℕ → ℝ) (L D : ℕ) (hb : b 1 = 0)
    (t : DerivationTree) (ht : fullCoefficient b L D t ≠ 0) : Cactus.Proper t := by
  match t with
  | .node l ts =>
    have hroot : l ≤ L ∧ ts.length ≤ D := by
      by_contra hn
      exact ht (by simp [fullCoefficient, hn])
    have hp : (ts.map (fullCoefficient b L D)).prod ≠ 0 := by
      intro hz
      exact ht (by simp [fullCoefficient, hroot, hz])
    apply Cactus.Proper.node_iff.mpr
    constructor
    · intro hlen
      exact ht (by simp [fullCoefficient, hroot, hlen, hb])
    · intro u hu
      apply fullCoefficient_nonzero_proper b L D hb u
      intro hz
      exact hp (List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨u, hu, hz⟩))
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

end ProperRecursion
end EllipsoidFitting.Graph

end
