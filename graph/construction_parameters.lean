import linalg.operators
import graph.vertical.raw_evaluation
import graph.sharpened_truncation
import quantitative.variance_chebyshev

/-!
# Parameters of the construction

The trace order of the construction, the space of horizontal inputs of the vertical estimate, the
raw vertex budget and the horizontal part of the refutation witness.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Asymptotics Polynomial
open scoped NNReal ENNReal
open EllipsoidFitting.Quantitative EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
  EllipsoidFitting.Graph.VerticalRawEvaluation

namespace EllipsoidFitting

/-! ## The construction

Both witnesses apply one polynomial activation of degree `12K + 2` to a size-truncated
graph-matrix expansion, at two calibrated integer sample sizes; every other `m` follows by
monotonicity in `m`.
-/

/-- The trace order `q(d) = 4 ⌈2 log d / τ(d)⌉` at which the graph moment estimates are assumed,
where `τ(d) = degreeAdjustedMargin ε d` is the spectral margin of the construction.

Component: Trace order and norm transfer. -/
noncomputable def sharpenedTraceOrder (ε : ℝ) (d : ℕ) : ℕ :=
  4 * degreeAdjustedOrder 1 ε d

/-! ## Inputs of the graph estimates -/

/-- The span of the complete proper horizontal operations of arity at least two: the inputs of the
original vertical estimate. -/
noncomputable def horizontalSpace : Submodule ℝ FramedCombination :=
  Submodule.span ℝ {H | ∃ (f : DerivationTree →₀ ℝ) (j : ℕ),
    (∀ t ∈ f.support, Cactus.Proper t) ∧ 2 ≤ j ∧ H = properHorizontalChain f j}

/-- The vertex budget of the raw vertical and seed records at Marchenko–Pastur level `N`. -/
def rawVertexBudget (N Dv : ℕ) : ℕ := Dv + 3 * N + 7

/-- The Chebyshev part of the refutation witness: the horizontal assembly of the size-truncated
dual expansion. -/
noncomputable def dualHorizontalMatrix {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b bDual : ℕ → ℝ) (L D S : ℕ) : Mat d :=
  evaluateFramed v (properHorizontalPolynomial b D (retained bDual L D S))

end EllipsoidFitting
