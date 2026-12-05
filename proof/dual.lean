import proof.common
import proof.ridge.row_moments
import proof.matrix_fourth_variance
import proof.bounded_product_integration
import proof.ridge.regularity
import quantitative.scalars
import proof.seed.middle
import graph.sharpened_truncation
import graph.unrestricted_wick_pairing_count
import quantitative.witness_geometry
import proof.mixed_seed
import graph.horizontal.scaling
import graph.offdiag.graph_terminal_decay
import graph.vertical.mp_collision_recurrence
import graph.very_long_seed_tail
import graph.vertical.limits
import quantitative.rounding_asymptotics
import graph.seed.leaf_bridge
import graph.projected.identity_source_feedback_probability
import graph.wishart.projected_identity_event
import linalg.duality

/-!
# Remaining dual-side estimates

This file separates the negative-side input from the three MP comparison
obligations.

The scalar trace of `calR` is derived from the seed estimate below. The genuine
new operator-gap problem is the FULL matrix `traceFreeIdentity`, not its
coordinate diagonal. The existing rotation-invariant diagonal moments and an
O(1) Frobenius bound permit a rank-one spectral spike, so neither may be used
as a substitute for a shrinking operator-norm estimate.

All dual-side leaves in this module are proved. The graph estimate and rate
records remain parameters.
-/

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold
open Quantitative ProperRecursion VerticalRawEvaluation
open ProjectedIdentityRotation

variable {ε : ℝ} {slack margin : ℕ → ℝ}

noncomputable def calibratedDualHorizontal (P : CalibratedWitness ε slack margin) (d : ℕ)
    (v : Fin (P.samplePlus d) → Fin d → ℝ) : Mat d :=
  dualHorizontalMatrix v (P.coefficients d) (P.dualCoefficients d)
    (P.degree d) (P.arity d) (P.size d)

noncomputable def calibratedDualZ (P : CalibratedWitness ε slack margin) (d : ℕ)
    (v : Fin (P.samplePlus d) → Fin d → ℝ) : Mat d :=
  dualZ v (P.aspectPlus d) (P.constant d) (calibratedDualHorizontal P d v)

end EllipsoidFitting.Graph.RemainingScaffold
