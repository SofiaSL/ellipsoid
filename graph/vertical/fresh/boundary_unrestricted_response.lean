import graph.vertical.normal.vector_moment_tools
import graph.vertical.finite.forcing_eventual
import graph.vertical.finite.coefficient_initial
import graph.vertical.fresh.boundary
import graph.vertical.gaussian.pair_collision_probability
import graph.vertical.physical.pair_fiber_identity
import graph.vertical.angular.matrix_insertion
import graph.h2.centered_generated_label_equiv

/-!
# Boundary unrestricted response

This module collects the following parts, each in its own section:

- `boundary_source_gate`
- `boundary_weighted_source_gate`
- `boundary_root_weight`
- `boundary_unrestricted_algebra`
- `boundary_unrestricted_response`
-/

/-! ## `boundary_root_weight` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport HorizontalSourceMoments
  VerticalLongNormalOccupied VerticalRepeatedRowSplit
variable {d m : ℕ}

noncomputable def rootBoundaryWeight (d : ℕ) (depth : Option ℕ) (τ : FramedShape) : ℝ :=
  rootPairCoefficient (sourceShape depth τ) d

noncomputable def rootBoundaryWeightedSource (H : FramedCombination)
    (d : ℕ) (depth : Option ℕ) : FramedCombination :=
  weightedSourceCombination (rootBoundaryWeight d depth) H

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end

/-! ## `boundary_unrestricted_algebra` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion OriginalEstimatesProof HorizontalMPEvolution VerticalLongFiniteCoefficients
  VerticalLongNormalOccupied VerticalRepeatedRowSplit MPForcedRecurrence H2Covariance HorizontalSourceMoments
variable {d m : ℕ}

def boundarySourceDepth : ℕ → Option ℕ
  | 0 => none
  | n+1 => some n

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end
