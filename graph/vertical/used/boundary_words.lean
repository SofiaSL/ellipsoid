import graph.vertical.row.creation_hilbert_moment
import graph.vertical.row.number
import graph.vertical.fresh.boundary
import graph.vertical.normal.occupied
import graph.vertical.finite.forcing_eventual
import graph.vertical.used.boundary
import graph.vertical.normal.vector_moment_tools
import graph.vertical.fresh.boundary_unrestricted_response
import graph.vertical.signed_normal_occupied_high_moment

/-!
# Boundary words

This module collects the following part in its own section:

- `boundary_weighted_slice`
-/

/-! ## `boundary_weighted_slice` -/

section

open Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion HorizontalSourceMoments HomogeneousSourceSlices

theorem weightedSourceCombination_apply (w : FramedShape → ℝ)
    (H : FramedCombination) (τ : FramedShape) :
    weightedSourceCombination w H τ=w τ*H τ :=by
  classical
  by_cases h : H τ=0 <;>
    simp [weightedSourceCombination,Finset.sum_apply',Finsupp.single_apply,
      Finsupp.mem_support_iff,h]

theorem weightedSourceCombination_compose (w z : FramedShape → ℝ)
    (H : FramedCombination) :
    weightedSourceCombination w (weightedSourceCombination z H)=
      weightedSourceCombination (fun τ=>w τ*z τ) H :=by
  ext τ
  simp only [weightedSourceCombination_apply]
  ring

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end
