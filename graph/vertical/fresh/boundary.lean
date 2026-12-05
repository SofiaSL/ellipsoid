import graph.fresh_boundary_pair_contractions
import graph.h2.covariance
import graph.middle.tail_envelope
import graph.vertical.gaussian.pair_collision_probability
import Mathlib.Analysis.Matrix.Order
import graph.vertical.gaussian.pair_polynomial_integrability
import graph.vertical.finite.forcing

/-!
# Boundary

This module collects the following parts, each in its own section:

- `boundary_covariance`
- `boundary_entry_moment`
- `boundary_forcing`
-/

/-! ## `boundary_forcing` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion VerticalRepeatedRowSplit VerticalLongFiniteCoefficients
  HorizontalMPEvolution MPForcedRecurrence FreshBoundaryPairContractions
variable {d m : ℕ}

noncomputable def boundaryInitialOf (H : FramedCombination) (B : FramedShape → Mat d) : Mat d :=
  -(∑τ ∈ H.support, H τ • B τ)

noncomputable def boundaryForcingOf (H : FramedCombination) (B : FramedShape → Mat d) : ℕ → Mat d
  | 0 => -(∑τ ∈ H.support, H τ • (rootPairCoefficient τ d • B τ+B τ.wrap))
  | r+1 => -(∑τ ∈ H.support, H τ •
      (rootPairCoefficient (FramedShape.stem r τ.wrap) d • B (FramedShape.stem r τ.wrap)+
        B (FramedShape.stem r τ.wrap).wrap))

noncomputable def boundaryPairInitial (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Mat d :=
  boundaryInitialOf H (fun τ => boundaryPairRemainder τ v)

noncomputable def boundaryPairForcing (H : FramedCombination) (v : Fin m → Fin d → ℝ) : ℕ → Mat d :=
  boundaryForcingOf H (fun τ => boundaryPairRemainder τ v)

noncomputable def boundaryPairRawResponse (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (gamma : ℝ) (N : ℕ) : Mat d :=
  rawPrimitiveConvolution v gamma (forcingPrimitive (boundaryPairInitial H v) (boundaryPairForcing H v)) N

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end
