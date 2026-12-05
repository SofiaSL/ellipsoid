import proof.polynomial.vertical
import graph.polynomial.terminal_chain
import graph.vertical.offdiag.witness
import graph.vertical.finite.forcing
import graph.wishart.projected_identity_event

/-!
# Trace

Removing the inverse approximation from the polynomial vertical estimate
-/

/-! ## `inverse` -/

section

/-! # Removing the inverse approximation from the polynomial vertical estimate

The second moment of each nonlinear horizontal mode controls the size of the
actual signed source. At logarithmic path depth, this pays for the compressed
inverse and the three terminal modes on the same sample. -/

open Filter Topology MeasureTheory Asymptotics Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram VerticalRawEvaluation MPInverse

local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The source-dependent collision response including the projected diagonal. -/
noncomputable def verticalSignedCollisionError {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  horizontalRawMPError H v γ (T d) -
    (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H))

end EllipsoidFitting.Quantitative.polynomialWitness

end
