import window.critical_escape_head_budget
import window.critical_escape_paired_rows

/-! # Absolute fourth moments of whole localized deficit strata

The geometric bound on the effective incidences makes the sparse-volume
estimate apply to every live term at the given deficit. In particular,
the full sixth stratum has fourth moment at most `d^(-2/3)` throughout
the calibrated window, uniformly in the word length. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance HorizontalTasks
open private escape_length_decay from window.critical_escape_minimum_stratum

/-- The absolute Wick sum at one deficit with the realized group volume bounded by `N`. -/
noncomputable def volumeStratumFourth (z d m n N : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if everyGroupVolume N (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=z
    then |collisionFourthTerm d m C X| else 0

end EllipsoidFitting.Window.ProfileEscape
