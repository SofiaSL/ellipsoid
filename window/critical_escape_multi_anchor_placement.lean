import window.critical_escape_anchor_placement
import window.critical_escape_anchor_price

/-! # Profile prices for both exterior columns of each tail

A tail can have zero, one, or two prescribed columns of Fourier degree one.
Each removes one power of the word volume from its squared group price.
The sorted profile sum charges the remaining powers and sums over the
eighty-one possible multiplicity assignments. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalChainMoments HorizontalPins VerticalTailVariance
open private groupConstant placementConstant groupNumerator placement_of_volume_powers
  signed_volume_price_with_heads from window.critical_escape_sparse_volume

open private anchorKernel anchored_group_square nested_ite from window.critical_escape_anchor_placement

open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

/-- Uniform constant for the eighty-one possible exterior multiplicity assignments. -/
noncomputable def multiProfileConstant : ℝ := 81*recoveredProfileConstant^9*placementConstant

end EllipsoidFitting.Window.ProfileEscape
