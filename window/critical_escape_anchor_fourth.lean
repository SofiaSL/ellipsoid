import window.critical_escape_join_table
import window.critical_escape_anchor_placement
import window.critical_escape_paid_strata

/-! # Absolute physical fourth moments with exterior tail pins

A cover by sorted profiles carrying actual exterior columns bounds the
entire native Wick stratum at a fixed deficit. Paying for the head moments
and these tail pins leaves at most `6z+10` effective incidences. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance
open private word_deficit_le_native from window.critical_escape_marked_cover
open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

private theorem volume_fourth_divide_dimension {z d : ℕ} (hz : 2 ≤ z) (hd : 0 < d)
    {X B : ℝ} (h : (d:ℝ)^(z+3)*X ≤ (d:ℝ)^4*B) :
    X ≤ B/(d:ℝ)^(z-1) := by
  apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hd) _)).mpr
  apply le_of_mul_le_mul_left (a:=(d:ℝ)^4) _ (pow_pos (Nat.cast_pos.mpr hd) _)
  exact (show (d:ℝ)^4*(X*(d:ℝ)^(z-1))=(d:ℝ)^(z+3)*X by
    rw [show z+3=4+(z-1) by omega, pow_add]; ring).trans_le h

end EllipsoidFitting.Window.ProfileEscape
