import window.critical_escape_uncentered_edge
import window.critical_window_tasks

/-! # Collision energies on the calibrated Gram horizon

The fourth trace of each cost-localized collision controls its squared Frobenius
norm, with a square root of the dimension loss. The cost truncation errors use
one common event for every location in the horizontal Gram test. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  HorizontalTasks CriticalGram Quantitative.polynomialWitness
open private initial_volume_of_cutoff from window.critical_escape_uncentered_edge
open private suffix_fourth_le_bounded_add_volume from window.critical_escape_localized_tail
open private suffix_low_le_volume_strata from window.critical_escape_anchored_edge
open private young_pair from window.critical_horizontal_pair
open private energy_three backtrack_budget from window.critical_window_tasks

/-- A fourth trace estimate gives an energy estimate through the ambient dimension
and a free scalar. Both integrals are against the original Gaussian law. -/
private theorem energy_from_fourth {d m : ℕ} (A : (Fin m → Fin d → ℝ) → Mat d)
    (hA : ∀ i j, IsPolyFn (fun v => A v i j)) {T : ℝ} (r : ℝ)
    (hT : (∫ v, (((A v)*(A v).transpose)^2).trace ∂gaussianSample d m) ≤ T) :
    2*r*(∫ v, frobInner (A v) (A v) ∂gaussianSample d m) ≤ r^2*d+T := by
  have hI := EllipsoidFitting.Graph.DerivativeFourier.Secondary.integrable_frob hA
  have hJ : Integrable (fun v => (((A v)*(A v).transpose)^2).trace) (gaussianSample d m) := by
    apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ fun k _ => (hA i k).mul (hA j k)
  have hpoint v : 2*r*frobInner (A v) (A v) ≤ r^2*d+(((A v)*(A v).transpose)^2).trace := by
    let B := (A v)*(A v).transpose
    have hs : B.transpose = B := by simp [B]
    have htr : B.trace = frobInner (A v) (A v) := Matrix.trace_mul_comm _ _
    have h := young_pair r (1:Mat d) B
    rw [frobInner_one_one,frobInner_one_left,htr,abs_of_nonneg (frobInner_self_nonneg _)] at h
    simpa only [frobInner,hs,pow_two,B] using h
  have hi := integral_mono (hI.const_mul (2*r)) ((integrable_const _).add hJ) hpoint
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) hJ,
    integral_const,probReal_univ,one_smul] at hi
  exact hi.trans (add_le_add_right hT _)

private theorem gram_levels_lt (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, 2*(12*degree ε d+2) < levels ε d := by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with d hlog hd
  have hl : 1 ≤ Real.log ((d:ℝ)+1) :=
    hlog.trans (Real.log_le_log (by exact_mod_cast hd) (by linarith))
  let D := 12*degree ε d+2
  have hD : 0 < D := by dsimp [D]; omega
  have hs : D < ⌈8*(12*(degree ε d:ℝ)+2)*Real.log ((d:ℝ)+1)⌉₊ := by
    apply Nat.cast_lt (α:=ℝ).mp
    apply lt_of_lt_of_le _ (Nat.le_ceil _)
    dsimp only [D]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 8*(12*(degree ε d:ℝ)+2) by positivity),
      Nat.cast_nonneg (α:=ℝ) (degree ε d)]
  change 2*D < D + _
  omega

end EllipsoidFitting.Window.ProfileEscape
