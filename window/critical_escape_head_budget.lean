import window.critical_escape_sparse_volume
import window.critical_escape_localized_tail
import window.critical_recovered_edge
import window.critical_window_tasks

/-! # Localized fourth moments with the cubic cost of each head

For each bounded deficit, the one-letter moment in a source group pays for
up to three incidences. At the calibrated sample sizes the corresponding
fourth-trace estimate costs only a logarithmic factor beyond the power of
the remaining incidences. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance HorizontalTasks
open private eventually_power_cap from window.critical_profile_escape_rate

private theorem third_cost_nonneg (K : ℕ) : 0 ≤ thirdCostBound K := by
  unfold thirdCostBound
  have h := Real.log_nonneg (show 1 ≤ 12*(K:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) K])
  positivity

/-- The four cubic moments and the fixed profile constant fit in any
positive power of the dimension. -/
theorem eventually_cubic_cost_price {ε t : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (ht : 0 < t) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C*(1+thirdCostBound (degree ε d))^4 ≤ (d:ℝ)^t := by
  let u := t/9
  have hu' : 0 < u := by dsimp [u]; positivity
  have hg := ((tendsto_rpow_atTop hu').comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max C 2)
  filter_upwards [hg,thirdCostBound_eventually_le_rpow hε hu hu',eventually_ge_atTop (1:ℕ)] with d hg hm hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hc : C ≤ (d:ℝ)^u := (le_max_left ..).trans hg
  have hx : 2 ≤ (d:ℝ)^u := (le_max_right ..).trans hg
  have hM := third_cost_nonneg (degree ε d)
  have hsum : 1+thirdCostBound (degree ε d) ≤ (d:ℝ)^(u+u) := by
    rw [Real.rpow_add hd']
    nlinarith only [hm,hx,mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hd'.le u)]
  apply (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hsum 4) (by positivity) (by positivity)).trans_eq
  rw [←Real.rpow_mul_natCast hd'.le,←Real.rpow_add hd']
  congr 1
  dsimp only [u]; ring

private theorem tree_size_le_suffix_cap (ε : ℝ) (d S : ℕ) : S ≤ suffixVolumeCap ε d S := by
  have hh : (S:ℝ) ≤ 2*(2*(S:ℝ)+wordCostBudget ε d (levels ε d))+1 := by
    have h : 0 ≤ wordCostBudget ε d (levels ε d) := by unfold wordCostBudget; positivity [witnessCutoff_pos]
    linarith only [h,Nat.cast_nonneg (α:=ℝ) S]
  exact Nat.cast_le.mp (hh.trans (Nat.le_ceil _))

end EllipsoidFitting.Window.ProfileEscape
