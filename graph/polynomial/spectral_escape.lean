import quantitative.escape_length
import quantitative.polynomial
import graph.polynomial.horizon
import quantitative.witness_calibration
import graph.polynomial.terminal_chain
import graph.norm.correction
import graph.offdiag.lift

/-!
# Spectral escape

This module collects the following parts, each in its own section:

- `escape_length`: Length of the exterior Chebyshev detector
- `horizon_limits`: Collision accuracy on the inverse-cubic activation scale
-/

/-! ## `escape_length` -/

section

/-! # Length of the exterior Chebyshev detector

At degree `D = 12 K + 2`, a factor `1 + 1/(2D)` exceeds dimension after
order `D log d` steps. The same length contains all activation modes.
-/

open Filter
namespace EllipsoidFitting.Quantitative

/-- Explicit upper bound for the terminal degree, including integer rounding. -/
theorem polynomialEscapeLength_le (K : ℕ → ℕ) (d : ℕ) :
    (polynomialEscapeLength K d : ℝ) ≤
      (12*(K d:ℝ)+2)*(2+8*Real.log ((d:ℝ)+1)) := by
  have hl : 0 ≤ Real.log ((d:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  have hc := (Nat.ceil_lt_add_one (show 0 ≤ 8*(12*(K d:ℝ)+2)*Real.log ((d:ℝ)+1) by positivity)).le
  dsimp only [polynomialEscapeLength]
  push_cast
  nlinarith only [hc, Nat.cast_nonneg (α:=ℝ) (K d)]

/-- The multiplicative escape exceeds dimension at the terminal mode. -/
theorem polynomialEscapeLength_growth (K : ℕ → ℕ) : ∀ᶠ d : ℕ in atTop,
    (d:ℝ) < (1+1/(2*(12*(K d:ℝ)+2)))^(polynomialEscapeLength K d) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  let D := 12*(K d:ℝ)+2
  let a := 1/(2*D)
  let L := polynomialEscapeLength K d
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) (K d)]
  have hDp : 0 < D := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; rw [div_le_one (by positivity)]; linarith
  have hb : 0 < 1+a := by linarith
  have hlog : a/2 ≤ Real.log (1+a) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at h
    have he : 1 - (1+a)⁻¹ = a/(1+a) := by field_simp; ring
    have hr : a/2 ≤ a/(1+a) := div_le_div_of_nonneg_left ha.le hb (by linarith)
    linarith only [h, hr, he]
  have hL : 8*D*Real.log ((d:ℝ)+1) ≤ (L:ℝ) := by
    change _ ≤ ((12*K d+2+⌈8*D*Real.log ((d:ℝ)+1)⌉₊ : ℕ) : ℝ)
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) (12*K d+2)])
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl := Real.strictMonoOn_log (Set.mem_Ioi.mpr hdp)
    (Set.mem_Ioi.mpr (by linarith : 0 < (d:ℝ)+1)) (by linarith : (d:ℝ) < (d:ℝ)+1)
  have hp : Real.log (d:ℝ) < Real.log (1+a)*(L:ℝ) := by
    calc
      _ < Real.log ((d:ℝ)+1) := hl
      _ ≤ 2*Real.log ((d:ℝ)+1) := by
        linarith only [Real.log_nonneg (by linarith : 1 ≤ (d:ℝ)+1)]
      _ = (a/2)*(8*D*Real.log ((d:ℝ)+1)) := by dsimp [a]; field_simp; ring
      _ ≤ _ := mul_le_mul hlog hL
        (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) (by linarith)
  change (d:ℝ) < (1+a)^L
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb, ← Real.exp_log hdp]
  exact Real.exp_lt_exp.mpr hp

end EllipsoidFitting.Quantitative

end

/-! ## `horizon_limits` -/

section

/-! # Collision accuracy on the inverse-cubic activation scale

At collision radius `K⁻⁵`, the linear propagation bound has order `K⁻⁴`.
The conclusion holds for any degree schedule tending to infinity. -/

open Filter Topology Asymptotics Matrix MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative OriginalEstimatesProof

/-- Uniform operator-norm accuracy requested of the compensated collisions. -/
noncomputable def polynomialCollisionRadius (K : ℕ → ℕ) (d : ℕ) : ℝ := (K d : ℝ)^(-(5:ℝ))

end EllipsoidFitting.Graph.ProperRecursion

end
