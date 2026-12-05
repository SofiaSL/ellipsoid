import graph.original.estimates
import graph.semicircle.recurrence

/-! # Polynomial propagation of the actual activation's horizontal collision errors

The nonlinear Chebyshev coefficients have weighted squared mass at most 16. On a
thin spectral edge, their weighted sum of the exact collision convolutions costs
a factor linear in the activation degree, using its inverse-cube approximation
error to the ReLU.
-/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative OriginalEstimatesProof

private theorem sum_nonlinear_modes (N : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 + N) => 2 ≤ j.val), g j.val =
      ∑ i ∈ Finset.range N, g (i + 2) := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if 2 ≤ j then g j else 0),
    Finset.sum_range_add]
  simp [Finset.sum_range_succ, Nat.add_comm 2]

/-- The degree-weighted energy of the actual nonlinear coefficients, for any finite cutoff. -/
theorem activation_nonlinear_energy (K N : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 + N) => 2 ≤ j.val),
      (j.val : ℝ)^2 * (activationCoefficients K j.val)^2 ≤ 16 := by
  rw [sum_nonlinear_modes N (fun j => (j : ℝ)^2 * (activationCoefficients K j)^2)]
  have h := positiveLocalizedOffspringCoefficients_quadratic_bound K N
  simpa [positiveLocalizedOffspringCoefficients_nonlinear, activationCoefficients,
    Nat.cast_add] using h

private theorem relu_nonlinear_weighted_abs {j : ℕ} (hj : 2 ≤ j) :
    (j : ℝ)^2 * |chebCoeff outerF j| ≤ 8 := by
  let k := (j-2)/2
  have h : j = 2*k+2 ∨ j = 2*k+3 := by dsimp [k]; omega
  rcases h with h | h
  · rw [h, chebCoeff_outerF_even, abs_div, abs_mul, abs_pow]
    rw [abs_of_pos (show 0 < Real.pi * (2 * (k : ℝ)+1) * (2*k+5) by positivity)]
    norm_num only [abs_neg, abs_one, one_pow, one_mul, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hk := Nat.cast_nonneg (α := ℝ) k
    have hpi := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_gt_three)
      (show 0 ≤ (2*(k:ℝ)+1)*(2*k+5) by positivity)
    nlinarith [sq_nonneg (k:ℝ)]
  · rw [h, chebCoeff_outerF_odd, abs_zero, mul_zero]
    norm_num

/-- The finite coefficient error from the limiting ReLU has absolute mass at
most `90000 / (2 K + 1)`. Bessel uses its actual squared approximation error. -/
private theorem activation_relu_l1_error (K : ℕ)
    (J : Finset (Fin (12*K+2+1))) (hJ : ∀ j ∈ J, 2 ≤ j.val) :
    (∑ j ∈ J, |activationCoefficients K j.val - chebCoeff outerF j.val|) *
      (2*(K : ℝ)+1) ≤ 90000 := by
  let p := positiveLocalizedActivation K
  let t := 2*(K:ℝ)+1
  let err := fun j : Fin (12*K+2+1) => activationCoefficients K j.val - chebCoeff outerF j.val
  have ht : 0 < t := by dsimp [t]; positivity
  have hF := continuous_outerF
  have hb := sum_chebCoeff_sq_le_integral_sq (f := fun x => p.eval x - outerF x)
    (by fun_prop) (J.image Fin.val)
  rw [Finset.sum_image (fun _ _ _ _ he => Fin.ext he)] at hb
  have hsub (j : Fin (12*K+2+1)) (hj : j ∈ J) :
      chebCoeff (fun x => p.eval x - outerF x) j.val = err j := by
    have hne : j.val ≠ 1 := by have := hJ j hj; omega
    simp only [err, activationCoefficients, ite_eq_right hne, chebCoeff, sub_mul]
    exact integral_sub
      (integrable_mul_semicircleDensity (g := fun x => p.eval x * (Chebyshev.U ℝ j.val).eval (x/2))
        (by fun_prop))
      (integrable_mul_semicircleDensity (g := fun x => outerF x * (Chebyshev.U ℝ j.val).eval (x/2))
        (by fun_prop))
  have hsum : ∑ j ∈ J, (err j)^2 ≤ (4 * 16386 ^ 2 + 8 * 16386 + 9) / t^3 := by
    calc
      _ = ∑ j ∈ J, (chebCoeff (fun x => p.eval x - outerF x) j.val)^2 :=
        Finset.sum_congr rfl (fun j hj => by rw [hsub j hj])
      _ ≤ _ := hb.trans (positiveLocalizedActivation_squaredError_le K)
  have hcount : (J.card : ℝ) ≤ 6*t := by
    have h := (Nat.cast_le.mpr (Finset.card_le_univ J) :
      (J.card : ℝ) ≤ Fintype.card (Fin (12*K+2+1)))
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    dsimp [t]; linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq J (fun j => |err j|) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sq_abs, Finset.sum_const, nsmul_eq_mul] at hcs
  have hbound := hcs.trans (mul_le_mul hsum hcount (Nat.cast_nonneg _) (by positivity))
  change (∑ j ∈ J, |err j|)*t ≤ 90000
  have hsquare : ((∑ j ∈ J, |err j|)*t)^2 ≤ 90000^2 := by
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_right hbound (sq_nonneg t)).trans
    field_simp
    nlinarith only [pow_pos ht 3]
  nlinarith only [hsquare, sq_nonneg ((∑ j ∈ J, |err j|)*t-90000)]

end EllipsoidFitting.Graph.ProperRecursion
