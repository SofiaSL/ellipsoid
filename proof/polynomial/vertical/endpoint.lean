import graph.polynomial.vertical.column_bias_common
import proof.polynomial.vertical.column.hessian_energy
import graph.polynomial.vertical.centered_pair_energy
import graph.polynomial.vertical.masked_coefficient_bound
import proof.polynomial.vertical.coefficient_threshold
import graph.polynomial.vertical.radial_pin

/-!
# Endpoint

Calibrating the physical-column mask at polynomial degree
-/

/-! ## `masked_threshold` -/

section

/-! # Calibrating the physical-column mask at polynomial degree -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph PhysicalColumnLeverage ProperRecursion OriginalEstimatesProof RadialRowDecoupling
  VerticalLongFiniteCoefficients
theorem mask_multiplier_le_two {k N : ℕ} (hk : k≤ N) : |((1-sparseRootRate N)^k)⁻¹|≤2 := by
  let p := sparseRootRate N
  obtain ⟨hp,hu⟩ := sparseRootRate_bounds N
  have hNp : ((N:ℝ)+1)*p=1/2 := by dsimp [p,sparseRootRate];field_simp
  have hprod : (k:ℝ)*p≤1/2 := hNp ▸ mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show k≤ N+1 by omega) : (k:ℝ)≤(N:ℝ)+1) hp.le
  have hpow : 1/2≤(1-p)^k := by
    have h := one_add_mul_le_pow (a := -p) (by dsimp only [p];linarith only [hu]) k
    rw [←sub_eq_add_neg] at h
    linarith only [h,hprod]
  have hg : 0<(1-p)^k := pow_pos (by dsimp only [p];linarith only [hu]) _
  rw [abs_of_pos (inv_pos.mpr hg)]
  exact (inv_le_iff_one_le_mul₀ hg).mpr (by linarith only [hpow])

end EllipsoidFitting.Quantitative.polynomialWitness

end
