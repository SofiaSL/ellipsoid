import graph.polynomial.vertical.column
import proof.polynomial.vertical.deleted.measurement
import proof.polynomial.vertical.recurrent.raw
import proof.polynomial.vertical.column.response
import graph.polynomial.vertical.column_bias_opening

/-!
# Source difference

This module collects the following parts, each in its own section:

- `update_probability`: Uniform probability bounds for restoring each inverse Gram column
- `source_restoration`: Source-only restoration in the physical Schur diagonal
-/

/-! ## `update_probability` -/

section

/-! # Uniform probability bounds for restoring each inverse Gram column -/

open Matrix Filter Topology MeasureTheory Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram
  PolynomialDiagonal PhysicalColumnLeverage RadialGaussianStein MPInverse

noncomputable def columnCubicCut (d : ℕ) : ℝ := (d:ℝ)^(-(3/8):ℝ)

private theorem row_energy_of_op {m : ℕ} (A : Mat m) (hb : ‖A‖≤200) : rowEnergiesWithin A 40000 := by
  intro r
  let e : Fin m → ℝ := Pi.single r 1
  have h := rectangular_mulVec_energy_le_l2_opNorm Aᵀ e
  have he : e ⬝ᵥ e=1 := by simp [e,dotProduct,Pi.single_apply]
  have hv : Aᵀ *ᵥ e=A r := by ext j;simp [e]
  rw [hv,he,realMatrix_l2_opNorm_transpose,mul_one] at h
  simp only [dotProduct,←sq] at h
  exact h.trans ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by norm_num))

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `source_restoration` -/

section

/-! # Source-only restoration in the physical Schur diagonal -/

open Matrix Filter Topology MeasureTheory Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram
  PolynomialDiagonal PhysicalColumnLeverage RadialGaussianStein MPInverse
variable {d m : ℕ}

theorem squareColumn_norm (hd : 1≤ d) (hm : m≤ d^2) (v : Fin m → Fin d → ℝ)
    (hr : ∀r,sqRadius (v r)≤2) (i : Fin d) :
    euclidean (centeredColumnSquare d (fun r => v r i))≤2*(d:ℝ) := by
  have hu : (d:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hs (r : Fin m) : |v r i^2-(d:ℝ)⁻¹|≤2 := by
    have hz : v r i^2 ≤ sqRadius (v r) := Finset.single_le_sum (fun j _ => sq_nonneg (v r j)) (Finset.mem_univ i)
    exact abs_le.mpr ⟨by linarith only [hu,sq_nonneg (v r i)],by linarith only [hz,hr r,(show 0≤(d:ℝ)⁻¹ by positivity)]⟩
  apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity)).mp
  simp only [euclidean_sq,centeredColumnSquare,dotProduct,←sq]
  apply (Finset.sum_le_sum (g:=fun _ : Fin m => (2:ℝ)^2) fun r _ => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hs r) 2).trans
  have hm' : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm
  simp;linarith

end EllipsoidFitting.Quantitative.polynomialWitness

end
