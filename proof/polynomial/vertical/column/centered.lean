import proof.polynomial.vertical.column.response
import proof.polynomial.vertical.column.source_difference
import graph.polynomial.vertical.column_influence
import proof.polynomial.vertical.column.pin_modes

/-!
# Centered

Switching between the deleted and full inverse on the same measured source
-/

/-! ## `switch` -/

section

/-! # Switching between the deleted and full inverse on the same measured source -/

open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof PhysicalColumnLeverage CompressedLiftGram
  CompressedLiftGram.PolynomialDiagonal MPInverse

private theorem pin_restore_gram {d m : ℕ} (G B : Mat m) (E : Matrix (Fin m) (Fin d) ℝ)
    (hG : IsUnit G.det) (hB : IsUnit B.det) (hS : B.IsSymm)
    (hup : G=B+(2:ℝ) • (E*Eᵀ)) (h b : Fin m → ℝ) :
    |h ⬝ᵥ (G⁻¹ *ᵥ b)-h ⬝ᵥ (B⁻¹ *ᵥ b)| ≤
      2*euclidean (Eᵀ *ᵥ (B⁻¹ *ᵥ h))*euclidean (Eᵀ *ᵥ (G⁻¹ *ᵥ b)) := by
  let y := G⁻¹ *ᵥ b
  have hGy : G *ᵥ y=b := by rw [show y=G⁻¹ *ᵥ b by rfl,mulVec_mulVec,mul_nonsing_inv _ hG,one_mulVec]
  have he : B⁻¹ *ᵥ b=y+(2:ℝ) • (B⁻¹ *ᵥ (E *ᵥ (Eᵀ *ᵥ y))) := by
    nth_rw 1 [←hGy]
    rw [hup,add_mulVec,smul_mulVec,←mulVec_mulVec,mulVec_add,mulVec_smul,mulVec_mulVec,nonsing_inv_mul _ hB,one_mulVec]
  have hswap (z : Fin m → ℝ) : h ⬝ᵥ (B⁻¹ *ᵥ z)=z ⬝ᵥ (B⁻¹ *ᵥ h) := by
    simpa only [transpose_nonsing_inv,hS.eq] using dotProduct_transpose_mulVec B⁻¹ h z
  change |h ⬝ᵥ y-h ⬝ᵥ (B⁻¹ *ᵥ b)|≤_
  rw [he,dotProduct_add,dotProduct_smul,smul_eq_mul,hswap,dotProduct_comm (E *ᵥ _) (B⁻¹ *ᵥ h),
    ←dotProduct_transpose_mulVec E (Eᵀ *ᵥ y) (B⁻¹ *ᵥ h),sub_add_cancel_left,abs_neg,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  have hle := abs_dot_euclidean (Eᵀ *ᵥ y) (Eᵀ *ᵥ (B⁻¹ *ᵥ h))
  nlinarith only [hle]

end EllipsoidFitting.Quantitative.polynomialWitness

end
