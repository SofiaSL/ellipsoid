import graph.vertical.used.boundary
import graph.vertical.initial.derivative.divergence
import graph.polynomial.vertical.column_quadratic_score

/-!
# Column source fluctuation

Conditional pin fluctuation of the measured graph source
-/

/-! ## `column_source_fluctuation` -/

section

/-! # Conditional pin fluctuation of the measured graph source -/

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion GaussianQuadratic GaussianProductQuadratic GaussianLinearHilbertMoment
variable {m d : ℕ}

theorem response_quadratic (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (Z : Fin m → Fin d → ℝ) (i : Fin d) (A : Mat m) :
    ∃K : Fin m → Mat m, (∀r,(K r).IsSymm) ∧ ∀r x,
      (A *ᵥ (restoredMeasurement H Z i x-restoredMeasurement H Z i 0)) r=x ⬝ᵥ (K r *ᵥ x) := by
  obtain ⟨B,hB⟩ := restored_measurement_quadratic H hH Z i
  let M := fun r => ∑s,A r s • B s
  let K := fun r => (1/2:ℝ) • (M r+(M r)ᵀ)
  refine ⟨K,fun r => ?_,fun r x => ?_⟩
  · change ((1/2:ℝ) • (M r+(M r)ᵀ))ᵀ=_
    simp [K,add_comm]
  · simp only [K,smul_mulVec,add_mulVec,dotProduct_smul,dotProduct_add,dotProduct_transpose_mulVec,smul_eq_mul]
    rw [show (1/2:ℝ)*(x ⬝ᵥ (M r *ᵥ x)+x ⬝ᵥ (M r *ᵥ x))=x ⬝ᵥ (M r *ᵥ x) by ring]
    simp only [M,sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul]
    change (∑s,A r s*(restoredMeasurement H Z i x s-restoredMeasurement H Z i 0 s))=_
    exact Finset.sum_congr rfl (fun s _ => congrArg (A r s*·) (hB s x))

theorem square_score_constant (d : ℕ) (c : Fin m → ℝ) :
    (∫x,(centeredColumnSquare d x ⬝ᵥ c)^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)
      =2*(d:ℝ)⁻¹^2*∑r,c r^2 := by
  let ν := (d:ℝ≥0)⁻¹
  have he (x : Fin m → ℝ) : centeredColumnSquare d x ⬝ᵥ c=centeredQuadraticVariance ν (diagonal c) x := by
    simp only [centeredColumnSquare,dotProduct,sub_mul,Finset.sum_sub_distrib,centeredQuadraticVariance,
      mulVec_diagonal,trace_diagonal,ν,NNReal.coe_inv,NNReal.coe_natCast,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  simp_rw [he]
  rw [PhysicalReceiverMoments.integral_centeredQuadraticVariance_sq ν _ (isSymm_diagonal _),frobInner_eq_sum]
  simp [diagonal_apply,ν,sq]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
