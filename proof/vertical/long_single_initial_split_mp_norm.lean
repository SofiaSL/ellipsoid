import proof.vertical.fresh_split
import graph.offdiag.lift
import graph.middle.tail_envelope
import graph.radial.gaussian_concrete_stein

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open FreshQuadraticGate RadialRowDecoupling MPInsertion.GaussianIBP
  CompressedLiftGram ProperRecursion VerticalLongFiniteCoefficients
  OriginalEstimatesProof RadialGaussianStein
variable {d m : ℕ}

/-- The literal receiver sum is a single inverse lift, with the signs of
all scalar coefficients preserved. -/
theorem sum_smul_inverseCoordinateReceiver_eq_lift (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) :
    (∑ r, w r • inverseCoordinateReceiver v r) =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ w) := by
  simp only [inverseCoordinateReceiver, Finset.smul_sum, smul_smul,
    offdiagLift_eq_sum, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_comm]

/-- A scalar supremum bound controls the whole signed inverse lift on the
original MP event. Only the elementary row-count bound is needed. -/
theorem norm_sum_smul_inverseCoordinateReceiver_le (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) {γ J : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hJ : 0 ≤ J) (hw : ∀ r, |w r| ≤ J) :
    ‖∑ r, w r • inverseCoordinateReceiver v r‖ ≤ 200*(d : ℝ)*J := by
  have hdot : w ⬝ᵥ w ≤ ((d : ℝ)*J)^2 := by
    calc
      _ = ∑ r, (w r)^2 := by simp only [dotProduct, pow_two]
      _ ≤ ∑ _r : Fin m, J^2 := Finset.sum_le_sum (fun r _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w r)) (hw r) 2)
      _ = (m : ℝ)*J^2 := by simp
      _ ≤ (d : ℝ)^2*J^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg J)
      _ = ((d : ℝ)*J)^2 := (mul_pow _ _ _).symm
  have hb := offdiagLift_mulVec_qfBound_of_mp_window v hγ hγ1 hG
    (offdiagGram v)⁻¹ w (C := 100) (r := (d : ℝ)*J)
    (by norm_num) (by positivity)
    (MPInverse.norm_inverse_le_of_mp_window hγ hγ1 hG) hdot
  rw [sum_smul_inverseCoordinateReceiver_eq_lift]
  calc
    _ ≤ 2*100*((d : ℝ)*J) := MiddleTailSourceVariance.norm_le_of_qfBound hb (by positivity)
    _ = _ := by ring

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
