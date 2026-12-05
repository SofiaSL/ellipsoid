import graph.offdiag.inverse_projection_energy
import graph.horizontal.mp_signed_graph_telescope
import graph.offdiag.lift
import graph.mp.long_cap_label_room

/-! # Actual vertical residual through the offdiagonal inverse

The finite identity retains the literal signed collision error, all three
terminal modes and the actual projected diagonal correction. The only
inverse-polynomial estimate below uses the genuine offdiagonal MP window.
-/

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open CompressedLiftGram MPInverse VerticalInverse
  ProperRecursion WrapTelescope VerticalRawEvaluation

variable {d m : ℕ}

noncomputable def compressedInversePolynomialError (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (H : Mat d) : Mat d :=
  (1-γ)⁻¹ • offdiagLift v
    ((aeval (offdiagGram v) (mpInversePolynomial γ L)-(offdiagGram v)⁻¹)*ᵥ
      constraintMap v H)

theorem compressedInversePolynomialError_eq_lifted (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (H : Mat d) :
    compressedInversePolynomialError v γ L H=
      (1-γ)⁻¹ • SeedAlgebra.seedOffDiag
        (mpLiftedInverseError v γ L (offdiagGram v) H) := by
  change (1-γ)⁻¹ • offdiagProjection d (liftMap v
    ((aeval (offdiagGram v) (mpInversePolynomial γ L)-(offdiagGram v)⁻¹)*ᵥconstraintMap v H))=
      (1-γ)⁻¹ • offdiagProjection d
        (liftMap v ((aeval (offdiagGram v) (mpInversePolynomial γ L))*ᵥconstraintMap v H)-
          liftMap v ((offdiagGram v)⁻¹*ᵥconstraintMap v H))
  rw [Matrix.sub_mulVec,map_sub]

theorem compressedInverseCorrection_add_corrPrimal (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (γ : ℝ) (L : ℕ) (H : Mat d) :
    compressedInverseCorrection v γ L H+corrPrimal v γ H=
      compressedInversePolynomialError v γ L H-
        (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v H) := by
  rw [corrPrimal_eq_offdiag_inverse_and_diagonal v hG hM]
  simp only [compressedInverseCorrection,compressedInversePolynomialError,
    offdiagInverseProjection,LinearMap.comp_apply,Matrix.mulVecLin_apply,
    Matrix.sub_mulVec,map_sub]
  module

/-- The literal compressed inverse error costs a factor at most eight
through offdiagonal projection and the admissible scalar denominator. -/
theorem compressedInversePolynomialError_qfBound_of_lifted
    (v : Fin m → Fin d → ℝ) {γ R : ℝ} (hγ : γ ≤ 3/4) (hR : 0 ≤ R)
    (L : ℕ) (H : Mat d)
    (hE : QFBound (mpLiftedInverseError v γ L (offdiagGram v) H) R) :
    QFBound (compressedInversePolynomialError v γ L H) (8*R) := by
  have hpos : 0 < 1-γ:=by linarith
  have hc : |(1-γ)⁻¹| ≤ 4:=by
    rw [abs_of_pos (inv_pos.mpr hpos)]
    have h : (1 : ℝ)/(1-γ) ≤ 4:=(div_le_iff₀ hpos).mpr (by linarith)
    simpa only [one_div] using h
  rw [compressedInversePolynomialError_eq_lifted]
  apply ((qfBound_seedOffDiag hE).smul _).mono
  nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR)]

end EllipsoidFitting.Graph.HorizontalMPEvolution
