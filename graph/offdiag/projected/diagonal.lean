import graph.offdiag.inverse_projection_energy
import graph.trace.free
import graph.mp.long_cap_label_room

/-!
# Diagonal

This module collects the following parts, each in its own section:

- `diagonal_reduction`: Actual centered diagonal channel and inverse approximation
- `diagonal_eventual`: A negligible actual projected-diagonal inverse approximation error
-/

/-! ## `diagonal_reduction` -/

section

/-! # Actual centered diagonal channel and inverse approximation

The projected inverse diagonal has a genuine centered second-Hermite part
and a scalar multiple of the projected identity.  The scalar channel is
retained.  The comparison below spends a coarse sample-energy factor only
on an inverse approximation error; it does not estimate the main channel.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse VerticalInverse CenteredGramLift

variable {d m : ℕ}

theorem diagonalPart_sub (X Y : Mat d) :
    diagonalPart (X-Y)=diagonalPart X-diagonalPart Y := by
  ext a b
  simp only [diagonalPart_apply,Matrix.sub_apply]
  split_ifs <;> ring

/-- Diagonal extraction itself preserves a quadratic-form radius. -/
theorem qfBound_diagonalPart {H : Mat d} {R : ℝ} (hH : QFBound H R) :
    QFBound (diagonalPart H) R := by
  have hentry (a : Fin d) : |H a a|≤ R := by
    have hh:=hH.2 (Pi.single a 1)
    simpa only [Matrix.mulVec_single_one,dotProduct,Pi.single_apply,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      mul_one,Matrix.col_apply] using hh
  have heq : diagonalPart H=Matrix.diagonal (fun a=>H a a) := by
    ext a b
    rw [diagonalPart_apply,Matrix.diagonal_apply]
  rw [heq]
  refine ⟨Matrix.isSymm_diagonal _,fun x=>?_⟩
  simp only [Matrix.mulVec_diagonal,dotProduct]
  calc
    _ ≤ ∑ a,|x a*(H a a*x a)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a,|H a a| *(x a)^2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show x a*(H a a*x a)=H a a*(x a)^2 by ring,abs_mul,
        show |(x a)^2|=(x a)^2 from abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ a,R*(x a)^2 := Finset.sum_le_sum
      (fun a _=>mul_le_mul_of_nonneg_right (hentry a) (sq_nonneg _))
    _ = _ := by simp only [Finset.mul_sum,pow_two]

/-- This coarse bound is used only after inverse polynomial decay is paid.
It is not an operator-norm contraction assertion for the projection. -/
theorem qfBound_projPerp_of_inverse_entries (v : Fin m → Fin d → ℝ)
    {H : Mat d} {R B : ℝ} (hH : QFBound H R) (hR : 0≤ R) (hB : 0≤ B)
    (hM : ∀i j,|((gramMatrix v)⁻¹) i j|≤ B) :
    QFBound (projPerp v H) (R*(1+B*(sampleSquaredNormSum v)^2)) := by
  rw [projPerp_apply,projS_apply]
  convert hH.sub (lifted_matrix_error_qfBound v hH hR hB _ hM) using 1
  ring

/-- A genuine offdiagonal lower edge suffices for the coarse projection
comparison; no upper spectral window for the full Gram is required. -/
theorem qfBound_projPerp_of_offdiag_window (v : Fin m → Fin d → ℝ)
    {γ R : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    {H : Mat d} (hH : QFBound H R) (hR : 0≤ R) :
    QFBound (projPerp v H) (R*(1+100*(sampleSquaredNormSum v)^2)) := by
  apply qfBound_projPerp_of_inverse_entries v hH hR (by norm_num)
  intro i j
  exact (abs_entry_le_l2_opNorm _ i j).trans
    (gramMatrix_inverse_of_offdiag_window v hγ hγ1 hG).2

noncomputable def offdiagPolynomialLiftDiagonal (v : Fin m → Fin d → ℝ)
    (p : ℝ[X]) (H : Mat d) : Mat d :=
  diagonalPart (liftMap v ((aeval (offdiagGram v) p)*ᵥconstraintMap v H))

/-- Exact error identity before any bounds or Gaussian averaging. -/
theorem offdiagPolynomialLiftDiagonal_sub_inverse
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) (H : Mat d) :
    offdiagPolynomialLiftDiagonal v (mpInversePolynomial γ L) H-
      offdiagInverseLiftDiagonal v H=
        diagonalPart (mpLiftedInverseError v γ L (offdiagGram v) H) := by
  rw [mpLiftedInverseError,diagonalPart_sub]
  rfl

/-- A sample inverse approximation remains controlled after the literal
diagonal extraction and the actual full orthogonal projection. -/
theorem projectedOffdiagPolynomialDiagonal_error_qfBound
    (v : Fin m → Fin d → ℝ) {γ R η : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (L : ℕ) {H : Mat d} (hH : QFBound H R) (hR : 0≤ R) (hη : 0≤η)
    (hE : ∀i j,|(aeval (offdiagGram v) (mpInversePolynomial γ L)-
      (offdiagGram v)⁻¹) i j|≤η) :
    QFBound (projPerp v (offdiagPolynomialLiftDiagonal v (mpInversePolynomial γ L) H)-
      projPerp v (offdiagInverseLiftDiagonal v H))
      ((η*R*(sampleSquaredNormSum v)^2)*(1+100*(sampleSquaredNormSum v)^2)) := by
  rw [←map_sub,offdiagPolynomialLiftDiagonal_sub_inverse]
  apply qfBound_projPerp_of_offdiag_window v hγ hγ1 hG
  · apply qfBound_diagonalPart
    have heq : mpLiftedInverseError v γ L (offdiagGram v) H=
        liftMap v ((aeval (offdiagGram v) (mpInversePolynomial γ L)-
          (offdiagGram v)⁻¹)*ᵥconstraintMap v H) := by
      simp only [mpLiftedInverseError,Matrix.sub_mulVec,map_sub]
    rw [heq]
    exact lifted_matrix_error_qfBound v hH hR hη _ hE
  · positivity

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `diagonal_eventual` -/

section

/-! # A negligible actual projected-diagonal inverse approximation error

Doubling the logarithmic inverse cap pays the coarse projection loss.
The main projected polynomial diagonal remains explicit; only its inverse
replacement error is bounded here.
-/

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInverse
open VerticalInverse

/-- The existing tenth-power tail at the squared dimension gives genuine
twentieth-power accuracy at a doubled logarithmic cap. -/
theorem eventually_mp_inverse_tail_le_dimension_twentieth
    (κ : ℝ) (hκ : 1280≤κ) :
    ∀ᶠ d : ℕ in atTop,∀L : ℕ,κ*Real.log (d : ℝ)≤ L →
      200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L≤1/(d : ℝ)^20 := by
  have hk : 640≤κ/2 := by linarith
  have ht : Tendsto (fun d : ℕ=>d^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  filter_upwards [ht.eventually (eventually_mp_inverse_tail_le_dimension_tenth (κ/2) hk)]
    with d hd L hL
  have hlog : Real.log ((d^2 : ℕ) : ℝ)=2*Real.log (d : ℝ) := by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  have hbound : (κ/2)*Real.log ((d^2 : ℕ) : ℝ)≤ L := by
    rw [hlog]
    nlinarith only [hL]
  have hh:=hd L hbound
  rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,
    Real.rpow_neg (Nat.cast_nonneg (d^2))] at hh
  convert hh using 1
  simp only [Nat.cast_pow,Real.rpow_ofNat,one_div,←pow_mul]

end EllipsoidFitting.Graph.MPInverse

end
