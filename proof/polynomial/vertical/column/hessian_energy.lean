import graph.polynomial.vertical.centered_pair_energy
import proof.polynomial.vertical.column.centered
import proof.polynomial.vertical.column.pin_modes

/-!
# Hessian energy

This module collects the following part:

- `bias_switch`: A common inverse receiver for every conditional source-pin mean
-/

/-! ## `bias_switch` -/

section

/-! # A common inverse receiver for every conditional source-pin mean -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph PhysicalColumnLeverage ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport
  GaussianLinearHilbertMoment CompressedLiftGram CompressedLiftGram.PolynomialDiagonal MPInverse RadialGaussianStein
noncomputable def commonInversePinMean {m d : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  let Z := erasePhysicalPair v i i
  let C := pinCoefficientMatrix H Z i
  (2*(d:ℝ)⁻¹^2)*∑r,((offdiagGram v)⁻¹ *ᵥ fun s => C s r) r

private theorem receiver_test_good {M : ℕ → ℕ}
    (C : (d : ℕ) → Fin d → (Fin (M d) → Fin d → ℝ) → Mat (M d))
    (hC : ∀d i s r,Measurable (fun Z => C d i Z s r)) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let Z := erasePhysicalPair v i i
      let T := receiverTensor Z (offdiagGram Z)⁻¹ (C d i Z)
      hilbertEnergy T (fun r => v r i)≤(d:ℝ)^(-(3/4):ℝ)*(1+coefficientEnergy T)) := by
  have hl := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul ((16:ℝ)^8)
  apply feedback_good_of_rate (by simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hl)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  let T := fun (i : Fin d) (Z : Fin (M d) → Fin d → ℝ) => receiverTensor Z (offdiagGram Z)⁻¹ (C d i Z)
  have hT (i r j) : Measurable (fun Z => T i Z r j) :=
    tensor_measurable _ _ _ (fun _ _ => by fun_prop) EllipsoidFitting.Graph.CompressedLiftGram.measurable_offdiagGram_inv_entry (hC d i) _ _
  simpa only [div_eq_mul_inv] using simultaneous_erased_linear_test_failure hd T hT

private theorem test_sqrt_bound {d : ℕ} (hd : 1≤ d) (n : ℕ) (s : ℝ) (h : -(3/4:ℝ)+(n:ℝ)=2*s)
    {T B u : ℝ} (ht : T≤(d:ℝ)^(-(3/4):ℝ)*(B^2*((d:ℝ)^n*u^2))) (hB : 0≤ B) (hu : 0≤ u) :
    Real.sqrt T≤ B*(d:ℝ)^s*u := by
  have hx : (0:ℝ)< d := Nat.cast_pos.mpr hd
  apply Real.sqrt_le_iff.mpr ⟨by positivity,ht.trans_eq ?_⟩
  have he : (d:ℝ)^(-(3/4):ℝ)*(d:ℝ)^n=((d:ℝ)^s)^2 := by
    rw [←Real.rpow_natCast,←Real.rpow_add hx,h,←Real.rpow_mul_natCast hx.le]
    congr 1;ring
  linear_combination B^2*u^2*he

end EllipsoidFitting.Quantitative.polynomialWitness

end
