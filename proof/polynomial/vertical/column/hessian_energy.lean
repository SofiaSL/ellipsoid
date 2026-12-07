import graph.polynomial.vertical.centered_pair_energy
import proof.polynomial.vertical.column.centered
import proof.polynomial.vertical.column.pin_modes

/-!
# Hessian energy

This module collects the following parts, each in its own section:

- `bias_switch`: A common inverse receiver for every conditional source-pin mean
- `hessian_energy`: Two differentiated physical columns of the actual horizontal measurement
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

/-! ## `hessian_energy` -/

section

/-! # Two differentiated physical columns of the actual horizontal measurement -/
open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP DoubleHitMoments VerticalLongFiniteCoefficients
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.InitialUsedColumn HomogeneousSourceSlices HorizontalSpaceSupport
  VerticalTailVariance FreshBoundaryCovariance
variable {d m : ℕ}

theorem measured_input_third_energy {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hm : orderedMass γ f≤1)
    (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (p : Option ℕ) (hp : sourceDepthCost p≤ T+1) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    fieldEnergy (gradientFamily (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m) (sourceMap H p))))) ≤
      (V+1:ℝ)^2*(131072*(d:ℝ)^4*(4*(V+T+2:ℝ))^5*(D+1:ℝ)^2*B^2) := by
  intro H V
  let M := 131072*(d:ℝ)^4*(4*(V+T+2:ℝ))^5*(D+1:ℝ)^2*B^2
  let A := fun X : FramedCombination => gradientFamily (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m) (sourceMap X p))))
  have hH := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
  have hV (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  have hsli (n : Fin (V+1)) : fieldEnergy (A (framedSquareSlice H n.val))≤ M := by
    let X := framedSquareSlice H n.val
    let Y := sourceMap X p
    let K := framedPolynomial d m Y
    let N := 4*(n.val+sourceDepthCost p)
    have hsrc : fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) ≤ 2*(D+1:ℝ)^2*B^2*d := by
      have he := weighted_level_energy (D:=D) hd hg hu hcal f hf hm b hb p
        (fun τ => if τ.squares=n.val then (1:ℝ) else 0) (by norm_num : (0:ℝ)≤1)
        (by intro i hi a;split <;> norm_num)
      change (∫v : Fin m → Fin d → ℝ,MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2)) ∂gaussianSample d m) ≤ _
      simpa only [K,X,Y,hilbertEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type,framedPolynomial_eval,
        frobInner_eq_sum,pow_two,map_mul,source_slice_level,one_mul,mul_one] using he
    have hr := sourceMap_degreeFourRows X (fun τ hτ => hH τ (framedSquareSlice_support_subset H n.val hτ)) p
    have hh := (measured_input_slice_derivatives hd hm' Y hr N (sourceMap_squareSlice_chaos H hH n.val p)).2.2.2
    apply hh.trans ((mul_le_mul_of_nonneg_left hsrc (by positivity)).trans ?_)
    have hn : (N+3:ℝ)≤4*(V+T+2:ℝ) := by
      exact_mod_cast (show N+3≤4*(V+T+2) by dsimp only [N];omega)
    calc _ ≤ (65536*(d:ℝ)^3*(4*(V+T+2:ℝ))^5)*(2*(D+1:ℝ)^2*B^2*d) := by gcongr
         _ = M := by dsimp only [M];ring
  have hsum : A H=fun x => ∑n : Fin (V+1),A (framedSquareSlice H n.val) x := by
    funext x
    have h := sum_framedSquareSlice H V hV
    rw [Fin.sum_univ_eq_sum_range (fun n => A (framedSquareSlice H n) x)]
    rw [←h] at ⊢
    conv_rhs => rw [h]
    simp only [A,gradientFamily,measuredInputRow,sourceMap,Finsupp.mapDomain_finsetSum,framedPolynomial,map_sum]
  change fieldEnergy (A H)≤_
  rw [hsum]
  apply (fieldEnergy_sum (fun n : Fin (V+1) => A (framedSquareSlice H n))).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n _ => hsli n)) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,M]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

open Filter Topology

end
