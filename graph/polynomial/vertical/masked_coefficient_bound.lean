import proof.seed.trace_bound
import graph.vertical.physical.feature_moments
import graph.trace.free
import graph.polynomial.vertical.column_influence
import graph.polynomial.vertical.column_bias_opening
import graph.polynomial.vertical.canonical_mask
import graph.polynomial.vertical.centered_pair_energy

/-!
# Masked coefficient bound

This module collects the following parts, each in its own section:

- `masked_column_probe`: Testing a common quadratic tensor on all active Gaussian columns
- `masked_column_transfer`: Physical-column mask tests on the original normalized Gaussian sample
- `masked_coefficient_bound`: Uniform centered coefficient bound from the Gaussian exterior response
-/

/-! ## `masked_column_probe` -/

section

/-! # Testing a common quadratic tensor on all active Gaussian columns -/

open Matrix MeasureTheory
open scoped Classical BigOperators NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianMehler GaussianLinearHilbertMoment GaussianCreationMoment GaussianProductQuadratic
  CompressedLiftGram.PolynomialDiagonal
variable {d m : ℕ} {J : Type} [Fintype J]

/-- The squared norm of each active response is bounded by this single statistic. -/
noncomputable def activeEnergyMajorant (e : (Fin m → ℝ) → ℝ) (w : J → Fin m → ℝ) :=
  Real.sqrt (∑i,e (w i)^2)

theorem le_activeEnergyMajorant (e : (Fin m → ℝ) → ℝ) (w : J → Fin m → ℝ) (i : J) :
    e (w i)≤ activeEnergyMajorant e w := by
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f:=fun j => e (w j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem activeEnergyMajorant_mean {μ : Measure (Fin m → ℝ)} [IsProbabilityMeasure μ]
    (e : (Fin m → ℝ) → ℝ) (he : Measurable e) (h2 : Integrable (fun x => e x^2) μ)
    (C B : ℝ) (hC : 0≤ C) (hB : 0≤ B) (h4 : (∫x,e x^2 ∂μ)≤ C^2*B^2) :
    let η := Measure.pi (fun _ : J => μ)
    Integrable (@activeEnergyMajorant m J _ e) η ∧
      (∫w,activeEnergyMajorant e w ∂η) ≤ Real.sqrt (Fintype.card J)*C*B := by
  intro η
  let f := @activeEnergyMajorant m J _ e
  let S := fun w : J → Fin m → ℝ => ∑i,e (w i)^2
  have hS : Integrable S η := integrable_finsetSum _ fun i _ =>
    (measurePreserving_eval (fun _ : J => μ) i).integrable_comp_of_integrable h2
  have hSn (w) : 0≤ S w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hf (w) : (f w)^2=S w := Real.sq_sqrt (hSn w)
  have hi : Integrable f η := by
    apply ((integrable_const (1:ℝ)).add hS).mono'
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable hS.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro w
      change |Real.sqrt (S w)| ≤ 1+S w
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith only [sq_nonneg (Real.sqrt (S w)-1),Real.sq_sqrt (hSn w)]
  refine ⟨hi,?_⟩
  have hcs := RemainingScaffold.GaussianRidgeMoments.integral_mul_sq_le f (fun _=>1)
    (show Integrable (fun w=>f w^2) η by simpa only [hf] using hS) (integrable_const _)
    (by simpa only [mul_one] using hi)
  simp only [mul_one,one_pow,integral_const,probReal_univ,smul_eq_mul,hf] at hcs
  have hsum : (∫w,S w ∂η)=(Fintype.card J:ℝ)*∫x,e x^2 ∂μ := by
    simp only [S]
    rw [integral_finsetSum _ (fun i _ =>
      (by
        have h := (measurePreserving_eval (fun _ : J => μ) i).integrable_comp_of_integrable h2
        simpa only [Function.comp_def] using h))]
    have hmap (i : J) : (∫w : J → Fin m → ℝ,e (w i)^2 ∂η)=∫x,e x^2 ∂μ := by
      have hp := measurePreserving_eval (fun _ : J => μ) i
      calc _ = ∫x,e x^2 ∂Measure.map (Function.eval i) η :=
              (integral_map (μ:=η) (f:=fun x => e x^2) hp.measurable.aemeasurable ((he.pow_const 2).aestronglyMeasurable)).symm
           _ = _ := by rw [show Measure.map _ η=μ from hp.map_eq]
    simp only [hmap,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  apply hcs.trans
  rw [hsum,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (Fintype.card J))).trans_eq (by ring)

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `masked_column_transfer` -/

section

/-! # Physical-column mask tests on the original normalized Gaussian sample -/

open Matrix MeasureTheory
open scoped Classical BigOperators NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianMehler GaussianLinearHilbertMoment
variable {d m : ℕ}

abbrev Exterior (M : Fin d → Bool) := {i : Fin d // M i=false}
abbrev Interior (M : Fin d → Bool) := {i : Fin d // ¬M i=false}

private theorem weighted_energy {I A : Type} [Fintype I] [Fintype A]
    (w : I → ℝ) (hw : ∀i,0≤ w i) (hs : ∑i,w i=1) (X : I → A → ℝ) :
    (∑a,(∑i,w i*X i a)^2) ≤ ∑i,w i*(∑a,(X i a)^2) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i a=>w i*X i a^2)]
  apply Finset.sum_le_sum
  intro a _
  let z := ∑i,w i*X i a
  have h : 0≤∑i,w i*(X i a-z)^2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  simp_rw [show ∀i,w i*(X i a-z)^2=w i*(X i a)^2-(w i*X i a)*(2*z)+w i*z^2 by intro i;ring] at h
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul,hs] at h
  change z^2≤_
  change 0≤_ - z*(2*z)+1*z^2 at h
  linarith only [h]

/-- Averaging the pair differences contracts the sum of squared coordinates.
This allows the coefficient tensor to be compared with the same, common
matrix for all physical labels. -/
theorem centered_energy_of_masked_pairs {A : Type} [Fintype A] (hd : 0< d)
    (p : ℝ) (hp : 0< p) (hu : p≤1) (C : Fin d → A → ℝ)
    (Q : (Fin d → Bool) → Fin d → A → ℝ) (W : (Fin d → Bool) → ℝ) (hW : ∀M,0≤ W M)
    (hQ : ∀M i, M i=true → (∑a,(Q M i a)^2)≤ W M)
    (hpair : ∀i j a,C i a-C j a=(p^2)⁻¹*(∑M,RadialRowDecoupling.maskMass p M*
      (if M i=true ∧ M j=true then Q M j a-Q M i a else 0))) (i : Fin d) :
    (∑a,(C i a-(∑j,C j a)/(d:ℝ))^2)≤4*(p^2)⁻¹^2*(∑M,RadialRowDecoupling.maskMass p M*W M) := by
  let s := fun _j : Fin d => (d:ℝ)⁻¹
  let w := @RadialRowDecoupling.maskMass (Fin d) _ p
  let R := fun j M a => if M i=true ∧ M j=true then Q M j a-Q M i a else 0
  have hss : ∑j,s j=1 := by simp [s,hd.ne']
  have hmean (a) : C i a-(∑j,C j a)/(d:ℝ)=∑j,s j*(C i a-C j a) := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,hss,one_mul,s,div_eq_mul_inv];ring
  have hbound (j M) : (∑a,(R j M a)^2)≤4*W M := by
    by_cases h : M i=true ∧ M j=true
    · simp only [R,h]
      apply (Finset.sum_le_sum fun a _ => (show (Q M j a-Q M i a)^2≤2*((Q M j a)^2+(Q M i a)^2) by nlinarith only [sq_nonneg (Q M j a+Q M i a)])).trans
      rw [←Finset.mul_sum,Finset.sum_add_distrib]
      linarith only [hQ M i h.1,hQ M j h.2]
    · simpa only [R,h,ite_false,zero_pow (by decide : 2≠0),Finset.sum_const_zero] using mul_nonneg (by norm_num : 0≤(4:ℝ)) (hW M)
  have hw := RadialRowDecoupling.maskMass_nonneg (I:=Fin d) hp.le hu
  have hs := RadialRowDecoupling.maskMass_sum (I:=Fin d) p
  have h1 (j) : (∑a,(C i a-C j a)^2)≤4*(p^2)⁻¹^2*(∑M,w M*W M) := by
    simp_rw [hpair,mul_pow,←Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (weighted_energy w hw hs (R j)) (sq_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (hbound j M) (hw M)) (sq_nonneg _)).trans_eq
    conv_lhs => rw [Finset.sum_congr rfl (fun M _ => show w M*(4*W M)=4*(w M*W M) by ring),←Finset.mul_sum]
    ring
  simp_rw [hmean]
  apply (weighted_energy s (fun _ => inv_nonneg.mpr (Nat.cast_nonneg d)) hss (fun j a => C i a-C j a)).trans
  apply (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (inv_nonneg.mpr (Nat.cast_nonneg d))).trans_eq
  rw [←Finset.sum_mul,hss,one_mul]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `masked_coefficient_bound` -/

section

/-! # Uniform centered coefficient bound from the Gaussian exterior response -/

open MeasureTheory Matrix
open scoped Classical BigOperators NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianLinearHilbertMoment GaussianProductQuadratic RadialRowDecoupling ProperRecursion
variable {d m : ℕ}

/-- Common conditional quadratic responses that reconstruct every pair of
physical-column coefficient differences. The L² budget refers to one fresh
test column at a time. -/
structure MaskedCoefficientEstimate (H : FramedCombination) (p U : ℝ)
    (Q : (Fin d → Bool) → (Fin m → Fin d → ℝ) → (Fin m → ℝ) → Mat m) : Prop where
  measurable : ∀M s r,Measurable (fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => Q M z.1 z.2 s r)
  exterior : ∀M v w,(∀i,M i=false → ∀r,v r i=w r i) → Q M v=Q M w
  quadratic : ∀M v,∃A : (Fin m × Fin m) → Mat m,∀x r s,
    Q M v x s r=centeredQuadraticVariance (d:ℝ≥0)⁻¹ (A (r,s)) x
  integrable : ∀M,Integrable (fun v => ∫x,receiverMass (Q M v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) (gaussianSample d m)
  energy : ∀M,(∫v,(∫x,receiverMass (Q M v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m)≤ U
  reconstruct : ∀v i j,i≠j → ∀r s,sourceSquareCoefficient H v i s r-sourceSquareCoefficient H v j s r=
    (p^2)⁻¹*∑M,maskMass p M*(if M i=true ∧ M j=true then
      Q M v (fun a=>v a j) s r-Q M v (fun a=>v a i) s r else 0)

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
