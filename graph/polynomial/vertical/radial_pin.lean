import graph.polynomial.vertical.column_quadratic_score
import graph.polynomial.vertical.column_bias_common
import graph.polynomial.vertical.masked_coefficient_bound
import graph.polynomial.vertical.centered_pair_energy
import graph.radial.gaussian

/-!
# Radial pin

This module collects the following parts, each in its own section:

- `column_bias_mass`: The physical mask preserves the centered receiver's second moment
- `column_bias_estimate`: The sparse physical-column estimate for the actual measured coefficient field
-/

/-! ## `column_bias_mass` -/

section

/-! # The physical mask preserves the centered receiver's second moment -/
open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion GaussianLinearHilbertMoment GaussianProductQuadratic
variable {d m : ℕ}

theorem maskedSquareResponse_representation (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (p : ℝ) (M : Fin d→ Bool) (s r : Fin m) :
    ∃B : Fin m→ Fin m→ FourierIndex d m→ℝ,∀v x,maskedSquareResponse H p M v x s r=
      centeredQuadraticVariance (d:ℝ≥0)⁻¹ (fun a b => columnFourierSum (B a b) v) x := by
  by_cases h : Nonempty (ActiveColumnPair M)
  · simpa only [maskedSquareResponse,dite_eq_left h] using
      projected_centered_pair_representation H hH p M (Classical.choice h).property.1 s r
  · refine ⟨0,fun v x => ?_⟩
    simp [maskedSquareResponse,h,columnFourierSum,centeredQuadraticVariance,trace,diag,mulVec,dotProduct]

theorem maskedSquareResponse_exterior (H : FramedCombination) (p : ℝ) (M : Fin d→ Bool)
    (v w : Fin m→ Fin d→ℝ) (he : ∀i,M i=false → ∀r,v r i=w r i) :
    maskedSquareResponse H p M v=maskedSquareResponse H p M w := by
  funext x s r
  unfold maskedSquareResponse
  split_ifs
  · exact maskProjectAt_congr he _
  · rfl

private theorem fourier_sum_integrable_sq (f : FourierIndex d m→ℝ) :
    Integrable (fun v => columnFourierSum f v^2) (gaussianSample d m) := by
  have hp : IsPolyFn (columnFourierSum f) :=
    IsPolyFn.sum _ fun t _ => (coordinateHermite_isPolyFn t).smul (f t)
  exact (hp.pow 2).integrable

/-- Fubini plus an entrywise second-moment comparison: if every entry of `Q`
has at most `C²` times the second moment of the same entry of `R`, the
integrated receiver mass of `Q` is at most `C²U`. -/
theorem integrated_receiverMass_le_of_entries
    {Q R : (Fin m→ Fin d→ℝ) → (Fin m→ℝ) → Mat m} (C U : ℝ)
    (hQ : Integrable (fun z : (Fin m→ Fin d→ℝ) × (Fin m→ℝ) =>
      receiverMass (Q z.1 z.2)) ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)))
    (hR : Integrable (fun z : (Fin m→ Fin d→ℝ) × (Fin m→ℝ) =>
      receiverMass (R z.1 z.2)) ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)))
    (he : (∫v,(∫x,receiverMass (R v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m)≤ U)
    (hiQ : ∀ x s r, Integrable (fun v => Q v x s r^2) (gaussianSample d m))
    (hiR : ∀ x s r, Integrable (fun v => R v x s r^2) (gaussianSample d m))
    (hpt : ∀ x s r, (∫v,Q v x s r^2 ∂gaussianSample d m)≤ C^2*(∫v,R v x s r^2 ∂gaussianSample d m)) :
    (∫v,(∫x,receiverMass (Q v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m)≤ C^2*U := by
  have hx (x : Fin m→ℝ) : (∫v,receiverMass (Q v x) ∂gaussianSample d m)≤
      C^2*(∫v,receiverMass (R v x) ∂gaussianSample d m) := by
    simp only [receiverMass]
    rw [integral_finsetSum _ (fun r _=>integrable_finsetSum _ fun s _=>hiQ x s r),
      integral_finsetSum _ (fun r _=>integrable_finsetSum _ fun s _=>hiR x s r),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [integral_finsetSum _ (fun s _=>hiQ x s r),integral_finsetSum _ (fun s _=>hiR x s r),Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => hpt x s r
  apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg C))
  rw [integral_integral_swap (f:=fun v x => receiverMass (Q v x)) hQ,
    integral_integral_swap (f:=fun v x => receiverMass (R v x)) hR,←integral_const_mul]
  exact integral_mono hQ.integral_prod_right (hR.integral_prod_right.const_mul _) hx

theorem maskedSquareResponse_integrated_le (hd : 0< d) (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N)
    (p C U : ℝ) (hC : 0≤ C) (hU : 0≤ U) (hinv : ∀k≤ N,|((1-p)^k)⁻¹|≤ C) (M : Fin d→ Bool)
    (hQ : Integrable (fun z : (Fin m→ Fin d→ℝ) × (Fin m→ℝ) =>
      receiverMass (maskedSquareResponse H p M z.1 z.2)) ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)))
    (hR : ∀i j : Fin d,i≠j → Integrable (fun z : (Fin m→ Fin d→ℝ) × (Fin m→ℝ) =>
      receiverMass (centeredPairResponse H z.1 i j z.2)) ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)))
    (he : ∀i j : Fin d,i≠j → (∫v,(∫x,receiverMass (centeredPairResponse H v i j x)
      ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m)≤ U) :
    (∫v,(∫x,receiverMass (maskedSquareResponse H p M v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)
      ∂gaussianSample d m)≤ C^2*U := by
  by_cases h : Nonempty (ActiveColumnPair M)
  · let q := Classical.choice h
    let i := q.val.1
    let j := q.val.2
    have hij : i≠j := q.property.1
    let Q := maskedSquareResponse (m:=m) H p M
    let R := fun v : Fin m→ Fin d→ℝ => centeredPairResponse H v i j
    have hE (v x s r) : Q v x s r=maskProjectAt p M v (fun w => centeredPairResponse H w i j x s r) := by
      simp only [Q,maskedSquareResponse,dite_eq_left h,q,i,j]
    have hiQ (x : Fin m→ℝ) (s r : Fin m) : Integrable (fun v => Q v x s r^2) (gaussianSample d m) := by
      simp_rw [hE]
      exact fourier_sum_integrable_sq _
    have hiR (x : Fin m→ℝ) (s r : Fin m) : Integrable (fun v => R v x s r^2) (gaussianSample d m) := by
      obtain ⟨f,_,hf⟩ := centeredPairResponse_fourier H N hH hij x s r
      change Integrable (fun v => ((fun w => centeredPairResponse H w i j x s r) v)^2) _
      rw [hf]
      exact fourier_sum_integrable_sq _
    exact integrated_receiverMass_le_of_entries (Q:=Q) (R:=R) C U hQ (hR i j hij) (he i j hij) hiQ hiR
      fun x s r => by
        simp_rw [hE]
        exact projected_centered_pair_energy_le hd H N hH p C hC hinv M hij s r x
  · have hz (v : Fin m→ Fin d→ℝ) (x : Fin m→ℝ) : maskedSquareResponse H p M v x=0 := by
      ext s r;simp [maskedSquareResponse,h]
    simp only [hz,receiverMass,Matrix.zero_apply,zero_pow (by decide : 2≠0),Finset.sum_const_zero,integral_zero]
    exact mul_nonneg (sq_nonneg C) hU

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_bias_estimate` -/

section

/-! # The sparse physical-column estimate for the actual measured coefficient field -/

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion GaussianLinearHilbertMoment GaussianProductQuadratic
variable {d m : ℕ}

theorem maskedSquareResponse_estimate (hd : 0< d) (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N)
    (p C U : ℝ) (hp : p≠0) (hp' : 1-p≠0) (hC : 0≤ C) (hU : 0≤ U)
    (hinv : ∀k≤ N,|((1-p)^k)⁻¹|≤ C)
    (he : ∀i j : Fin d,i≠j → (∫v,(∫x,receiverMass (centeredPairResponse H v i j x)
      ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m)≤ U) :
    MaskedCoefficientEstimate (d:=d) (m:=m) H p (C^2*U) (maskedSquareResponse H p) := by
  have hrepr := maskedSquareResponse_representation (d:=d) (m:=m) H (fun τ hτ=>(hH τ hτ).1) p
  have hI (M : Fin d→ Bool) := fourier_quadratic_matrix_integrable (maskedSquareResponse H p M) (hrepr M)
  refine ⟨fun M => (hI M).1,maskedSquareResponse_exterior H p,?_,fun M=>(hI M).2.2,?_,?_⟩
  · intro M v
    choose B hB using hrepr M
    exact ⟨fun q a b=>columnFourierSum (B q.2 q.1 a b) v,fun x r s=>hB s r v x⟩
  · intro M
    apply maskedSquareResponse_integrated_le hd H N hH p C U hC hU hinv M (hI M).2.1 _ he
    intro i j hij
    exact (fourier_quadratic_matrix_integrable (fun v => centeredPairResponse H v i j)
      (centered_pair_representation hd H N hH hij)).2.1
  · exact maskedSquareResponse_reconstruct hd H (pairFourierSupported_of_regular H N hH) p hp hp'

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
