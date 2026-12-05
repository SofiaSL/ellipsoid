import graph.mp.orthogonal_window_criterion
import quantitative.localized_positive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Critical glue block sampling

This module collects the following parts, each in its own section:

- `collision_propagators`: Signed propagation at every collision location
- `collision_propagator_decay`: Uniform inverse-order decay for the signed collision propagators
- `critical_edge_extension`: Degree-independent extension across the critical spectral edge
-/

/-! ## `collision_propagators` -/

section

/-! # Signed propagation at every collision location

For fixed spectral input, the propagation coefficients are the semicircle
expansion of the divided difference of the nonlinear activation. Its derivative
has absolute value at most one on the semicircle support.
-/

open Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Window
open Quantitative Graph.MPInverse Graph.MPDividedDifference

/-- The scalar polynomial multiplying the collision at level `s` once the sum
over activation modes has been taken. -/
noncomputable def collisionPropagator (K s : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Ico (s+1) (12*K+2+1), C (activationCoefficients K j) *
    varianceChebyshev 1 (j-1-s)

/-- Removing the linear mode leaves derivative in `[-1,1]`. -/
noncomputable def nonlinearActivation (K : ℕ) : ℝ[X] := positiveLocalizedActivation K-X

private theorem variance_difference (x : ℝ) (n : ℕ) :
    differenceAt x (varianceChebyshev 1 (n+1)) =
      ∑ i ∈ Finset.range (n+1), C ((varianceChebyshev 1 i).eval x)*varianceChebyshev 1 (n-i) := by
  apply differenceAt_unique
  apply Polynomial.funext
  intro y
  have h := congrArg (Polynomial.eval (y+2)) (differenceAt_mul_identity (x+2) (mpOrthogonal 1 (n+1)))
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    mpOrthogonal_difference_eval_convolution] at h
  have H (a : ℝ) (j : ℕ) : (mpOrthogonal 1 j).eval (a+2) = (varianceChebyshev 1 j).eval a := by
    simp only [mpOrthogonal,eval_comp,eval_sub,eval_X,eval_C]
    congr 1; ring
  simpa only [H,add_sub_add_right_eq_sub,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_finsetSum] using h

private noncomputable def modeCoeff (s : ℕ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := chebCoeff (fun x => p.eval x) s
  map_add' p q := chebCoeff_polynomial_add p q s
  map_smul' c p := chebCoeff_polynomial_smul c p s

private theorem unitMode_eval (s : ℕ) (x : ℝ) :
    (varianceChebyshev 1 s).eval x = (Chebyshev.U ℝ s).eval (x/2) := by
  rw [varianceChebyshev_eval 1 (by norm_num)]
  simp

private theorem modeCoeff_unitMode (s j : ℕ) :
    modeCoeff s (varianceChebyshev 1 j) = if j=s then 1 else 0 := by
  change (∫ x, (varianceChebyshev 1 j).eval x * _ * semicircleDensity x) = _
  simp only [unitMode_eval]
  exact integral_chebyshevU_mul_chebyshevU j s

private theorem modeCoeff_difference (x : ℝ) (s j : ℕ) :
    modeCoeff s (differenceAt x (varianceChebyshev 1 j)) =
    if s< j then (varianceChebyshev 1 (j-1-s)).eval x else 0 := by
  cases j with
  | zero => rw [varianceChebyshev_zero,← Polynomial.C_1,differenceAt_C,map_zero]; simp
  | succ n =>
    rw [variance_difference,map_sum]
    simp only [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,modeCoeff_unitMode,
      Nat.add_sub_cancel]
    by_cases hs : s≤ n
    · rw [ite_eq_left (by omega),Finset.sum_eq_single (n-s)]
      · rw [ite_eq_left (by omega),mul_one]
      · intro i hi hne
        have := Finset.mem_range.mp hi
        rw [ite_eq_right (by omega),mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right (by omega)]
      exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega),mul_zero]

private theorem polynomial_expansion (p : ℝ[X]) (D : ℕ) (h : p.natDegree ≤ D) :
    p = ∑ j ∈ Finset.range (D+1), (modeCoeff j p) • varianceChebyshev 1 j := by
  apply Polynomial.funext
  intro x
  simpa only [modeCoeff, LinearMap.coe_mk, AddHom.coe_mk,chebProjection,eval_finsetSum,
    eval_smul,smul_eq_mul,unitMode_eval] using congrFun (polynomial_eq_chebProjection p D h) x

private theorem modeCoeff_nonlinear (K j : ℕ) :
    modeCoeff j (nonlinearActivation K) = activationCoefficients K j := by
  rw [nonlinearActivation,map_sub,show (X:ℝ[X])=varianceChebyshev 1 1 by simp,modeCoeff_unitMode]
  by_cases hj : j=1
  · subst j
    change chebCoeff _ 1 - (if (1:ℕ)=1 then 1 else 0) = _
    rw [positiveLocalizedActivation_chebCoeff_one,activationCoefficients_one]; norm_num
  · simp only [ite_eq_right (Ne.symm hj),sub_zero, activationCoefficients,ite_eq_right hj]
    rfl

/-- Each location is a genuine semicircle coefficient of one divided difference,
with the repeated-node value included. -/
theorem collisionPropagator_eval_eq_coeff (K s : ℕ) (x : ℝ) :
    (collisionPropagator K s).eval x =
      chebCoeff (fun y => (differenceAt x (nonlinearActivation K)).eval y) s := by
  let p := nonlinearActivation K
  have hdeg : p.natDegree ≤ 12*K+2 := (natDegree_sub_le _ _).trans
    (max_le (positiveLocalizedActivation_natDegree_le _) (by simp))
  change _ = modeCoeff s (differenceAt x p)
  conv_rhs => rw [polynomial_expansion p _ hdeg]
  simp only [map_sum,map_smul,smul_eq_mul,modeCoeff_difference,p,modeCoeff_nonlinear]
  have hsets : (Finset.range (12*K+2+1)).filter (s<·) = Finset.Ico (s+1) (12*K+2+1) := by
    ext i; simp; omega
  rw [collisionPropagator, eval_finsetSum,← hsets, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp_all

theorem nonlinearActivation_derivative_bound (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    |(nonlinearActivation K).derivative.eval x| ≤ 1 := by
  have he := ((localizedActivation K).hasDerivAt x).unique (localizedActivation_hasDerivAt K x)
  simp only [nonlinearActivation,positiveLocalizedActivation,derivative_sub,derivative_add,
    derivative_C,derivative_X,add_zero,eval_sub,eval_one,he]
  exact abs_le.mpr ⟨by linarith [localizedSlope_nonneg K hx.1],by linarith [localizedSlope_le_two K hx.2]⟩

theorem nonlinearActivation_difference_bound (K : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (-2:ℝ) 2) (hy : y ∈ Set.Icc (-2:ℝ) 2) :
    |(differenceAt x (nonlinearActivation K)).eval y| ≤ 1 := by
  by_cases hxy : y=x
  · rw [hxy,differenceAt_eval_self]; exact nonlinearActivation_derivative_bound K hx
  let p := nonlinearActivation K
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (p.hasDerivAt z).hasDerivWithinAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using nonlinearActivation_derivative_bound K hz)
    (convex_Icc (-2:ℝ) 2) hx hy
  have h := congrArg (Polynomial.eval y) (differenceAt_mul_identity x p)
  simp only [eval_mul,eval_sub,eval_X,eval_C] at h
  simp only [Real.norm_eq_abs,one_mul, ← h,abs_mul] at hb
  exact (mul_le_mul_iff_right₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mp (hb.trans_eq (mul_one _).symm)

/-- The sum of squared location propagators is bounded by one, uniformly in
the degree, the number of locations, and the input in the semicircle support. -/
theorem collisionPropagator_sum_sq_le (K : ℕ) (S : Finset ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    ∑ s ∈ S, ((collisionPropagator K s).eval x)^2 ≤ 1 := by
  simp only [collisionPropagator_eval_eq_coeff]
  apply (sum_chebCoeff_sq_le_integral_sq (by fun_prop) S).trans
  exact (integral_sq_mul_semicircleDensity_le_of_abs_le (by fun_prop) zero_le_one
    (fun y hy => nonlinearActivation_difference_bound K hx hy)).trans_eq (by norm_num)

end EllipsoidFitting.Window

end

/-! ## `collision_propagator_decay` -/

section

/-! # Uniform inverse-order decay for the signed collision propagators

The divided difference of the activation is increasing in its second argument.
Its total variation on the semicircle interval is at most two. Multiplying the
Chebyshev kernel by the semicircle density bounds its absolute value by
`1 / π`. The sparse derivative identity then bounds every location coefficient.
-/

open Polynomial Real MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Window
open Quantitative Graph.MPDividedDifference

private theorem nonlinear_derivative_monotone (K : ℕ) :
    Monotone (fun t => (nonlinearActivation K).derivative.eval t) := by
  have hs (y : ℝ) : (nonlinearActivation K).derivative.eval y = (localizedSlope K).eval y-1 := by
    have he := ((localizedActivation K).hasDerivAt y).unique (localizedActivation_hasDerivAt K y)
    simp [nonlinearActivation,positiveLocalizedActivation,he]
  intro y z hyz
  dsimp only
  rw [hs,hs,sub_le_sub_iff_right,localizedSlope_eval,localizedSlope_eval]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (localizedKernelMass_pos K).le)
  have hc := (localizedKernel K).continuous
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable (-2) y) (hc.intervalIntegrable y z)
  linarith only [h,intervalIntegral.integral_nonneg_of_forall (μ:=volume) hyz (localizedKernel_nonneg K)]

private theorem difference_average (p : ℝ[X]) (x y : ℝ) :
    (differenceAt x p).eval y = ∫ t in (0:ℝ)..1, p.derivative.eval (x+t*(y-x)) := by
  by_cases hxy : y=x
  · subst y; simp [differenceAt_eval_self]
  have hd (t : ℝ) : HasDerivAt (fun t => x+t*(y-x)) (y-x) t := by
    simpa using (((hasDerivAt_id t).mul_const (y-x)).const_add x)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => (p.hasDerivAt _).comp t (hd t)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Function.comp_apply, zero_mul,add_zero,one_mul,add_sub_cancel,intervalIntegral.integral_mul_const] at H
  have he := congrArg (Polynomial.eval y) (differenceAt_mul_identity x p)
  simp only [eval_mul,eval_sub,eval_X,eval_C] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
  rw [mul_comm _ (y-x),he,H]

/-- The spectral divided difference is monotone in the integration variable,
also across the repeated node. -/
theorem nonlinearActivation_difference_monotone (K : ℕ) (x : ℝ) :
    Monotone (fun y => (differenceAt x (nonlinearActivation K)).eval y) := by
  intro y z h
  dsimp only
  rw [difference_average,difference_average]
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  exact nonlinear_derivative_monotone K (by gcongr; exact ht.1)

/-- Multiplication by the semicircle density removes the endpoint singularity
of the second-kind Chebyshev polynomials uniformly in their order. -/
private theorem weighted_mode_abs (j : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-2:ℝ) 2) :
    |(Chebyshev.U ℝ j).eval (y/2)*semicircleDensity y| ≤ 1/2 := by
  let θ := arccos (y/2)
  have hcos : cos θ = y/2 := cos_arccos (by linarith [hy.1]) (by linarith [hy.2])
  have he : 2*cos θ = y := by rw [hcos]; ring
  have hw := semicircleDensity_two_mul_cos (θ:=θ) (arccos_nonneg _) (arccos_le_pi _)
  change semicircleDensity (2*cos θ) = sin θ / π at hw
  rw [he] at hw
  rw [hw,←hcos,←mul_div_assoc,Chebyshev.U_real_cos,abs_div,abs_of_pos pi_pos]
  exact (div_le_div_of_nonneg_right (abs_sin_le_one _) pi_pos.le).trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.pi_gt_three]))

private theorem derivative_mode_le_one (Q : ℝ[X]) (hmono : Monotone (fun y => Q.eval y))
    (hq : ∀ y ∈ Set.Icc (-2:ℝ) 2, |Q.eval y| ≤ 1) (j : ℕ) :
    |chebCoeff (fun y => Q.derivative.eval y) j| ≤ 1 := by
  have hρ := continuous_semicircleDensity
  have hd (t : ℝ) : 0 ≤ Q.derivative.eval t := (Q.hasDerivAt t).nonneg_of_monotone hmono
  unfold chebCoeff
  rw [integral_mul_semicircleDensity_eq_intervalIntegral]
  apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-2:ℝ) ≤ 2)).trans
  calc
    _ ≤ ∫ y in (-2:ℝ)..2, Q.derivative.eval y * (1/2) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro y hy
      rw [mul_assoc,abs_mul,abs_of_nonneg (hd y)]
      exact mul_le_mul_of_nonneg_left (weighted_mode_abs j hy) (hd y)
    _ = (Q.eval 2-Q.eval (-2))*(1/2) := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Q.hasDerivAt t)
          (Q.derivative.continuous.intervalIntegrable _ _)]
    _ ≤ 1 := by linarith only [(abs_le.mp (hq 2 (by norm_num))).2,
                                 (abs_le.mp (hq (-2) (by norm_num))).1]

/-- A uniform inverse-order bound for each signed location propagator. -/
theorem collisionPropagator_decay (K s : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    |(collisionPropagator K s).eval x| ≤ 4 / ((s:ℝ)+1) := by
  let Q := differenceAt x (nonlinearActivation K)
  have hb := derivative_mode_le_one Q (nonlinearActivation_difference_monotone K x)
    (fun _ => nonlinearActivation_difference_bound K hx)
  have h0 := collisionPropagator_sum_sq_le K {s} hx
  simp only [Finset.sum_singleton] at h0
  have h1 := (sq_le_one_iff_abs_le_one _).mp h0
  rcases s with _ | _ | n
  · norm_num; linarith
  · norm_num; linarith
  rw [collisionPropagator_eval_eq_coeff]
  change |chebCoeff (fun y => Q.eval y) (n+2)| ≤ _
  rw [chebCoeff_derivative_relation]
  apply (abs_sub _ _).trans
  push_cast
  rw [abs_div,abs_div,abs_of_pos (by positivity : 0<(n:ℝ)+2),
    abs_of_pos (by positivity : 0<(n:ℝ)+4)]
  calc
    _ ≤ 1/((n:ℝ)+2) + 1/((n:ℝ)+2) :=
      add_le_add (div_le_div_of_nonneg_right (hb _) (by positivity))
        ((div_le_div_of_nonneg_right (hb _) (by positivity)).trans
          (one_div_le_one_div_of_le (by positivity) (by linarith)))
    _ ≤ _ := by
      rw [←add_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [Nat.cast_nonneg (α:=ℝ) n]

end EllipsoidFitting.Window

end

/-! ## `critical_edge_extension` -/

section

/-! # Degree-independent extension across the critical spectral edge

The Chebyshev extremal property extends an interval bound to a strip of
width inverse degree squared at a fixed multiplicative cost. It applies
to polynomials with signed coefficients, including collision propagators.
-/
open Polynomial
namespace EllipsoidFitting.Window
open Quantitative

private theorem chebyshevT_outer {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    (Chebyshev.T ℝ n).eval x ≤ chebRatio x ^ n := by
  let u := Real.arcosh x
  have hu := Real.arcosh_nonneg hx
  have he : Real.exp u = chebRatio x := Real.exp_arcosh hx
  have hc : Real.cosh u = x := Real.cosh_arcosh hx
  rw [←hc, Chebyshev.T_real_cosh, hc, ←he, ←Real.exp_nat_mul]
  simp only [Int.cast_natCast]
  rw [Real.cosh_eq]
  have hh : -((n:ℝ)*u) ≤ n*u := by have : 0 ≤ (n:ℝ)*u := mul_nonneg (Nat.cast_nonneg n) hu; linarith
  linarith only [Real.exp_le_exp.mpr hh]

/-- The extension factor is at most exp(2S) when N√τ ≤ S. -/
theorem polynomial_bound_critical_edge_of_scale (p : ℝ[X]) (N : ℕ) (hdegree : p.natDegree ≤ N)
    {B τ S : ℝ} (hS : 0 ≤ S) (hB : 0 < B) (hτ : 0 ≤ τ) (hu : τ ≤ 1) (hN : (N:ℝ)*Real.sqrt τ ≤ S)
    (hbound : ∀ x, |x| ≤ 2 → |p.eval x| ≤ B) {x : ℝ} (hx : |x| ≤ 2+τ) :
    |p.eval x| ≤ B*Real.exp (2*S) := by
  have he : 1 ≤ Real.exp (2*S) := Real.one_le_exp (by positivity)
  by_cases hin : |x| ≤ 2
  · exact (hbound _ hin).trans (le_mul_of_one_le_right hB.le he)
  let y := |x|/2
  let a : ℝ := if 0 ≤ x then 2 else -2
  have ha : |a| = 2 := by dsimp [a]; split <;> norm_num
  have hxy : a*y = x := by
    dsimp [a,y]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hy : 1 ≤ y := by dsimp [y]; push Not at hin; linarith
  have hyr : y ≤ 1+τ/2 := by dsimp [y]; linarith
  let P := C B⁻¹ * p.comp (C a * X)
  have hdeg : P.natDegree ≤ N := by
    apply (natDegree_C_mul_le ..).trans
    apply natDegree_comp_le.trans
    simpa using Nat.mul_le_mul hdegree (natDegree_C_mul_le a (X : ℝ[X]))
  have hb (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) : |P.eval t| ≤ 1 := by
    have hab : |a*t| ≤ 2 := by rw [abs_mul,ha]; linarith only [(abs_le.mpr ht : |t| ≤ 1)]
    simp only [P,eval_mul,eval_C,eval_comp,eval_X,abs_mul,abs_inv,abs_of_pos hB]
    exact (inv_mul_le_iff₀ hB).mpr (by simpa using hbound _ hab)
  have hnorm (Q : ℝ[X]) (hQ : Q.natDegree ≤ N)
      (hbQ : ∀ t ∈ Set.Icc (-1:ℝ) 1, |Q.eval t| ≤ 1) :
      Q.eval y ≤ (Chebyshev.T ℝ N).eval y := by
    simpa using Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k:=0) hy
      (degree_le_of_natDegree_le hQ) hbQ
  have hp : |P.eval y| ≤ (Chebyshev.T ℝ N).eval y := abs_le.mpr ⟨by
    have hh := hnorm (-P) (by simpa using hdeg) (fun t ht => by simpa using hb t ht)
    simpa only [eval_neg,neg_le] using hh, hnorm P hdeg hb⟩
  have hr := (chebyshevT_outer hy N).trans (pow_le_pow_left₀
    (zero_le_one.trans (one_le_chebRatio hy)) (chebRatio_monotoneOn hy (show 1 ≤ 1+τ/2 by linarith) hyr) N)
  have htail := (hp.trans hr).trans ((chebRatio_edge_pow_le_exp hτ hu N).trans
    (Real.exp_le_exp.mpr (show 2*(N:ℝ)*Real.sqrt τ ≤ 2*S by linarith only [hN])))
  simp only [P,eval_mul,eval_C,eval_comp,eval_X,hxy,abs_mul,abs_inv,abs_of_pos hB] at htail
  exact (inv_mul_le_iff₀ hB).mp htail

end EllipsoidFitting.Window

end
