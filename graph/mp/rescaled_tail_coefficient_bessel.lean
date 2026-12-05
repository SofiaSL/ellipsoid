import graph.mp.divided_difference_square
import graph.horizontal.mp_signed_graph_telescope
import graph.finite.mp.logarithmic_ratio
import graph.mp.orthogonal_window_criterion
import graph.finite.mp.even_cyclic_detector_bound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import graph.mp.series_coefficient_support
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Rescaled tail coefficient bessel

This module collects the following parts, each in its own section:

- `finite_rescaled_square_bound`: Cap-independent square moments for the actual finite-feature MP law. The source polynomial keeps its original aspect parameter; its argument is rescaled, and the MP aspect becomes γ/a exactly.
- `rescaled_tail_coefficient_bessel`: The rescaled independent-gap response has the exact clean-pair weight aγ. The ordinary polynomial coefficient functional retains all its signs and the polynomial keeps its original aspect.
-/

/-! ## `finite_rescaled_square_bound` -/

section

/-! Cap-independent square moments for the actual finite-feature MP
law. The source polynomial keeps its original aspect parameter; its
argument is rescaled, and the MP aspect becomes γ/a exactly. -/
open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

theorem scaled_mp_scalar_window {a γ x : ℝ} (ha : 0< a) (ha1 : a≤1)
    (hdef : 1-a≤1/2000) (hγ : 1/4≤γ)
    (hx : |x-(1+γ/a)|≤2*Real.sqrt (γ/a)) :
    |a*x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ):=by
  have hγ0 : 0≤γ:=by linarith
  have hν : 0≤γ/a:=div_nonneg hγ0 ha.le
  have he : (a*Real.sqrt (γ/a))^2=a*γ:=by
    rw [mul_pow,Real.sq_sqrt hν]
    field_simp [ne_of_gt ha]
  have hs : a*Real.sqrt (γ/a)≤ Real.sqrt γ:=by
    apply (sq_le_sq₀ (mul_nonneg ha.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [he,Real.sq_sqrt hγ0]
    exact mul_le_of_le_one_left hγ0 ha1
  have hhalf : (1/2 : ℝ)≤ Real.sqrt γ:=by
    nlinarith [Real.sq_sqrt hγ0,Real.sqrt_nonneg γ]
  have hid : a*x-(1+γ)=a*(x-(1+γ/a))+(a-1):=by
    field_simp [ne_of_gt ha]
    ring
  calc
    _≤ a*|x-(1+γ/a)|+(1-a):=by
      rw [hid]
      simpa only [abs_mul,abs_of_pos ha,abs_of_nonpos (show a-1≤0 by linarith),neg_sub]
        using abs_add_le (a*(x-(1+γ/a))) (a-1)
    _≤ a*(2*Real.sqrt (γ/a))+(1-a):=add_le_add (mul_le_mul_of_nonneg_left hx ha.le) (le_rfl)
    _≤2*Real.sqrt γ*(1001/1000 : ℝ):=by nlinarith only [hs,hhalf,hdef]

theorem mpMomentFunctional_rescaled_square_le {a γ B : ℝ}
    (ha : 0< a) (ha1 : a≤1) (hdef : 1-a≤1/2000)
    (hγ : 1/4≤γ) (hν1 : γ/a≤1) (_hB0 : 0≤ B)
    (p : ℝ[X])
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    mpMomentFunctional (γ/a) ((p.comp (C a*X))^2)≤ B^2:=by
  have hν : 0≤γ/a:=div_nonneg (by linarith) ha.le
  apply mpMomentFunctional_square_le_of_finite_jacobi_bound hν
  intro N
  have hself : IsSelfAdjoint (mpFiniteJacobi N (γ/a)):=
    (Matrix.isHermitian_iff_isSymm.mpr (mpFiniteJacobi_isSymm N (γ/a))).isSelfAdjoint
  rw [←cfc_polynomial _ _ hself]
  apply QFBound_cfc (mpFiniteJacobi_isSymm N (γ/a))
  intro x hx
  have hband:=spectrum_abs_sub_le_of_shifted_qfBound (mpFiniteJacobi_window N hν hν1) hx
  have hp:=hB (a*x) (scaled_mp_scalar_window ha ha1 hdef hγ hband)
  have hp2 : |p.eval (a*x)|^2≤ B^2:=pow_le_pow_left₀ (abs_nonneg _) hp 2
  simpa only [eval_pow,eval_comp,eval_mul,eval_C,eval_X,abs_pow] using hp2

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `rescaled_tail_coefficient_bessel` -/

section

/-! The rescaled independent-gap response has the exact clean-pair
weight aγ. The ordinary polynomial coefficient functional retains all
its signs and the polynomial keeps its original aspect. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

theorem mpSeriesCoefficientFunctional_rescale (p : ℝ[X]) (S : PowerSeries ℝ)
    {a : ℝ} (ha : a≠0) :
    mpSeriesCoefficientFunctional p (PowerSeries.rescale a S)=
      mpSeriesCoefficientFunctional (p.comp (C a*X)) S:=by
  simp only [mpSeriesCoefficientFunctional,natDegree_comp,natDegree_C_mul_X a ha,
    Nat.mul_one,comp_C_mul_X_coeff,PowerSeries.coeff_rescale]
  apply Finset.sum_congr rfl
  intro k _
  ring

end EllipsoidFitting.Graph.MPInverse

end
