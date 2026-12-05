import graph.vertical.gaussian.linear_hilbert_moment
import graph.gaussian.centered_quadratic_moment
import Mathlib.Analysis.Convex.Jensen
import graph.vertical.gaussian.pair_polynomial_integrability

/-!
# Pair collision probability

This module collects the following parts, each in its own section:

- `quadratic_variance`
- `product_quadratic_energy`
- `product_quadratic_moment`
- `pair_collision_probability`
-/

/-! ## `quadratic_variance` -/

section

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal ENNReal
namespace EllipsoidFitting.Graph.GaussianProductQuadratic
open GaussianLinearHilbertMoment GaussianQuadratic

variable {n : ℕ}

noncomputable def centeredQuadraticVariance (ν : ℝ≥0) (A : Mat n) (x : Fin n→ℝ) : ℝ :=
  x ⬝ᵥ (A*ᵥx)-(ν : ℝ)*A.trace

theorem integrable_centeredQuadraticVariance_pow (ν : ℝ≥0) (A : Mat n) (q : ℕ) :
    Integrable (fun x=>centeredQuadraticVariance ν A x^q) (iidGaussian (Fin n) ν) := by
  let P : MvPolynomial (Fin n) ℝ :=
    (∑i : Fin n,MvPolynomial.X i*linearPolynomial (A i))-
      MvPolynomial.C ((ν : ℝ)*A.trace)
  have he (x : Fin n→ℝ) : MvPolynomial.eval x P=centeredQuadraticVariance ν A x := by
    simp only [P,map_sub,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,
      eval_linearPolynomial,centeredQuadraticVariance,dotProduct,Matrix.mulVec]
  simpa only [map_pow,he] using integrable_iid_polynomial_eval ν (P^q)

theorem integral_abs_centeredQuadraticVariance_even_le (ν : ℝ≥0) (A : Mat n)
    (hA : A.IsSymm) (q : ℕ) :
    (∫x,|centeredQuadraticVariance ν A x|^(2*q) ∂iidGaussian (Fin n) ν)≤
      (4*(q : ℝ))^(2*q)*(ν : ℝ)^(2*q)*(frobInner A A)^q := by
  have he (x : Fin n→ℝ) :
      centeredQuadraticVariance ν A (Real.sqrt (ν : ℝ) •x)=
        (ν : ℝ)*centeredQuadratic A x := by
    unfold centeredQuadraticVariance centeredQuadratic
    simp only [Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    rw [←mul_assoc,←sq,Real.sq_sqrt ν.coe_nonneg]
    ring
  rw [iidGaussian_eq_map_sqrt (Fin n) ν,
    integral_map (by fun_prop) (by unfold centeredQuadraticVariance; fun_prop)]
  simp_rw [he,abs_mul,abs_of_nonneg ν.coe_nonneg,mul_pow]
  rw [integral_const_mul]
  have hm:=integral_abs_centeredQuadratic_pow_even_le A hA q
  change (ν : ℝ)^(2*q)*(∫x,|centeredQuadratic A x|^(2*q) ∂standardGaussian n)≤_
  exact (mul_le_mul_of_nonneg_left hm (pow_nonneg ν.coe_nonneg _)).trans_eq (by ring)

end EllipsoidFitting.Graph.GaussianProductQuadratic

end
