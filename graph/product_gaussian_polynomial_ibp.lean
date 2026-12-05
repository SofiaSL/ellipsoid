import graph.truncation_variance
import quantitative.decorations
import random_matrix.gaussian
import random_matrix.hermite_contractions
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Product gaussian polynomial ibp

This module collects the following parts, each in its own section:

- `boundary_norm`: Trace-to-norm transfer and the hereditary first-exit boundary
- `pair_linearization`: Exact local vertical Hermite linearization
- `product_gaussian_polynomial_ibp`: Polynomial integration by parts for the literal standard product Gaussian.
-/

/-! ## `boundary_norm` -/

section

/-!
# Trace-to-norm transfer and the hereditary first-exit boundary

Polynomial entries, symmetry and integrability of trace powers are proved for
the actual evaluated signed derivation vector (`evaluate_isPolyFn`,
`evaluate_isSymm`, `evaluate_trace_pow_integrable`), so the trace method
applies to it directly.
-/

open Matrix Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative

theorem evaluate_isPolyFn {d m : ℕ} (f : DerivationTree →₀ ℝ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => evaluate v f i j) := by
  simp only [evaluate, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply IsPolyFn.sum
  intro t ht
  exact ((Cactus.encode t).toShape.matrix_isPolyFn i j).smul (f t)

theorem evaluate_isSymm {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : (evaluate v f).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [evaluate, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(Cactus.encode_matrix_isSymm t v).apply]

theorem evaluate_trace_pow_integrable {d m : ℕ} (f : DerivationTree →₀ ℝ) (k : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => (evaluate v f ^ k).trace)
      (gaussianSample d m) :=
  (IsPolyFn.trace_pow (evaluate_isPolyFn f) k).integrable

end EllipsoidFitting.Graph.ProperRecursion

end

/-! ## `pair_linearization` -/

section

/-!
# Exact local vertical Hermite linearization

These are identities for the actual sample coordinates and source labeling
weights. A fresh pair contraction has leading coefficient m/d² and a terminal
h₂ contraction has leading coefficient 2m/d². Both leave explicit higher
Hermite remainders and an exact correction for already used sample labels.
The identities hold even in dimension zero, using total real division.

The algebra is adapted from commit 0444a4d, Graph/PairLinearization.lean.
It does not bound the norm of any remainder, global collision, inverse tail,
or joint seed diagonal/Woodbury correction.
-/

open scoped BigOperators Classical
open Polynomial

namespace EllipsoidFitting.Graph.PairLinearization

noncomputable def pairRemainder (d : ℕ) (x y : ℝ) : ℝ :=
  (sampleHermite d 2).eval x * (sampleHermite d 2).eval y +
    ((sampleHermite d 2).eval x + (sampleHermite d 2).eval y) / d

/-- The exact product of two coinciding h₁ edge pairs. -/
theorem pair_square (d : ℕ) (x y : ℝ) :
    x ^ 2 * y ^ 2 = 1 / (d : ℝ) ^ 2 + pairRemainder d x y := by
  simp only [pairRemainder, sampleHermite_two, eval_sub, eval_pow, eval_X, eval_C]
  simp only [div_eq_mul_inv ]
  ring

theorem sum_fresh_pair {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (used : Finset (Fin m)) (i j : Fin d) :
    (∑ a ∈ usedᶜ, (v a i) ^ 2 * (v a j) ^ 2) =
      (m : ℝ) / (d : ℝ) ^ 2 +
        (∑ a ∈ usedᶜ, pairRemainder d (v a i) (v a j)) -
        (used.card : ℝ) / (d : ℝ) ^ 2 := by
  have hcard : ((usedᶜ).card : ℝ) + (used.card : ℝ) = m := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using used.card_compl_add_card :
      usedᶜ.card + used.card = m)
  simp_rw [pair_square d]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  linear_combination (1 / (d : ℝ) ^ 2) * hcard

/-- The local pair identity with an arbitrary actual source-labeling weight. -/
theorem pair_labelingWeight (τ : BipartiteShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (s : Fin τ.squares ↪ Fin m)
    (c : Fin τ.circles ↪ Fin d) (i j : Fin d) :
    (∑ a ∈ (Finset.univ.map s)ᶜ,
      (v a i) ^ 2 * (v a j) ^ 2 * τ.labelingWeight v s c) =
      ((m : ℝ) / (d : ℝ) ^ 2) * τ.labelingWeight v s c +
        (∑ a ∈ (Finset.univ.map s)ᶜ, pairRemainder d (v a i) (v a j)) *
          τ.labelingWeight v s c -
        ((τ.squares : ℝ) / (d : ℝ) ^ 2) * τ.labelingWeight v s c := by
  rw [← Finset.sum_mul, sum_fresh_pair]
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  ring

end EllipsoidFitting.Graph.PairLinearization

end

/-! ## `product_gaussian_polynomial_ibp` -/

section

/-! Polynomial integration by parts for the literal standard product Gaussian. -/
open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical ENNReal NNReal

namespace EllipsoidFitting.Graph.GaussianQuadratic

noncomputable def standardGaussian (d : ℕ) : Measure (Fin d  →  ℝ) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

instance standardGaussian_probability (d : ℕ) : IsProbabilityMeasure (standardGaussian d) := by
  unfold standardGaussian
  infer_instance

theorem integrable_polynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Integrable (fun z => MvPolynomial.eval z P) (standardGaussian d) := by
  have heq : (fun z : Fin d  →  ℝ => MvPolynomial.eval z P) =
      fun z => ∑ s ∈ P.support, P.coeff s * ∏ i, z i ^ s i := by
    funext z
    exact MvPolynomial.eval_eq' z P
  rw [heq]
  refine integrable_finsetSum _ fun s _ => ?_
  exact (Integrable.fintype_prod
    (f := fun i (x : ℝ) => x ^ s i) (μ := fun _ : Fin d => gaussianReal 0 1)
    (fun i => gaussian_pow_integrable 1 (s i))).const_mul _

theorem memLp_polynomial_eval_nat {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    MemLp (fun z => MvPolynomial.eval z P) (n : ℝ≥0∞) (standardGaussian d) := by
  have hm : AEStronglyMeasurable (fun z : Fin d  →  ℝ => MvPolynomial.eval z P)
      (standardGaussian d) := P.continuous_eval.measurable.aestronglyMeasurable
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.cast_zero] using memLp_zero_iff_aestronglyMeasurable.mpr hm
  have hi : Integrable (fun z : Fin d  →  ℝ => ‖MvPolynomial.eval z P‖ ^ n)
      (standardGaussian d) := by
    simpa only [map_pow, norm_pow] using (integrable_polynomial_eval (P ^ n)).norm
  apply (integrable_norm_rpow_iff hm (by exact_mod_cast hn) (by simp)).mp
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using hi

private noncomputable def scalarMoment (n : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ n ∂gaussianReal 0 1

private theorem scalarMoment_step (n : ℕ) :
    scalarMoment (n + 1) = (n : ℝ) * scalarMoment (n - 1) := by
  cases n with
  | zero => simp [scalarMoment, integral_id_gaussianReal]
  | succ n =>
    simpa only [scalarMoment, Nat.succ_eq_add_one, Nat.add_sub_cancel,
      NNReal.coe_one, one_mul] using integral_gaussian_pow_add_two (1 : ℝ≥0) n

private theorem eval_monomial_full {d : ℕ} (s : Fin d  →₀ ℕ) (a : ℝ) (z : Fin d  →  ℝ) :
    MvPolynomial.eval z (MvPolynomial.monomial s a) = a * ∏ i, z i ^ s i := by
  rw [MvPolynomial.eval_monomial]
  congr 1
  exact Finsupp.prod_fintype s (fun i n => z i ^ n) (fun i => pow_zero (z i))

private theorem integral_eval_monomial {d : ℕ} (s : Fin d  →₀ ℕ) (a : ℝ) :
    (∫ z, MvPolynomial.eval z (MvPolynomial.monomial s a) ∂standardGaussian d) =
      a * ∏ i, scalarMoment (s i) := by
  simp only [eval_monomial_full, integral_const_mul]
  congr 1
  exact integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ s i)

/-- The derivative is the actual partial derivative of the original polynomial. -/
theorem integral_coordinate_mul_eval {d : ℕ} (i : Fin d)
    (P : MvPolynomial (Fin d) ℝ) :
    (∫ z, z i * MvPolynomial.eval z P ∂standardGaussian d) =
      ∫ z, MvPolynomial.eval z (MvPolynomial.pderiv i P) ∂standardGaussian d := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    have hm : (fun z : Fin d  →  ℝ => z i * MvPolynomial.eval z (MvPolynomial.monomial s a)) =
        fun z => MvPolynomial.eval z (MvPolynomial.monomial (s + Finsupp.single i 1) a) := by
      funext z
      simp only [eval_monomial_full, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
      have hs : (∏ j : Fin d, z j ^ (Finsupp.single i 1) j) = z i := by
        simp [Finsupp.single_apply]
      rw [hs]
      ring
    rw [hm, integral_eval_monomial, MvPolynomial.pderiv_monomial,
      integral_eval_monomial]
    let sp : Fin d →₀ ℕ := s + Finsupp.single i 1
    let sm : Fin d →₀ ℕ := s - Finsupp.single i 1
    change a * (∏ j : Fin d, scalarMoment (sp j)) =
      a * (s i : ℝ) * (∏ j : Fin d, scalarMoment (sm j))
    have ho : (∏ j ∈ Finset.univ.erase i, scalarMoment (sp j)) =
        ∏ j ∈ Finset.univ.erase i, scalarMoment (sm j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [sp, sm, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
        ite_eq_right hji.symm, Nat.add_zero, Nat.sub_zero]
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin d => scalarMoment (sp j))
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j : Fin d => scalarMoment (sm j))
        (Finset.mem_univ i), ho]
    simp only [sp, sm, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [scalarMoment_step]
    ring
  | add P Q hP hQ =>
    have hleft (R : MvPolynomial (Fin d) ℝ) :
        Integrable (fun z => z i * MvPolynomial.eval z R) (standardGaussian d) := by
      have heq : (fun z : Fin d → ℝ =>
          MvPolynomial.eval z ((MvPolynomial.X i : MvPolynomial (Fin d) ℝ) * R)) =
          (fun z => z i * MvPolynomial.eval z R) := by
        funext z
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      rw [← heq]
      exact integrable_polynomial_eval ((MvPolynomial.X i : MvPolynomial (Fin d) ℝ) * R)
    simp only [map_add, mul_add]
    rw [integral_add (hleft P) (hleft Q),
      integral_add (integrable_polynomial_eval (MvPolynomial.pderiv i P))
        (integrable_polynomial_eval (MvPolynomial.pderiv i Q)), hP, hQ]

end EllipsoidFitting.Graph.GaussianQuadratic

end
