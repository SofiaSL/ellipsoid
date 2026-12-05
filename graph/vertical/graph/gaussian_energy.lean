import graph.vertical.gaussian.gradient_smoothing
import graph.vertical.original_source_ibp
import graph.hermite_geometry

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.GaussianGraphEnergy
open GaussianPolynomialEnergy MPInsertion.GaussianIBP

theorem sampleHermite_numberOperator (d n : ℕ) :
    X * (sampleHermite d n).derivative -
      C ((d : ℝ)⁻¹) * (sampleHermite d n).derivative.derivative =
      C (n : ℝ) * sampleHermite d n := by
  cases n with
  | zero => simp only [sampleHermite_zero, derivative_one, mul_zero, derivative_zero,
      sub_zero, Nat.cast_zero, C_0, zero_mul]
  | succ n =>
    rw [sampleHermite_derivative]
    simp only [Nat.add_one_sub_one, derivative_mul, derivative_C, zero_mul, zero_add]
    calc
      _ = C (n + 1 : ℝ) * (X * sampleHermite d n -
          C ((d : ℝ)⁻¹) * (sampleHermite d n).derivative) := by
        push_cast
        ring
      _ = _ := by rw [← sampleHermite_raising]; simp only [Nat.cast_add, Nat.cast_one]

theorem pderiv_aeval_X {d m : ℕ} (i j : Fin m × Fin d) (p : ℝ[X]) :
    MvPolynomial.pderiv j (aeval (MvPolynomial.X i : SamplePoly d m) p) =
      if j = i then aeval (MvPolynomial.X i : SamplePoly d m) p.derivative else 0 := by
  rw [Derivation.map_aeval]
  by_cases h : j = i
  · subst j
    simp only [MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, ite_true]
  · have hi : i ≠ j := Ne.symm h
    simp only [MvPolynomial.pderiv_X_of_ne hi, smul_zero, ite_eq_right h]

theorem pderiv_prod_eq_zero {d m : ℕ} {I : Type*} (s : Finset I)
    (f : I → SamplePoly d m) (i : Fin m × Fin d)
    (h : ∀a∈s, MvPolynomial.pderiv i (f a) = 0) :
    MvPolynomial.pderiv i (∏a∈s, f a) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, MvPolynomial.pderiv_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul,
      h a (Finset.mem_insert_self a s), ih (fun b hb => h b (Finset.mem_insert_of_mem hb))]
    simp only [zero_mul, mul_zero, add_zero]

end EllipsoidFitting.Graph.GaussianGraphEnergy
