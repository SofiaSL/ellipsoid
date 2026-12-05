import graph.semicircle.recurrence
import Mathlib.Algebra.BigOperators.Ring.Finset
import random_matrix.gaussian
import graph.labeling_isomorphism

/-!
# Semicircle

Concrete polynomials for the compensated semicircle residual
-/

/-! ## `semicircle_polynomial` -/

section

/-!
# Concrete polynomials for the compensated semicircle residual

The polynomial retains the Chebyshev term, the horizontal-chain term, and
the constant mean subtraction before taking a trace power. This is an exact
representation of the centered statistic, without a moment-bound input.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

/-- Polynomial entries of an arbitrary framed graph combination. -/
noncomputable def framedPolynomial (d m : ℕ) (H : FramedCombination) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin m × Fin d) ℝ) :=
  Finsupp.linearCombination ℝ (fun t => t.toShape.matrixPolynomial d m) H

theorem framedPolynomial_eval {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (i l : Fin d) :
    MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2)
      (framedPolynomial d m H i l) = evaluateFramed v H i l := by
  classical
  simp only [framedPolynomial, evaluateFramed, Finsupp.linearCombination_apply,
    Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    MvPolynomial.smul_eval, BipartiteShape.matrixPolynomial_eval]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
