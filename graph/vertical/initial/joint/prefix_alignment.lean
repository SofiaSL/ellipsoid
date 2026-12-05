import graph.vertical.root.single
import graph.horizontal.mp_whole_terminal_bound

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion CompressedLiftGram HorizontalMPEvolution VerticalLongFiniteCoefficients
  MPForcedRecurrence MPInverse WrapTelescope
variable {d m : ℕ}

private theorem actual_initial_primitive (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (n : ℕ) :
    forcingPrimitive (sourceDerivativeInitial H v) (fun _=>0) n=
      (-1 : ℝ)^n • sourceDerivativeInitial H v :=by
  induction n with
  | zero => simp only [forcingPrimitive_zero,pow_zero,one_smul]
  | succ n ih =>
    rw [forcingPrimitive_succ,ih,pow_succ,mul_neg_one,neg_smul,zero_sub]

/-- The actual initial derivative response contains every raw prefix
mode, including its terminal mode. -/
theorem sourceDerivativeInitialRawResponse_eq_prefix (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (T : ℕ) :
    sourceDerivativeInitialRawResponse H v γ T=
      aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ T)
        (sourceDerivativeInitial H v) :=by
  have hsign (j : ℕ) : (-1 : ℝ)^j*(-1 : ℝ)^j=1 :=by
    rw [←mul_pow]
    norm_num
  simp only [sourceDerivativeInitialRawResponse,rawPrimitiveConvolution,actual_initial_primitive,
    map_smul,smul_smul,hsign,one_smul,rawPrimitivePrefixPolynomial,map_sum,LinearMap.sum_apply]
  simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect
    (fun j=>aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ j)
      (sourceDerivativeInitial H v)) (T+1)

end EllipsoidFitting.Graph.VerticalLongNormalOccupied
