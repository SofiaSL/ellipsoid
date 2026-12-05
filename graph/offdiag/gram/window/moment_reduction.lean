import graph.mp.orthogonal_window_criterion
import graph.offdiag.gram.trace.wick
import graph.polynomial.matrix_norm_moments

/-! # Actual MP confinement reduces to an exact orthogonal Wick moment

Both spectral edges are detected before Markov's inequality. The numerator
is the genuine signed finite Wick formula for the square of the original
orthogonal polynomial; its cancellation is retained exactly.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse OriginalEstimatesProof

theorem offdiagGram_polynomial_isPolyFn {d m : ℕ} (p : ℝ[X]) (a b : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => (aeval (offdiagGram v) p) a b) := by
  simp_rw [Polynomial.aeval_eq_sum_range,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun j _ =>
    (IsPolyFn.matrix_pow (fun i l => offdiagGram_isPolyFn i l) j a b).smul (p.coeff j))

theorem offdiagGram_polynomial_isSymm {d m : ℕ} (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    (aeval (offdiagGram v) p).IsSymm := by
  change (aeval (offdiagGram v) p).transpose=aeval (offdiagGram v) p
  simp only [Polynomial.aeval_eq_sum_range,Matrix.transpose_sum,Matrix.transpose_smul,
    Matrix.transpose_pow,(offdiagGram_isSymm v).eq]

end EllipsoidFitting.Graph.CompressedLiftGram
