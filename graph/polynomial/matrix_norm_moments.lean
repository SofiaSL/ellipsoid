import graph.mp.divided_difference_square
import graph.backtrack_leading_covariance
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Matrix norm moments

Actual polynomial matrix norm moments are integrable
-/

/-! ## `matrix_norm_moments` -/

section

/-! # Actual polynomial matrix norm moments are integrable -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting

/-- Polynomial coordinate statistics are continuous in the finite sample. -/
theorem IsPolyFn.continuous {d m : ℕ} {f : (Fin m → Fin d → ℝ) → ℝ}
    (hf : IsPolyFn f) : Continuous f := by
  obtain ⟨P,hP⟩ := hf
  have hc : Continuous (fun v : Fin m → Fin d → ℝ =>
      MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) P) :=
    P.continuous_eval.comp (by fun_prop)
  convert hc using 1
  funext v
  exact hP v

namespace Graph.OriginalEstimatesProof

/-- Alternating the actual matrix with its transpose converts its norm
moment into a symmetric trace, including nonsymmetric collision sectors. -/
theorem norm_four_mul_le_trace_mul_transpose {d q : ℕ} (A : Mat d) (hq : 0 < q) :
    ‖A‖^(4*q) ≤ ((A*A.transpose)^(2*q)).trace := by
  have ht := Matrix.l2_opNorm_conjTranspose A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at ht
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self A.transpose
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose,ht] at hh
  have hb := norm_even_le_symmetric_trace (Matrix.isSymm_mul_transpose_self A) hq
  rw [hh,← pow_two,← pow_mul] at hb
  convert hb using 1
  congr 1
  omega

/-- The operator norm topology agrees with the finite entry topology. -/
theorem continuous_polynomial_matrix {d m n : ℕ}
    (A : (Fin m → Fin d → ℝ) → Mat n)
    (hA : ∀ i l, IsPolyFn (fun v => A v i l)) : Continuous A :=
  continuous_pi (fun i => continuous_pi (fun l => (hA i l).continuous))

/-- No moment-existence assumption is needed for the norm of an actual
entrywise-polynomial Gaussian matrix. -/
theorem integrable_polynomial_matrix_norm_four_mul {d m n q : ℕ}
    (A : (Fin m → Fin d → ℝ) → Mat n)
    (hA : ∀ i l, IsPolyFn (fun v => A v i l)) (hq : 0 < q) :
    Integrable (fun v => ‖A v‖^(4*q)) (gaussianSample d m) := by
  have hprod (i l : Fin n) : IsPolyFn (fun v => (A v*(A v).transpose) i l) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ (fun c _ => (hA i c).mul (hA l c))
  have htrace := (IsPolyFn.trace_pow hprod (2*q)).integrable
  apply htrace.mono' ((continuous_polynomial_matrix A hA).norm.pow _).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun v => by
    change ‖‖A v‖^(4*q)‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact norm_four_mul_le_trace_mul_transpose (A v) hq)

/-- Every lower integer norm moment exists as well. -/
theorem integrable_polynomial_matrix_norm_pow {d m n : ℕ}
    (A : (Fin m → Fin d → ℝ) → Mat n)
    (hA : ∀ i l, IsPolyFn (fun v => A v i l)) (p : ℕ) :
    Integrable (fun v => ‖A v‖^p) (gaussianSample d m) := by
  have hh := integrable_polynomial_matrix_norm_four_mul A hA (Nat.succ_pos p)
  have hhR : Integrable (fun v => ‖A v‖^((4*(p+1) : ℕ) : ℝ)) (gaussianSample d m) := by
    simpa only [Real.rpow_natCast] using hh
  have hlo := integrable_norm_rpow_of_le (continuous_polynomial_matrix A hA).aestronglyMeasurable
    (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    (Nat.cast_nonneg (4*(p+1)) : (0 : ℝ) ≤ (4*(p+1) : ℕ))
    (show (p : ℝ) ≤ (4*(p+1) : ℕ) by exact_mod_cast (by omega : p ≤ 4*(p+1))) hhR
  simpa only [Real.rpow_natCast] using hlo

end Graph.OriginalEstimatesProof
end EllipsoidFitting

end
