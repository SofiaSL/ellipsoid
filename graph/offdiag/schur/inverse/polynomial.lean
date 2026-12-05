import linalg.duality
import graph.offdiag.schur.full_error_lift_energy
import graph.offdiag.schur.tracefree_lift_energy
import graph.offdiag.schur.polynomial.replacement

/-!
# Polynomial

This module collects the following parts, each in its own section:

- `polynomial_source_energy`
- `polynomial_kernel_transfer`
-/

/-! ## `polynomial_source_energy` -/

section

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse NonrootSourceSurrogate
variable {d m : ℕ}

/-- Exact actual feature norm bound used by the source transfer. -/
theorem traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2
    (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2) :
    ‖(traceFreeDiagonalCoordinates v)ᵀ‖^2 ≤ 2 := by
  rw [realMatrix_l2_opNorm_transpose]
  calc
    _ ≤ ‖centeredSquareCoordinates v‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (traceFreeDiagonalCoordinates_norm_le hd v) 2
    _=‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖ :=
      (realMatrix_l2_opNorm_transpose_mul_self _).symm
    _ ≤ 2 := hH2

end EllipsoidFitting.Graph.CompressedLiftGram

end
