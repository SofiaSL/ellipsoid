import linalg.duality
import graph.offdiag.schur.projected_deficit_decomposition
import graph.offdiag.graph_terminal_decay
import graph.horizontal.source
import model.basic
import graph.construction_parameters
import graph.offdiag.gram.window.moment_reduction

/-! A single polynomial in the genuine offdiagonal Gram suffices for the
centered compression. The replacement keeps its true endpoint H₂ factors
and its exact zero action on the scalar coordinate direction. -/
open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse
variable {d m : ℕ}

noncomputable def traceFreeDiagonalSchurPolynomialKernel (v : Fin m→ Fin d→ℝ)
    (p : ℝ[X]) : Mat d:=
  (traceFreeDiagonalCoordinates v)ᵀ*aeval (offdiagGram v) p*traceFreeDiagonalCoordinates v

theorem traceFreeDiagonalSchurPolynomialKernel_isSymm (v : Fin m→ Fin d→ℝ) (p : ℝ[X]) :
    (traceFreeDiagonalSchurPolynomialKernel v p).IsSymm:=by
  change ((traceFreeDiagonalCoordinates v)ᵀ*aeval (offdiagGram v) p*
    traceFreeDiagonalCoordinates v)ᵀ=_
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    (offdiagGram_polynomial_isSymm v p).eq]
  simp only [traceFreeDiagonalSchurPolynomialKernel,Matrix.mul_assoc]

end EllipsoidFitting.Graph.CompressedLiftGram
