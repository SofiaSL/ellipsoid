import graph.vertical.finite.forcing
import graph.vertical.fresh.boundary
import graph.vertical.row.number

/-!
# Boundary

This module collects the following parts, each in its own section:

- `boundary_metadata`
- `boundary_normal_order`
-/

/-! ## `boundary_normal_order` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FreshBoundaryUsedRows
open MPInsertion.GaussianIBP GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof
  FreshBoundaryCovariance PairLinearization
variable {d m : ℕ}

noncomputable def boundaryH2Polynomial (r : Fin m) (i : Fin d) : SamplePoly d m :=
  MvPolynomial.X (r,i)^2-MvPolynomial.C ((d : ℝ)⁻¹)

end EllipsoidFitting.Graph.FreshBoundaryUsedRows

end
