import graph.polynomial.vertical.column_source_fluctuation
import proof.polynomial.vertical.derivative
import proof.polynomial.vertical.scalar.mean
import graph.offdiag.tracefree.diagonal
import proof.polynomial.vertical.scalar.transport
import proof.offdiag_jacobi_series
import quantitative.polynomial
import proof.polynomial.vertical.scalar.endpoint
import proof.polynomial.vertical.column.pin_modes
import proof.polynomial.vertical.fresh.pin_transfer
import proof.polynomial.vertical.projected.split
import proof.polynomial.vertical.feedback
import proof.polynomial.vertical.raw
import graph.vertical.used.boundary_words
import proof.polynomial.vertical.projected.hessian_energy
import proof.vertical.long_single_ward
import graph.vertical.universal_wrap_differential
import graph.vertical.occupied_receiver_transfer
import graph.vertical.source.boundary_derivatives
import graph.compressed.mp_inverse_identity
import graph.horizontal.mp_signed_graph_telescope
import proof.vertical.long_single_normal
import proof.vertical.long_single_defect_moment
import graph.vertical.signed_normal_occupied_high_moment
import proof.polynomial.vertical.double
import proof.vertical.long_single_initial_root_moment
import graph.polynomial.vertical.radial_pin
import graph.mp.series_coefficient_support
import proof.polynomial.vertical.recurrent.radial
import proof.polynomial.vertical.recurrent.prefix_bounds

/-!
# Kernel step

Euclidean norm of the original Schur source and its centered-kernel correction
-/

/-! ## `vector` -/

section

/-! # Euclidean norm of the original Schur source and its centered-kernel correction -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  HorizontalMPEvolution CompressedLiftGram PolynomialDiagonal MPInverse MPForcedRecurrence
  WrapTelescope VerticalLongFiniteCoefficients FreshBoundaryCovariance HorizontalSourceMoments
  RemainingScaffold.VerticalLong.SingleHitDefect ProjectedIdentityRotation
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def directTrialPin {d m : ℕ} (H : FramedCombination) (γ : ℝ) (v : Fin m → Fin d → ℝ) : Fin d → ℝ :=
  (traceFreeDiagonalCoordinates v)ᵀ *ᵥ directSourceWeight H (verticalDiagonalPolynomial (d:=d) γ) v

end EllipsoidFitting.Quantitative.polynomialWitness

end
