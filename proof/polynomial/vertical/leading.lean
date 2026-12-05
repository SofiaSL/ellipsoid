import proof.polynomial.vertical.propagated_constraints
import proof.polynomial.vertical.derivative.leading
import proof.polynomial.vertical.projected.split
import graph.vertical.used.boundary_words
import proof.polynomial.vertical.fresh.pin_transfer
import proof.polynomial.vertical.feedback
import proof.polynomial.vertical.projected.hessian_energy
import proof.vertical.long_single_ward
import graph.vertical.universal_wrap_differential
import graph.vertical.occupied_receiver_transfer
import graph.vertical.source.boundary_derivatives
import graph.compressed.mp_inverse_identity
import graph.horizontal.mp_signed_graph_telescope
import proof.vertical.long_single_normal
import proof.vertical.long_single_defect_moment
import proof.polynomial.vertical.derivative
import graph.vertical.signed_normal_occupied_high_moment
import proof.polynomial.vertical.double
import proof.polynomial.vertical.column.pin_modes
import proof.vertical.long_single_initial_root_moment
import proof.polynomial.vertical.canonical_lift
import proof.polynomial.vertical.secondary.symm

/-!
# Leading

Positive-depth leading derivative stems on the polynomial witness scale
-/

/-! ## `stem` -/

section

/-! # Positive-depth leading derivative stems on the polynomial witness scale -/
open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.DerivativeFourier.Canonical
open BipartiteShape PatternExpansion InitialSourceDerivative HorizontalSpaceSupport ProperRecursion
  HorizontalMPEvolution InitialRootedWick.SourcePins Quantitative OriginalEstimatesProof Secondary
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.RadialCoefficientTransfer

variable {d m : ℕ}

theorem stem_integrable (H : FramedCombination) (n : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => ‖rscLeadSequence H v n‖^2) (gaussianSample d m) := by
  apply integrable_polynomial_matrix_norm_pow
  cases n with
  | zero => exact rawLead_family_poly H
  | succ n =>
    intro i j
    simp only [rscLeadSequence,familyWrap,framedWrap,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun u _ => ((FramedShape.stem (n+1) (rscLeadFrame H u)).toShape.matrix_isPolyFn i j).smul _)

end EllipsoidFitting.Graph.DerivativeFourier.Canonical

end
