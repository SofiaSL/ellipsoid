import proof.vertical.long_single_initial_inverse_reduction
import proof.vertical.long_single
import graph.radial.gaussian
import proof.vertical.long_single_initial_root_moment
import graph.vertical.occupied_receiver_transfer
import graph.vertical.row.number
import graph.vertical.universal_wrap_differential
import graph.fresh_boundary_pair_contractions
import proof.vertical.long_single_initial_split_mp_norm
import proof.vertical.initial_used_column
import graph.vertical.used.boundary_source_transport
import graph.vertical.used.boundary

/-!
# Long single initial used source moment

This module collects the following parts, each in its own section:

- `long_single_initial_radial_correction`
- `long_single_initial_signed_ward`
- `long_single_initial_used_response`
- `long_single_initial_used_source`
- `long_single_initial_used_source_moment`
-/

/-! ## `long_single_initial_used_response` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion
open ProperRecursion VerticalLongNormalOccupied CompressedLiftGram
  MPInsertion.GaussianIBP RadialCoefficientTransfer FreshQuadraticGate
variable {d m : ℕ}

/-- The exact occupied-column coordinates in the initial root, including
the original signed source and natural finite-exclusion factor. -/
noncomputable def initialUsedColumnCoordinates (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ := fun r =>
  ∑τ∈H.support, H τ * initialRootExclusionWeight d τ *
    rootInitialUsedColumnCoordinates τ v r

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `long_single_initial_used_source_moment` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSpaceSupport HomogeneousSourceSlices VerticalLongNormalOccupied
  FreshBoundaryCovariance FreshBoundaryUsedRows GaussianPolynomialEnergy GaussianMehler
  MPInsertion.GaussianIBP UsedBoundaryMoments FreshQuadraticGate InitialInsertion
  VerticalLong.SingleHitDefect DoubleHitMoments
variable {d m Dv T : ℕ}

theorem usedColumnMomentNumerator_slice_le {n : ℕ} (hn : n≤ Dv) :
    usedColumnMomentNumerator (4*n) ≤ ((2 : ℝ)^64*(Dv+2 : ℝ)^5)^2 := by
  let W : ℝ := Dv+2
  have hW : 1≤ W := by dsimp [W]; linarith [Nat.cast_nonneg Dv (α:=ℝ)]
  have h4 : (4*n+4 : ℝ)≤4*W := by
    have hnR : (n : ℝ)≤ Dv := by exact_mod_cast hn
    dsimp [W]
    linarith
  have h1 : (4*n+1 : ℝ)≤4*W := by linarith
  have hbase : 512*(4*n+1 : ℝ)^2+1≤8193*W^2 := by
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ)≤4*n+1) h1 2
    nlinarith [sq_nonneg W]
  change _≤((2 : ℝ)^64*W^5)^2
  unfold usedColumnMomentNumerator freshRowMomentConstant columnOccupancyMomentConstant
  push_cast
  calc
    _≤(2 : ℝ)^40*(4*W)^4*(4*(8193*W^2))*(36*(8193*W^2)^2) := by gcongr
    _≤_ := by
      ring_nf
      gcongr
      norm_num

end EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn

end
