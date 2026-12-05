import graph.vertical.gram_column_number
import graph.vertical.occupied_receiver_transfer
import graph.vertical.row.number
import graph.vertical.universal_wrap_differential
import graph.fresh_boundary_pair_contractions
import graph.vertical.signed_normal_occupied_high_moment
import graph.vertical.used.boundary_source_transport

/-!
# Long single occupied branch moments

This module collects the following parts, each in its own section:

- `long_single_number_kernel`
- `long_single_number_ward`
- `long_single_occupied_source`
- `long_single_occupied_rows`
- `long_single_occupied_fields`
- `long_single_occupied_branches`
- `long_single_occupied_branch_moments`
-/

/-! ## `long_single_occupied_source` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof

variable {d m : ℕ}

noncomputable def signedOccupiedSourceMatrix (H : FramedCombination) (r : Fin m) :
    PolyMat (Fin m × Fin d) d :=
  ∑τ∈H.support, H τ • occupiedSourceMatrixPolynomial τ r

theorem signedOccupiedSourceMatrix_eq_quarter_rowNumber (H : FramedCombination)
    (hH : ∀τ∈H.support, τ.DegreeFourRows) (r : Fin m) :
    signedOccupiedSourceMatrix (d:=d) H r=
      (1/4 : ℝ) • rowNumberPolyMatrix r (framedPolynomial d m H) := by
  simp only [signedOccupiedSourceMatrix, framedPolynomial, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [rowNumber_source_matrix τ (hH τ hτ) r]
  module

theorem signedOccupiedSourceMatrix_row_degree (H : FramedCombination)
    (hH : ∀τ∈H.support, τ.DegreeFourRows) (r : Fin m) (a j : Fin d) :
    rowNumberOperator r (signedOccupiedSourceMatrix H r a j)=
      (4 : ℝ) • signedOccupiedSourceMatrix H r a j := by
  have he := congrArg (fun K : PolyMat (Fin m × Fin d) d => K a j)
    (show rowNumberPolyMatrix r (signedOccupiedSourceMatrix H r)=
      (4 : ℝ) • signedOccupiedSourceMatrix H r from by
        simp only [signedOccupiedSourceMatrix, map_sum, map_smul]
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro τ hτ
        rw [rowNumber_occupiedSourceMatrix τ (hH τ hτ) r]
        module)
  simpa only [rowNumberPolyMatrix_apply, Matrix.smul_apply] using he

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
