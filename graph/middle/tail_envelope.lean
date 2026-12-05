import graph.horizontal.stem_proper_expansion
import graph.offdiag.graph_terminal_decay
import graph.cyclic_bool_cut_count
import graph.graph.isotropy
import graph.horizontal.norm_deficit
import graph.horizontal.scaling
import linalg.psd
import model.basic
import graph.construction_parameters
import graph.coefficient_bounds
import graph.mp.long_cap_label_room
import graph.overlap.dimension_bound
import graph.overlap.rough_count
import Mathlib.Algebra.Order.Field.GeomSum
import graph.variance.seminorm

/-!
# Tail envelope

This module collects the following parts, each in its own section:

- `source_variance`
- `tail_envelope`
-/

/-! ## `source_variance` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.MiddleTailSourceVariance
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  HorizontalStemExpansion CompressedLiftGram VerticalMPCollision
  WrapTelescope

theorem abs_trace_le_of_qfBound {d : ℕ} {X : Mat d} {R : ℝ}
    (hX : QFBound X R) : |X.trace| ≤ (d : ℝ) * R := by
  have hdiag (i : Fin d) : |X i i| ≤ R := by
    simpa [Matrix.mulVec_single, dotProduct, Pi.single_apply] using
      hX.2 (Pi.single i 1)
  calc
    _ ≤ ∑ i : Fin d, |X i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, R := Finset.sum_le_sum (fun i _ => hdiag i)
    _ = _ := by simp

theorem norm_le_of_qfBound {d : ℕ} {X : Mat d} {R : ℝ}
    (hX : QFBound X R) (hR : 0 ≤ R) : ‖X‖ ≤ R := by
  have hs : IsSelfAdjoint X := (Matrix.isHermitian_iff_isSymm.mpr hX.1).isSelfAdjoint
  rw [← cfc_id ℝ X hs]
  exact norm_cfc_le hR (fun x hx => by
    simpa only [id_eq, Real.norm_eq_abs] using
      abs_le.mpr (spectrum_subset_Icc_of_QFBound hX hx))

theorem frob_le_dim_of_qfBound {d : ℕ} {X : Mat d} {R : ℝ}
    (hX : QFBound X R) (hR : 0 ≤ R) : frobInner X X ≤ (d : ℝ) * R ^ 2 :=
  (frobInner_self_le_dim_mul_opNorm_sq X).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_qfBound hX hR) 2)
      (Nat.cast_nonneg d))

end EllipsoidFitting.Graph.MiddleTailSourceVariance

end
