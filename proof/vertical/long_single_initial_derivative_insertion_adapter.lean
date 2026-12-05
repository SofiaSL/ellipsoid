import proof.radial.conditional_matrix_moment
import proof.vertical.long_single_initial_split_mp_norm
import proof.vertical.long_single_defect_moment
import proof.vertical.long_single_image_probability
import proof.vertical.long_masked_creation_moment
import proof.vertical.long_single_created_family_mass
import graph.vertical.tail_variance
import proof.vertical.long_double_decomposition
import proof.vertical.long_single_ward
import proof.vertical.fresh_split
import model.basic
import graph.construction_parameters
import Mathlib.Analysis.Complex.ExponentialBounds
import proof.vertical.fresh_split_scalar
import proof.jacobi_kernel_events
import graph.radial.gaussian
import proof.vertical.long_single_initial_used_source_moment
import graph.vertical.initial.derivative.terminal
import graph.vertical.used.boundary_source_transport
import proof.vertical.long_single_initial_inverse_reduction
import proof.vertical.long_single_initial_root_moment
import graph.vertical.inverse.receiver
import graph.offdiag.lift
import proof.common
import proof.seed.middle
import proof.dual

/-!
# Long single initial derivative insertion adapter

This module collects the following parts, each in its own section:

- `fresh_split_radial_moment`
- `long_single_initial_split_bad_comparison`
- `long_single_initial_split_good_moment`
- `long_single_initial_average_bounded_tail`
- `long_single_initial_average_radial_tail`
- `long_single_initial_radial_correction_adapter`
- `long_single_initial_used_tail`
- `long_single_initial_derivative_insertion_adapter`
-/

/-! ## `long_single_initial_split_bad_comparison` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open FreshQuadraticGate RadialRowDecoupling ProperRecursion
  CompressedLiftGram RadialGaussianStein
variable {d m : ℕ}

/-- A norm bound for a symmetric real matrix gives the original quadratic-form
bound, including the empty matrix convention. -/
theorem qfBound_of_symmetric_operatorNorm {n : ℕ} {M : Mat n} {R : ℝ}
    (hM : M.IsSymm) (hR : ‖M‖ ≤ R) : QFBound M R := by
  by_cases hn : n = 0
  · subst n
    refine ⟨hM,?_⟩
    intro x
    simp
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have hsa : IsSelfAdjoint M := (isHermitian_iff_isSymm.mpr hM).isSelfAdjoint
  have h : QFBound (cfc (id : ℝ → ℝ) M) R := QFBound_cfc hM fun x hx => by
    simpa only [id_eq,Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hx).trans hR
  simpa only [cfc_id ℝ M hsa] using h

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end
