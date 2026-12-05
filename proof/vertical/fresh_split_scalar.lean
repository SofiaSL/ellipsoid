import proof.jacobi_kernel_events
import graph.vertical.fresh.split_coefficient_measurable

/-!
# Fresh split scalar

This module collects the following parts, each in its own section:

- `fresh_split_scalar_moment`
- `fresh_split_scalar_maximum`
-/

/-! ## `fresh_split_scalar_maximum` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSourceMoments FreshBoundaryCovariance RadialRowDecoupling
variable {d m Dv T : ℕ}

/-- The supremum power costs no cardinality factor beyond the actual finite
sum of scalar powers. This includes empty index types. -/
theorem pi_norm_pow_le_sum_abs_pow {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (p : ℕ) (hp : 0 < p) :
    ‖f‖^p ≤ ∑i, |f i|^p := by
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    have hf : f = 0 := Subsingleton.elim _ _
    simp [hf,zero_pow hp.ne']
  | inr hi =>
    obtain ⟨i,he⟩ := (IsGreatest.pi_norm f).1
    rw [←he]
    change ‖f i‖^p ≤ _
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j : ι => |f j|^p)
      (fun j _ => pow_nonneg (abs_nonneg (f j)) p) (Finset.mem_univ i)

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end
