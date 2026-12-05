import proof.vertical.long_single
import proof.vertical.fresh_split
import proof.seed.trace_bound
import proof.family_events

/-!
# Jacobi kernel events

This module collects the following parts, each in its own section:

- `finite_average_moment_tail`
- `selected_gaussian_quadratic_moment`
- `measurable_qf_gate`
- `jacobi_kernel_events`
-/

/-! ## `measurable_qf_gate` -/

section

open Matrix MeasureTheory Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
variable {n : ℕ}

/-- The quadratic-form gate is a closed set of matrices, including its
symmetry requirement. This does not require the matrix-valued map to be continuous. -/
theorem isClosed_qfBound_set (r : ℝ) : IsClosed {A : Mat n | QFBound A r} := by
  have he : {A : Mat n | QFBound A r}=
      {A : Mat n | Aᵀ=A} ∩
        ⋂x : Fin n → ℝ,{A : Mat n | |x ⬝ᵥ (A*ᵥx)|≤ r*(x ⬝ᵥx)} := by
    ext A
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,QFBound,Matrix.IsSymm]
  rw [he]
  apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_id)
  apply isClosed_iInter
  intro x
  apply isClosed_le _ continuous_const
  change Continuous (fun A : Mat n=>|∑i,x i*(∑j,A i j*x j)|)
  fun_prop

theorem measurableSet_qfBound {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Mat n) (hA : Measurable A) (r : ℝ) :
    MeasurableSet {x | QFBound (A x) r} :=
  hA (isClosed_qfBound_set r).measurableSet

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end
