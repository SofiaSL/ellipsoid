import random_matrix.trace_method
import proof.radial.matrix_stein_moment_bound
import graph.radial.gaussian_concrete_stein
import graph.radial.gaussian
import proof.jacobi_kernel_events

/-!
# Conditional matrix tail

This module collects the following parts, each in its own section:

- `matrix_trace_tail`
- `gaussian_matrix_moment`
- `gaussian_raw_matrix_tail`
- `conditional_matrix_tail`
-/

/-! ## `gaussian_matrix_moment` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
open RadialGaussianStein

/-- A matrix series with fixed coefficients and the genuine, bounded Gaussian
radial Stein coefficient. The matrix size need not equal the row dimension. -/
noncomputable def concreteRadialMatrixSeries {d m n : ℕ} (A : Fin m → Mat n)
    (x : Fin m → Fin d → ℝ) : Mat n :=
  matrixSeries A (fun i=>concreteRadialZeta d (x i))

theorem concreteRadialMatrixSeries_isSymm {d m n : ℕ}
    (A : Fin m → Mat n) (hA : ∀i,(A i).IsSymm) (x : Fin m → Fin d → ℝ) :
    (concreteRadialMatrixSeries A x).IsSymm := matrixSeries_isSymm A hA _

theorem integrable_concreteRadialMatrixSeries_trace {d m n : ℕ}
    (hd : 0< d) (A : Fin m → Mat n) (q : ℕ) :
    Integrable (fun x : Fin m → Fin d → ℝ=>(concreteRadialMatrixSeries A x^q).trace)
      (gaussianSample d m) := by
  obtain ⟨B,K,hB,hK,hbound⟩ := exists_concreteRadialStein_uniform_bounds
  exact integrable_bounded_scalar_comp (concreteRadialZeta_measurable d)
    (fun x=>(hbound d (by omega) x).1)
    (F:=fun u=>((matrixSeries A u)^q).trace) (by fun_prop) _

/-- Actual Gaussian matrix moments with a single dimension-independent constant.
The matrices A are fixed; independence from the sampled rows is built into this
statement, not inferred from any rowwise invariance property. -/
theorem exists_concreteRadialMatrixSeries_moment_bound :
    ∃K : ℝ, 0< K ∧ ∀(d m n : ℕ), 0< d → ∀(A : Fin m → Mat n),
      (∀i,(A i).IsSymm) → ∀ν : ℝ, 0≤ν → QFBound (∑i,(A i)^2) ν → ∀q : ℕ,
      (∫x : Fin m → Fin d → ℝ,(concreteRadialMatrixSeries A x^(2*q)).trace
        ∂gaussianSample d m) ≤
      (n : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q := by
  obtain ⟨B,K,hB,hK,hbound⟩ := exists_concreteRadialStein_uniform_bounds
  refine ⟨K,hK,?_⟩
  intro d m n hd A hA ν hν hVariance q
  let s : BoundedSteinPair (gaussianPoint d) := {
    value := concreteRadialZeta d
    weight := concreteRadialEta d
    measurable_value := concreteRadialZeta_measurable d
    measurable_weight := concreteRadialEta_measurable d
    bound := B
    value_bound := fun x=>(hbound d (by omega) x).1
    variance := K/(d : ℝ)
    variance_nonneg := by positivity
    weight_bound := fun x=>(hbound d (by omega) x).2
    identity := integral_concreteRadialStein d hd }
  exact integral_trace_even_le s A hA hν hVariance q

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end
