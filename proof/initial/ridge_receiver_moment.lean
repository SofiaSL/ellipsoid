import graph.vertical.tail_variance
import graph.vertical.angular.matrix_insertion
import graph.vertical.triple_creation_occupied
import graph.vertical.inverse.receiver
import graph.mp.long_cap_label_room
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import proof.vertical.long_single_initial_derivative_insertion_adapter
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.lifted_inverse_energy_event
import graph.vertical.gaussian.linear_hilbert_moment
import graph.offdiag.lift
import graph.vertical.initial.derivative.divergence
import graph.offdiag.gram.tight_window
import graph.original.estimates_budgets
import graph.vertical.finite.forcing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import graph.vertical.fresh.boundary_unrestricted_response
import graph.vertical.receiver_leave_one_row
import graph.vertical.physical.feature_moments
import graph.vertical.fresh.split_coefficient_measurable
import proof.jacobi_kernel_events
import proof.family_events

/-!
# Ridge receiver moment

This module collects the following parts, each in its own section:

- `ridge_global_moment`
- `ridge_bad_window`
- `ridge_receiver_ward`
- `ridge_receiver_moment`
-/

/-! ## `ridge_global_moment` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP PhysicalColumnLeverage MPInverse
  VerticalInverse GaussianLinearHilbertMoment MiddleTailSourceVariance
  GaussianPolynomialEnergy OriginalEstimatesProof.CorePhysical
variable {d m : ℕ}

theorem integral_mul_le_of_square_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f g : Ω→ℝ} {A B : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf0 : ∀x,0≤ f x) (hg0 : ∀x,0≤ g x)
    (hfi : Integrable (fun x=>f x^2) μ) (hgi : Integrable (fun x=>g x^2) μ)
    (hA : 0≤ A) (hB : 0≤ B)
    (hfa : (∫x,f x^2 ∂μ)≤ A^2) (hgb : (∫x,g x^2 ∂μ)≤ B^2) :
    (∫x,f x*g x ∂μ)≤ A*B := by
  have hfm : MemLp f (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hf).mpr hfi
  have hgm : MemLp g (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hg).mpr hgi
  have hh:=integral_mul_le_Lp_mul_Lq_of_nonneg
    (by norm_num [Real.holderConjugate_iff] : (2 : ℝ).HolderConjugate 2)
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hfm hgm
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at hh
  exact hh.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hA,hfa⟩)
    (Real.sqrt_le_iff.mpr ⟨hB,hgb⟩) (Real.sqrt_nonneg _) hA)

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end
