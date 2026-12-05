import proof.radial.conditional_matrix_tail
import proof.dual
import graph.polynomial.matrix_norm_moments
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.initial.source.row_pruning
import graph.projected.identity
import graph.middle.tail_envelope
import graph.offdiag.gram.actual.mp_window
import graph.h2.covariance

/-!
# Projection obstruction probability

This module collects the following parts, each in its own section:

- `independent_moment_transfer`
- `projection_obstruction_probability`: A lower bound on the size of the projected identity in a Gaussian sample
-/

/-! ## `independent_moment_transfer` -/

section

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

/-- A nonnegative jointly measurable statistic of independent variables inherits
both integrability and a uniform bound on its section integrals. -/
theorem integrable_integral_le_of_indepFun_section
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ)
    (f : α × β → ℝ) (hf : Measurable f) (hnon : ∀z,0 ≤ f z) {C : ℝ}
    (hsecI : ∀a,Integrable (fun ω=>f (a,Y ω)) μ)
    (hsec : ∀a,(∫ω,f (a,Y ω) ∂μ) ≤ C) :
    Integrable (fun ω=>f (X ω,Y ω)) μ ∧
      (∫ω,f (X ω,Y ω) ∂μ) ≤ C := by
  have hmap : μ.map (fun ω=>(X ω,Y ω))=(μ.map X).prod (μ.map Y) :=
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hSectionMeas (a : α) : Measurable (fun y=>f (a,y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hI (a : α) : Integrable (fun y=>f (a,y)) (μ.map Y) :=
    (integrable_map_measure (hSectionMeas a).aestronglyMeasurable hY.aemeasurable).mpr (hsecI a)
  have hE (a : α) : (∫y,f (a,y) ∂μ.map Y) ≤ C := by
    rw [integral_map hY.aemeasurable (hSectionMeas a).aestronglyMeasurable]
    exact hsec a
  have hOuter : Integrable (fun a=>∫y,‖f (a,y)‖ ∂μ.map Y) (μ.map X) := by
    apply Integrable.of_bound hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable C
    apply Filter.Eventually.of_forall
    intro a
    rw [Real.norm_of_nonneg (integral_nonneg (fun y=>norm_nonneg (f (a,y))))]
    simpa only [Real.norm_of_nonneg (hnon _)] using hE a
  have hProduct : Integrable f ((μ.map X).prod (μ.map Y)) :=
    (integrable_prod_iff hf.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hI,hOuter⟩
  have hJoint : Integrable f (μ.map (fun ω=>(X ω,Y ω))) := by rw [hmap];exact hProduct
  refine ⟨hJoint.comp_measurable (hX.prodMk hY),?_⟩
  calc
    _ = ∫z,f z ∂μ.map (fun ω=>(X ω,Y ω)) :=
      (integral_map (hX.prodMk hY).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫a,∫y,f (a,y) ∂μ.map Y ∂μ.map X := by rw [hmap,integral_prod _ hProduct]
    _ ≤ ∫_a,C ∂μ.map X := integral_mono hProduct.integral_prod_left
      (integrable_const C) hE
    _ = C := by simp

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end
