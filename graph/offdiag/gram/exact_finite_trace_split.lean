import graph.offdiag.gram.dirty.support_core
import graph.finite.uniform_coordinate_restriction
import graph.offdiag.gram.finite.leading

/-!
# Exact finite trace split

This module collects the following parts, each in its own section:

- `enriched_attachment_paths`: Actual enriched-core path decomposition interfaces
- `exact_finite_trace_split`: Exact finite-label leading and positive-defect trace split
-/

/-! ## `enriched_attachment_paths` -/

section

/-! # Actual enriched-core path decomposition interfaces

There are O(delta) literal attachments, all other core vertices retain
actual degree two, and every actual core edge belongs to a genuine simple
attachment path. The endpoint encoding below counts paths in this FIXED
actual tree; it is not a global varying-pattern scheme encoder.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
noncomputable local instance enrichedPathQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `exact_finite_trace_split` -/

section

/-! # Exact finite-label leading and positive-defect trace split

Every term is an actual generated minimum with its same original matching
and all compatible numerical labels. The identity preserves the signs of
arbitrary polynomial coefficients; it imposes no remainder estimate.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramMinimalColorWeight {k : ℕ}
    (C : GramMinimalConfiguration k) (d m : ℕ) : ℝ :=
  (m : ℝ)^Nat.card (Quotient C.1.sample)*
    (Nat.card (GramCoordinateClassLabels C.1 d) : ℝ)*(d : ℝ)⁻¹^(2*k)

theorem offdiagGramTraceWickMoment_eq_minimal_color_sum {k d m : ℕ} (hk : 0 < k) :
    offdiagGramTraceWickMoment k d m=
      ∑ C : GramMinimalConfiguration k,gramMinimalColorWeight C d m := by
  rw [offdiagGramTraceWickMoment,ite_eq_right hk.ne',
    offdiagGramTraceWickConfiguration_card_eq_minimal_class_labels,
    Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro C _
  rw [Nat.cast_mul,Nat.cast_pow]
  rfl

theorem gramFiniteLeadingTraceMoment_eq_minimal_color_zero {k d m : ℕ} (hk : 0 < k) :
    gramFiniteLeadingTraceMoment k d m=
      ∑ C : GramMinimalConfiguration k,
        if gramDimensionDeficit C.1=0 then gramMinimalColorWeight C d m else 0 := by
  classical
  have hslice : gramFiniteLeadingTraceMoment k d m=
      ∑ A : GramZeroDefectSlice k,gramMinimalColorWeight A.val d m := by
    rw [gramFiniteLeadingTraceMoment,ite_eq_right hk.ne',Nat.card_sigma,
      Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    rw [gramMinimalClassLabels_card,Nat.cast_mul,Nat.cast_pow]
    rfl
  rw [hslice]
  symm
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _
    (p := fun C : GramMinimalConfiguration k => gramDimensionDeficit C.1=0)
    (F := inferInstance) (by simp) _

noncomputable def gramFinitePositiveDefectTraceMoment (k d m : ℕ) : ℝ :=
  if k=0 then 0 else ∑ C : GramMinimalConfiguration k,
    if gramDimensionDeficit C.1=0 then 0 else gramMinimalColorWeight C d m

/-- The constant trace is entirely leading. All positive powers are split
exactly by their actual generated signed deficit. -/
theorem offdiagGramTraceWickMoment_eq_finite_leading_add_defect (k d m : ℕ) :
    offdiagGramTraceWickMoment k d m=gramFiniteLeadingTraceMoment k d m+
      gramFinitePositiveDefectTraceMoment k d m := by
  classical
  by_cases hk : k=0
  · subst k
    simp only [offdiagGramTraceWickMoment,gramFiniteLeadingTraceMoment,
      gramFinitePositiveDefectTraceMoment,ite_true,add_zero]
  · rw [offdiagGramTraceWickMoment_eq_minimal_color_sum (Nat.pos_of_ne_zero hk),
      gramFiniteLeadingTraceMoment_eq_minimal_color_zero (Nat.pos_of_ne_zero hk),
      gramFinitePositiveDefectTraceMoment,ite_eq_right hk,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    split_ifs <;> simp only [add_zero,zero_add]

noncomputable def gramFinitePositiveDefectPolynomialMoment (d m : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ j∈Finset.range (p.natDegree+1),p.coeff j*gramFinitePositiveDefectTraceMoment j d m

/-- All coefficient signs are retained in the exact finite-label defect
remainder. This identity does not postulate or bound that remainder. -/
theorem offdiagGramPolynomialWickMoment_eq_finite_leading_add_defect
    (d m : ℕ) (p : ℝ[X]) :
    (∑ j∈Finset.range (p.natDegree+1),p.coeff j*offdiagGramTraceWickMoment j d m)=
      gramFiniteLeadingPolynomialMoment d m p+gramFinitePositiveDefectPolynomialMoment d m p := by
  simp_rw [offdiagGramTraceWickMoment_eq_finite_leading_add_defect,mul_add]
  rw [Finset.sum_add_distrib]
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
