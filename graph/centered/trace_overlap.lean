import graph.centered.hermite_copy_moments
import graph.overlap.wick_global_pairing

/-!
# Trace overlap

This module collects the following parts, each in its own section:

- `overlap_label_moments`: Actual centered label-product moments as surviving overlap Wick witnesses
- `trace_overlap`: Exact centered copy expansion over trace overlap patterns
-/

/-! ## `overlap_label_moments` -/

section

/-!
# Actual centered label-product moments as surviving overlap Wick witnesses

This is the graph specialization of the original-factor Gaussian centering
formula. Class labels are injective, and all graph factors and exact means
are evaluated at their actual labeled numeric coordinates.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance centeredOverlapLabelSquareFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance centeredOverlapLabelCircleFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

noncomputable local instance centeredOverlapLabelWitnessFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

noncomputable local instance centeredOverlapLabelPairingFintype
    {k : ℕ} (τ : Fin k → BipartiteShape) :
    Fintype (Wick.Pairing (fun a : FourierSlotOccurrence τ => a.1)) := Fintype.ofFinite _

def overlapCoordinateLabel {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) {d m : ℕ}
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d) :
    OverlapCoordinate p ↪ Fin m × Fin d := {
  toFun := fun q => (s q.1,c q.2)
  inj' := fun _a _b h => Prod.ext (s.injective (congrArg Prod.fst h))
    (c.injective (congrArg Prod.snd h)) }

/-- The original graph-factor product belonging to one ordered residual
copy, with the fixed overlap labels used literally. -/
noncomputable def overlapCopyLabelingWeight {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) {d m : ℕ}
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d)
    {C : Type*} (copy : Fin k → C) (r : C) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ a : OverlapIncidence τ, if copy a.1 = r then
    (sampleHermite d ((τ a.1).index a.2.1 a.2.2)).eval
      (v (s (Quotient.mk p.square ⟨a.1,a.2.1⟩))
        (c (Quotient.mk p.circle ⟨a.1,a.2.2⟩))) else 1

theorem originalSlot_fiberCount {k : ℕ} (τ : Fin k → BipartiteShape)
    (a : OverlapIncidence τ) :
    Wick.fiberCount (fun x : FourierSlotOccurrence τ => x.1) a =
      (τ a.1).index a.2.1 a.2.2 := by
  classical
  let E : {x : FourierSlotOccurrence τ // x.1 = a} ≃
      Fin ((τ a.1).index a.2.1 a.2.2) := {
    toFun := fun x => by rcases x with ⟨⟨b,u⟩,h⟩; cases h; exact u
    invFun := fun u => ⟨⟨a,u⟩,rfl⟩
    left_inv := by rintro ⟨⟨b,u⟩,h⟩; cases h; rfl
    right_inv := fun _ => rfl }
  have h := Fintype.card_congr E
  simp only [Fintype.card_fin] at h
  unfold Wick.fiberCount
  convert h using 1
  congr!

theorem hermiteCopyProduct_eq_overlapCopyLabelingWeight
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) {d m : ℕ}
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d)
    {C : Type*} (copy : Fin k → C) (r : C) :
    Wick.hermiteCopyProduct (fun a : FourierSlotOccurrence τ => a.1)
      (fun a => overlapCoordinateLabel p s c (overlapCoordinateOf p a))
      (fun a => copy a.1) r = overlapCopyLabelingWeight p s c copy r := by
  classical
  funext v
  simp only [Wick.hermiteCopyProduct,originalSlot_fiberCount,overlapCopyLabelingWeight,
    overlapCoordinateLabel,overlapCoordinateOf]
  rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `trace_overlap` -/

section

/-!
# Exact centered copy expansion over trace overlap patterns

The starting sum is over the actual within-block injective labelings and
the actual trace boundary equalities. Regrouping by equality of occurrence
labels introduces exactly the two descending factorials. The remaining Wick
sum retains only witnesses without an isolated copy.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance centeredTraceOverlapWitnessFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- Literal original incidence factors belonging to one copy of a concrete
trace-compatible labeling. -/
noncomputable def TraceOccurrenceLabeling.copyWeight
    {k : ℕ} {τ : Fin k → BipartiteShape} {d m : ℕ}
    (l : TraceOccurrenceLabeling τ d m) {C : Type*} (copy : Fin k → C) (r : C)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ a : OverlapIncidence τ,if copy a.1 = r then
    (sampleHermite d ((τ a.1).index a.2.1 a.2.2)).eval
      (v (l.square ⟨a.1,a.2.1⟩) (l.circle ⟨a.1,a.2.2⟩)) else 1

theorem TraceOccurrenceLabeling.copyWeight_isPolyFn
    {k : ℕ} {τ : Fin k → BipartiteShape} {d m : ℕ}
    (l : TraceOccurrenceLabeling τ d m) {C : Type*} (copy : Fin k → C) (r : C) :
    IsPolyFn (l.copyWeight copy r) := by
  classical
  unfold TraceOccurrenceLabeling.copyWeight
  apply IsPolyFn.prod
  intro a _
  by_cases ha : copy a.1 = r
  · simp only [ha,ite_true]
    simp_rw [Polynomial.eval_eq_sum_range]
    apply IsPolyFn.sum
    intro n _
    exact ((IsPolyFn.coord (l.square ⟨a.1,a.2.1⟩)
      (l.circle ⟨a.1,a.2.2⟩)).pow n).smul _
  · simp only [ha,ite_false]
    exact IsPolyFn.const _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
