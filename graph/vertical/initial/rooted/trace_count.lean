import graph.vertical.initial.rooted.weight_bound
import graph.vertical.initial.trace.moment

/-!
# Trace count

This module collects the following parts, each in its own section:

- `label_count`: Exact class-label multiplicity for genuine rooted overlap patterns
- `trace_count`: Exact rooted-pattern regrouping of the actual initial trace count
-/

/-! ## `label_count` -/

section

/-! # Exact class-label multiplicity for genuine rooted overlap patterns

Every root/source labeling is uniquely its actual two vertex kernels plus
injective numerical labels on those classes. The root is not made injective
with its source. Original colored Wick witnesses depend only on the kernels.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof

/-- Labelings of the root/source occurrences, with the constraints of `rootedConstraints`. -/
abbrev Labeling {K : ℕ} (τ : Fin K → FramedShape) (d m : ℕ) := GraphMatrix.OverlapLabeling (rootedConstraints τ) d m

namespace Labeling
variable {K d m : ℕ} {τ : Fin K → FramedShape}

theorem source_square_injective (l : Labeling τ d m) (b : Fin K) :
    Function.Injective (fun u => l.square (Sum.inl ⟨b,u⟩)) := fun u v h =>
  by_contra fun huv => l.square_distinct _ _ ⟨b,u,v,huv,rfl,rfl⟩ h

theorem source_circle_injective (l : Labeling τ d m) (b : Fin K) :
    Function.Injective (fun u => l.circle (sourceCircle τ b u)) := fun u v h =>
  by_contra fun huv => l.circle_distinct _ _ (Or.inl ⟨b,u,v,huv,rfl,rfl⟩) h

theorem outer_distinct (l : Labeling τ d m) (b : Fin K) :
    l.circle (outerCircle τ b 0) ≠ l.circle (outerCircle τ b 1) :=
  l.circle_distinct _ _ (Or.inr ⟨b,rfl,rfl⟩)

theorem trace_boundary (l : Labeling τ d m) (b : Fin K) :
    l.circle (outerCircle τ b 1)=l.circle (outerCircle τ (nextIndex b) 0) :=
  l.circle_glue _ _ ⟨b,rfl,rfl⟩

/-- A rooted labeling from its two label maps and the four rooted conditions. -/
def mk' (square : RowOccurrence τ → Fin m) (circle : CircleOccurrence τ → Fin d)
    (source_square_injective : ∀ b,Function.Injective (fun u => square (Sum.inl ⟨b,u⟩)))
    (source_circle_injective : ∀ b,Function.Injective (fun u => circle (sourceCircle τ b u)))
    (outer_distinct : ∀ b,circle (outerCircle τ b 0) ≠ circle (outerCircle τ b 1))
    (trace_boundary : ∀ b,circle (outerCircle τ b 1)=circle (outerCircle τ (nextIndex b) 0)) :
    Labeling τ d m where
  square := square
  circle := circle
  square_distinct := by
    rintro _ _ ⟨b,u,v,huv,rfl,rfl⟩ h
    exact huv (source_square_injective b h)
  circle_distinct := by
    rintro _ _ (⟨b,u,v,huv,rfl,rfl⟩|⟨b,rfl,rfl⟩) h
    · exact huv (source_circle_injective b h)
    · exact outer_distinct b h
  square_glue _ _ h := h.elim
  circle_glue := by
    rintro _ _ ⟨b,rfl,rfl⟩
    exact trace_boundary b

theorem ext {l r : Labeling τ d m} (hs : l.square=r.square) (hc : l.circle=r.circle) : l=r :=
  GraphMatrix.OverlapLabeling.ext hs hc

/-- The overlap pattern of a rooted labeling. -/
abbrev pattern (l : Labeling τ d m) : Pattern τ := GraphMatrix.OverlapLabeling.pattern l

end Labeling

/-- The labeling of a rooted pattern with an injective label of each class. -/
abbrev Pattern.ofClassLabels {K d m : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d) : Labeling τ d m :=
  GraphMatrix.OverlapPattern.ofClassLabels p s c

theorem Pattern.ofClassLabels_pattern {K d m : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d) :
    (p.ofClassLabels s c).pattern=p := GraphMatrix.OverlapPattern.ofClassLabels_pattern p s c

noncomputable abbrev classLabelingEquiv {K : ℕ} (τ : Fin K → FramedShape) (d m : ℕ) :
    (Σ p : Pattern τ,(Quotient p.square ↪ Fin m) × (Quotient p.circle ↪ Fin d)) ≃
      Labeling τ d m := GraphMatrix.classLabelingEquiv _ d m

noncomputable local instance rootedClassLabelFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

/-- The exact multiplicity is the descending factorial for each numerical
class alphabet, including dimensions where no injective class labels exist. -/
theorem sum_labelings_eq_class_labels {K : ℕ} (τ : Fin K → FramedShape) (d m : ℕ)
    (F : Pattern τ → ℝ) :
    (∑ l : Labeling τ d m,F l.pattern)=
      ∑ p : Pattern τ,(m.descFactorial (Nat.card (Quotient p.square)) : ℝ)*
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ)*F p := by
  convert GraphMatrix.sum_overlapLabelings_pattern (rootedConstraints τ) d m F

def Labeling.numericCoordinate {K d m : ℕ} {τ : Fin K → FramedShape} (l : Labeling τ d m) :
    CopyFactor τ → Fin m × Fin d := fun x => (l.square (factorRow τ x),l.circle (factorCircle τ x))

/-- Kernel classification preserves the exact original colored permutation,
including all repeated root/source numerical coordinates. -/
def Labeling.pairingEquiv {K d m : ℕ} {τ : Fin K → FramedShape} (l : Labeling τ d m)
    (k : Fin K → Fin 5) :
    GlobalNumericPairing (copyDegree τ k) l.numericCoordinate ≃ Pairing l.pattern k :=
  Equiv.subtypeEquivRight (fun P => by
    constructor
    · intro h x
      apply Prod.ext
      · exact Quotient.sound (congrArg Prod.fst (h x))
      · exact Quotient.sound (congrArg Prod.snd (h x))
    · intro h x
      apply Prod.ext
      · exact Quotient.exact (congrArg Prod.fst (h x))
      · exact Quotient.exact (congrArg Prod.snd (h x)))

theorem Labeling.pairing_card {K d m : ℕ} {τ : Fin K → FramedShape} (l : Labeling τ d m)
    (k : Fin K → Fin 5) :
    Nat.card (GlobalNumericPairing (copyDegree τ k) l.numericCoordinate)=Nat.card (Pairing l.pattern k) :=
  Nat.card_congr (l.pairingEquiv k)

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `trace_count` -/

section

/-! # Exact rooted-pattern regrouping of the actual initial trace count

The five sector markers are predicates on the genuine root/source kernels.
Every numerical trace labeling is equivalent to a sector vector and a
rooted labeling with those markers. Pairing colors/permutations are retained,
and class-label multiplicity is exactly the two descending factorials.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof FreshBoundaryPairContractions

namespace Labeling

def rootRow {K d m : ℕ} {τ : Fin K → FramedShape} (l : Labeling τ d m) (b : Fin K) : Fin m :=
  l.square (Sum.inr b)

def sourceRows {K d m : ℕ} {τ : Fin K → FramedShape} (l : Labeling τ d m) (b : Fin K) :
    Fin (τ b).squares ↪ Fin m := ⟨fun u => l.square (Sum.inl ⟨b,u⟩),l.source_square_injective b⟩

def sourceCircles {K d m : ℕ} {τ : Fin K → FramedShape} (l : Labeling τ d m) (b : Fin K) :
    Fin ((τ b).interior+2) ↪ Fin d := ⟨fun u => l.circle (sourceCircle τ b u),l.source_circle_injective b⟩

def outerLeft {K d m : ℕ} {τ : Fin K → FramedShape} (l : Labeling τ d m) (b : Fin K) : Fin d :=
  l.circle (outerCircle τ b 0)

def outerRight {K d m : ℕ} {τ : Fin K → FramedShape} (l : Labeling τ d m) (b : Fin K) : Fin d :=
  l.circle (outerCircle τ b 1)

end Labeling

/-- The repeated-root marker retains its actual old source row. -/
def RootIsOld {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K) : Prop :=
  ∃ u,p.square.r (Sum.inl ⟨b,u⟩) (Sum.inr b)

/-- An outer entry coordinate collides with an actual source circle. -/
def OuterSourceCollision {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K) : Prop :=
  (∃ u,p.circle.r (sourceCircle τ b u) (outerCircle τ b 0)) ∨
  (∃ u,p.circle.r (sourceCircle τ b u) (outerCircle τ b 1))

/-- Both actual orientations of the boundary/source pair are retained. -/
def SourceBoundaryMatch {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K) : Prop :=
  (p.circle.r (sourceCircle τ b (τ b).toShape.left) (outerCircle τ b 0) ∧
    p.circle.r (sourceCircle τ b (τ b).toShape.right) (outerCircle τ b 1)) ∨
  (p.circle.r (sourceCircle τ b (τ b).toShape.left) (outerCircle τ b 1) ∧
    p.circle.r (sourceCircle τ b (τ b).toShape.right) (outerCircle τ b 0))

def SectorMarked {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
    (b : Fin K) : Prop :=
  if k b=0 then RootIsOld p b else
  if k b=4 then ¬RootIsOld p b ∧ OuterSourceCollision p b ∧ ¬SourceBoundaryMatch p b else
  ¬RootIsOld p b ∧ SourceBoundaryMatch p b

def AllSectorMarked {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5) : Prop :=
  ∀ b,SectorMarked p k b

/-- Marker truth is exactly kernel information, not an extra numerical-label
premise when passing to the class-label count. -/
theorem Labeling.marked_iff {K d m : ℕ} {τ : Fin K → FramedShape} (l : Labeling τ d m)
    (k : Fin K → Fin 5) (b : Fin K) :
    Marked (τ b) (k b) (l.rootRow b) (l.sourceRows b) (l.sourceCircles b)
      (l.outerLeft b) (l.outerRight b) ↔ SectorMarked l.pattern k b := by
  rfl

/-- The actual unflipped cyclic entry data gives the rooted numerical labeling. -/
def traceLabelingToRooted {K d m : ℕ} {τ : Fin K → FramedShape}
    (t : InitialTraceLabeling τ (fun _ => false) d m) : Labeling τ d m :=
  Labeling.mk' (sampleRowLabel τ (fun b => (t.val.2 b).1) (fun b => (t.val.2 b).2.1))
    (circleLabel τ (fun b => (t.val.2 b).2.2.1) (fun b => (t.val.1 b).1) (fun b => (t.val.1 b).2))
    (fun b => (t.val.2 b).2.1.injective) (fun b => (t.val.2 b).2.2.1.injective)
    (fun b => by
      have h := (t.property.2 b).1
      simpa [sourceEntryLeft,sourceEntryRight,circleLabel,outerCircle] using h)
    t.property.1

def traceSector {K d m : ℕ} {τ : Fin K → FramedShape}
    (t : InitialTraceLabeling τ (fun _ => false) d m) (b : Fin K) : Fin 5 :=
  (t.val.2 b).2.2.2

theorem traceLabelingToRooted_marked {K d m : ℕ} {τ : Fin K → FramedShape}
    (t : InitialTraceLabeling τ (fun _ => false) d m) :
    AllSectorMarked (traceLabelingToRooted t).pattern (traceSector t) := by
  intro b
  rw [←Labeling.marked_iff]
  have hs : (traceLabelingToRooted t).sourceRows b=(t.val.2 b).2.1 := by
    apply Function.Embedding.ext
    intro u
    rfl
  have hc : (traceLabelingToRooted t).sourceCircles b=(t.val.2 b).2.2.1 := by
    apply Function.Embedding.ext
    intro u
    rfl
  rw [hs,hc]
  simpa [traceLabelingToRooted,Labeling.mk',traceSector,Labeling.rootRow,Labeling.outerLeft,
    Labeling.outerRight,sampleRowLabel,circleLabel,outerCircle,sourceEntryLeft,sourceEntryRight]
    using (t.property.2 b).2

/-- Recover the same original assignments from the rooted numerical labeling. -/
def rootedToTraceLabeling {K d m : ℕ} {τ : Fin K → FramedShape}
    (k : Fin K → Fin 5) (l : Labeling τ d m) (hm : AllSectorMarked l.pattern k) :
    InitialTraceLabeling τ (fun _ => false) d m :=
  ⟨((fun b => (l.outerLeft b,l.outerRight b)),
    fun b => (l.rootRow b,(l.sourceRows b,(l.sourceCircles b,k b)))),by
      constructor
      · exact l.trace_boundary
      · intro b
        exact ⟨l.outer_distinct b,(l.marked_iff k b).mpr (hm b)⟩⟩

abbrev MarkedRootedLabeling {K : ℕ} (τ : Fin K → FramedShape) (d m : ℕ) :=
  Σ k : Fin K → Fin 5,{l : Labeling τ d m // AllSectorMarked l.pattern k}

/-- Sector extraction and actual root/source labeling form a bijection. -/
def traceLabelingRootedEquiv {K : ℕ} (τ : Fin K → FramedShape) (d m : ℕ) :
    InitialTraceLabeling τ (fun _ => false) d m ≃ MarkedRootedLabeling τ d m where
  toFun t := ⟨traceSector t,traceLabelingToRooted t,traceLabelingToRooted_marked t⟩
  invFun s := rootedToTraceLabeling s.1 s.2.val s.2.property
  left_inv t := by
    apply Subtype.ext
    apply Prod.ext
    · funext b;rfl
    · funext b;rfl
  right_inv s := by
    rcases s with ⟨k,l,hm⟩
    refine Sigma.ext (show traceSector (rootedToTraceLabeling k l hm)=k from rfl) ?_
    apply heq_of_eq
    apply Subtype.ext
    apply Labeling.ext
    · funext x
      cases x with
      | inl x => rcases x with ⟨b,u⟩;rfl
      | inr b => rfl
    · funext x
      rcases x with ⟨b,x⟩
      cases x with
      | inl u => rfl
      | inr u => fin_cases u <;> rfl

/-- The exact original-slot pairing count is unchanged by kernel classification. -/
theorem traceLabelingToRooted_pairing_card {K d m : ℕ} {τ : Fin K → FramedShape}
    (t : InitialTraceLabeling τ (fun _ => false) d m) :
    Nat.card (InitialTracePairing τ (fun _ => false) t.val)=
      Nat.card (Pairing (traceLabelingToRooted t).pattern (traceSector t)) := by
  have hcoord : productCoordinate τ (fun b => (t.val.2 b).1) (fun b => (t.val.2 b).2.1)
      (fun b => (t.val.2 b).2.2.1) (sourceEntryLeft (fun _ => false) t.val.1)
        (sourceEntryRight (fun _ => false) t.val.1)=
      (traceLabelingToRooted t).numericCoordinate := by
    funext x
    rcases x with ⟨b,x⟩
    cases x with
    | inl x => rfl
    | inr u => fin_cases u <;> rfl
  change Nat.card (GlobalNumericPairing (copyDegree τ (traceSector t)) _)=_
  rw [hcoord]
  exact (traceLabelingToRooted t).pairing_card (traceSector t)

/-- Numerical labels have now been removed from the actual trace count:
only the rooted pattern, marked sector vector, and structural Wick pairing
remain, with exact descending-factorial multiplicity for their classes. -/
theorem card_initialTraceWickConfiguration_eq_rooted_sum {K d m : ℕ}
    (τ : Fin K → FramedShape) :
    (Nat.card (InitialTraceWickConfiguration τ (fun _ => false) d m) : ℝ)=
      ∑ k : Fin K → Fin 5,∑ p : Pattern τ,
        if AllSectorMarked p k then
          (m.descFactorial (Nat.card (Quotient p.square)) : ℝ)*
            (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ)*(Nat.card (Pairing p k) : ℝ) else 0 := by
  classical
  let : Fintype (InitialTraceLabeling τ (fun _ => false) d m) := Fintype.ofFinite _
  calc
    _ = ∑ t : InitialTraceLabeling τ (fun _ => false) d m,
        (Nat.card (InitialTracePairing τ (fun _ => false) t.val) : ℝ) := by
      rw [Nat.card_sigma,Nat.cast_sum]
    _ = ∑ s : MarkedRootedLabeling τ d m,(Nat.card (Pairing s.2.val.pattern s.1) : ℝ) := by
      apply Fintype.sum_equiv (traceLabelingRootedEquiv τ d m)
      intro t
      exact_mod_cast traceLabelingToRooted_pairing_card t
    _ = ∑ k : Fin K → Fin 5,∑ l : Labeling τ d m,
        if AllSectorMarked l.pattern k then (Nat.card (Pairing l.pattern k) : ℝ) else 0 := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      symm
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _ (p := fun l : Labeling τ d m => AllSectorMarked l.pattern k)
        (F := inferInstance) (by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [sum_labelings_eq_class_labels τ d m
        (fun p => if AllSectorMarked p k then (Nat.card (Pairing p k) : ℝ) else 0)]
      simp only [mul_ite,mul_zero]

/-- Exact shared-normalization form ready for a structural rooted-pattern count. -/
theorem initialTraceMass_eq_rooted_sum {K d m : ℕ} (τ : Fin K → FramedShape) :
    initialTraceMass τ (fun _ => false) d m=
      (∑ k : Fin K → Fin 5,∑ p : Pattern τ,
        if AllSectorMarked p k then
          (m.descFactorial (Nat.card (Quotient p.square)) : ℝ)*
            (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ)*(Nat.card (Pairing p k) : ℝ) else 0)*
        (d : ℝ)⁻¹^(2*(∑ b,((τ b).squares+1))) := by
  unfold initialTraceMass
  rw [card_initialTraceWickConfiguration_eq_rooted_sum]

end EllipsoidFitting.Graph.InitialRootedWick

end
