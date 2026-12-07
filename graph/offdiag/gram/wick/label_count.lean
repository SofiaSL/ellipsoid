import graph.wick.glue
import graph.offdiag.gram.trace.wick

/-!
# Label count

This module collects the following parts, each in its own section:

- `patterns`: Physical kernels and genuine Wick patterns of the offdiagonal Gram trace
- `label_count`: Exact numerical multiplicity and dimension normalization of Gram patterns
-/

/-! ## `patterns` -/

section

/-! # Physical kernels and genuine Wick patterns of the offdiagonal Gram trace

The cyclic sample boundary is folded into Fin k. Each Gram edge retains two
distinct physical coordinate occurrences and all four original degree-one
Gaussian factors. Generated mate relations are distinguished from full
numerical kernels: full kernels may coarsen the generated minimum.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

abbrev GramCoordinateOccurrence (k : ℕ) := Fin k×Fin 2
abbrev GramWickSlot (k : ℕ) := GlobalSlots (fun _ : GramTraceFactor k => 1)
abbrev GramRawPairing (k : ℕ) := Wick.Pairing (fun x : GramWickSlot k => x.1)

/-- A Gram slot is determined by its factor: each factor has degree one. -/
theorem gramWickSlot_factor_injective (k : ℕ) :
    Function.Injective (fun x : GramWickSlot k => x.1) := by
  rintro ⟨f, i⟩ ⟨g, j⟩ (rfl : f = g)
  rw [Subsingleton.elim i j]

def gramFactorSample {k : ℕ} (x : GramTraceFactor k) : Fin k :=
  if x.2.val<2 then x.1 else nextIndex x.1

def gramFactorCoordinate {k : ℕ} (x : GramTraceFactor k) : GramCoordinateOccurrence k :=
  (x.1,if x.2.val=0 ∨ x.2.val=2 then 0 else 1)

structure GramWickPattern (k : ℕ) where
  sample : Setoid (Fin k)
  coordinate : Setoid (GramCoordinateOccurrence k)
  coordinate_distinct : ∀ b,¬coordinate.r (b,0) (b,1)

theorem GramWickPattern.ext {k : ℕ} {p q : GramWickPattern k}
    (hs : p.sample=q.sample) (hc : p.coordinate=q.coordinate) : p=q := by
  cases p
  cases q
  cases hs
  cases hc
  rfl

private instance finiteGramSetoid (A : Type*) [Finite A] : Finite (Setoid A) := by
  apply Finite.of_injective (fun s : Setoid A => s.r)
  intro s t h
  cases s
  cases t
  cases h
  rfl

private instance finiteGramWickPattern (k : ℕ) : Finite (GramWickPattern k) := by
  apply Finite.of_injective (fun p : GramWickPattern k => (p.sample,p.coordinate))
  intro p q h
  exact GramWickPattern.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance gramWickPatternFintype (k : ℕ) : Fintype (GramWickPattern k) :=
  Fintype.ofFinite _

structure GramWickLabeling (k d m : ℕ) where
  sample : Fin k → Fin m
  coordinate : GramCoordinateOccurrence k → Fin d
  coordinate_distinct : ∀ b,coordinate (b,0)≠coordinate (b,1)

theorem GramWickLabeling.ext {k d m : ℕ} {l r : GramWickLabeling k d m}
    (hs : l.sample=r.sample) (hc : l.coordinate=r.coordinate) : l=r := by
  cases l
  cases r
  cases hs
  cases hc
  rfl

private instance finiteGramWickLabeling (k d m : ℕ) : Finite (GramWickLabeling k d m) := by
  apply Finite.of_injective (fun l : GramWickLabeling k d m => (l.sample,l.coordinate))
  intro l r h
  exact GramWickLabeling.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance gramWickLabelingFintype (k d m : ℕ) : Fintype (GramWickLabeling k d m) :=
  Fintype.ofFinite _

def GramWickLabeling.pattern {k d m : ℕ} (l : GramWickLabeling k d m) : GramWickPattern k where
  sample := Setoid.ker l.sample
  coordinate := Setoid.ker l.coordinate
  coordinate_distinct := l.coordinate_distinct

def GramWickLabeling.numericCoordinate {k d m : ℕ} (l : GramWickLabeling k d m)
    (x : GramTraceFactor k) : Fin m×Fin d :=
  (l.sample (gramFactorSample x),l.coordinate (gramFactorCoordinate x))

def GramWickLabeling.ofRaw {k d m : ℕ} (l : GramTraceLabeling k d m) : GramWickLabeling k d m where
  sample b := (l.val.1 b).1
  coordinate x := if x.2.val=0 then (l.val.2 x.1).1 else (l.val.2 x.1).2
  coordinate_distinct b := l.property.2 b

def GramWickLabeling.toRaw {k d m : ℕ} (l : GramWickLabeling k d m) : GramTraceLabeling k d m :=
  ⟨(fun b => (l.sample b,l.sample (nextIndex b)),
    fun b => (l.coordinate (b,0),l.coordinate (b,1))),
    (fun _ => rfl),l.coordinate_distinct⟩

/-- Folding the literal cyclic sample trace is an exact equivalence, also
for k=0; the genuine zeroth matrix trace remains handled separately. -/
def gramTracePhysicalLabelingEquiv (k d m : ℕ) :
    GramTraceLabeling k d m ≃ GramWickLabeling k d m where
  toFun := GramWickLabeling.ofRaw
  invFun := GramWickLabeling.toRaw
  left_inv l := by
    apply Subtype.ext
    apply Prod.ext
    · funext b
      apply Prod.ext
      · rfl
      · exact (l.property.1 b).symm
    · funext b
      apply Prod.ext <;> rfl
  right_inv l := by
    apply GramWickLabeling.ext
    · rfl
    · funext x
      rcases x with ⟨b,u⟩
      fin_cases u <;> rfl

theorem GramWickLabeling.ofRaw_numericCoordinate {k d m : ℕ}
    (l : GramTraceLabeling k d m) (x : GramTraceFactor k) :
    (GramWickLabeling.ofRaw l).numericCoordinate x=gramTraceCoordinate l.val x := by
  rcases x with ⟨b,u⟩
  fin_cases u
  · rfl
  · rfl
  · apply Prod.ext
    · exact (l.property.1 b).symm
    · rfl
  · apply Prod.ext
    · exact (l.property.1 b).symm
    · rfl

def gramPatternCoordinate {k : ℕ} (p : GramWickPattern k) (x : GramTraceFactor k) :
    Quotient p.sample×Quotient p.coordinate :=
  (Quotient.mk p.sample (gramFactorSample x),Quotient.mk p.coordinate (gramFactorCoordinate x))

abbrev GramPatternPairing {k : ℕ} (p : GramWickPattern k) :=
  {P : GramRawPairing k //
    Wick.PreservesPartition (fun x : GramWickSlot k => gramPatternCoordinate p x.1) P}

/-- Kernel classification retains exactly the same original colored mate
permutation, including arbitrary repeated sample and coordinate labels. -/
def GramWickLabeling.pairingEquiv {k d m : ℕ} (l : GramWickLabeling k d m) :
    GlobalNumericPairing (fun _ : GramTraceFactor k => 1) l.numericCoordinate ≃
      GramPatternPairing l.pattern :=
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

/-- Samples related through one Gram mate. -/
def GramSampleStep {k : ℕ} (P : GramRawPairing k) : Fin k → Fin k → Prop :=
  MateSetoid.Step (fun x : GramWickSlot k => gramFactorSample x.1) P.val

/-- Coordinates related through one Gram mate. -/
def GramCoordinateStep {k : ℕ} (P : GramRawPairing k) :
    GramCoordinateOccurrence k → GramCoordinateOccurrence k → Prop :=
  MateSetoid.Step (fun x : GramWickSlot k => gramFactorCoordinate x.1) P.val

theorem GramSampleStep.mate {k : ℕ} {P : GramRawPairing k} (x : GramWickSlot k) :
    GramSampleStep P (gramFactorSample (P.val x).1) (gramFactorSample x.1) :=
  MateSetoid.Step.mate x

theorem GramCoordinateStep.mate {k : ℕ} {P : GramRawPairing k} (x : GramWickSlot k) :
    GramCoordinateStep P (gramFactorCoordinate (P.val x).1) (gramFactorCoordinate x.1) :=
  MateSetoid.Step.mate x

def gramSampleSetoid {k : ℕ} (P : GramRawPairing k) : Setoid (Fin k) :=
  MateSetoid.setoid (fun x : GramWickSlot k => gramFactorSample x.1) P.val

def gramCoordinateSetoid {k : ℕ} (P : GramRawPairing k) : Setoid (GramCoordinateOccurrence k) :=
  MateSetoid.setoid (fun x : GramWickSlot k => gramFactorCoordinate x.1) P.val

theorem gramSampleSetoid_le {k : ℕ} {p : GramWickPattern k} (W : GramPatternPairing p) :
    gramSampleSetoid W.val≤ p.sample := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x => exact Quotient.exact (congrArg Prod.fst (W.property x))

theorem gramCoordinateSetoid_le {k : ℕ} {p : GramWickPattern k} (W : GramPatternPairing p) :
    gramCoordinateSetoid W.val≤ p.coordinate := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x => exact Quotient.exact (congrArg Prod.snd (W.property x))

/-- This is the generated minimum, not an assertion that independently
chosen numerical class labels are already all distinct on it. -/
def gramMinimalPattern {k : ℕ} {p : GramWickPattern k} (W : GramPatternPairing p) :
    GramWickPattern k where
  sample := gramSampleSetoid W.val
  coordinate := gramCoordinateSetoid W.val
  coordinate_distinct b h := p.coordinate_distinct b (gramCoordinateSetoid_le W h)

def gramMinimalPairing {k : ℕ} {p : GramWickPattern k} (W : GramPatternPairing p) :
    GramPatternPairing (gramMinimalPattern W) := by
  refine ⟨W.val,?_⟩
  intro x
  apply Prod.ext
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramSampleStep.mate x))
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate x))

theorem gramMinimalPattern_eq_of_pairing_eq {k : ℕ} {p q : GramWickPattern k}
    (W : GramPatternPairing p) (V : GramPatternPairing q) (h : W.val=V.val) :
    gramMinimalPattern W=gramMinimalPattern V := by
  apply GramWickPattern.ext
  · change gramSampleSetoid W.val=gramSampleSetoid V.val
    rw [h]
  · change gramCoordinateSetoid W.val=gramCoordinateSetoid V.val
    rw [h]

noncomputable def gramDimensionDeficit {k : ℕ} (p : GramWickPattern k) : ℤ :=
  2*(k : ℤ)+2-(2*(Nat.card (Quotient p.sample) : ℤ)+
    (Nat.card (Quotient p.coordinate) : ℤ))

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `label_count` -/

section

/-! # Exact numerical multiplicity and dimension normalization of Gram patterns

Descending factorials label the FULL numerical kernels. Mate-generated
minimal patterns are kept separate: extra numerical coincidences are not
silently discarded. The resulting formula is the actual trace Wick count,
not a combinatorial MP estimate or a confinement hypothesis.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

noncomputable local instance gramClassLabelFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- This exact algebraic power identity does not yet assert nonnegative
deficit. Proving that inequality is the separate spanning-tree/circuit step. -/
theorem gram_normalized_class_powers_identity {k d m : ℕ}
    (p : GramWickPattern k) (hd : 0< d) :
    (m : ℝ)^Nat.card (Quotient p.sample)*(d : ℝ)^Nat.card (Quotient p.coordinate)*
        (d : ℝ)⁻¹^(2*k)=
      ((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient p.sample)*
        (d : ℝ)^(2-gramDimensionDeficit p) := by
  let C := Nat.card (Quotient p.sample)
  let D := Nat.card (Quotient p.coordinate)
  have hdR : (d : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hd
  have hmd : (m : ℝ)=((m : ℝ)/(d : ℝ)^2)*(d : ℝ)^2 :=
    (div_mul_cancel₀ (m : ℝ) (pow_ne_zero 2 hdR)).symm
  have hexp : (2-gramDimensionDeficit p : ℤ)=
      ((2*C+D : ℕ) : ℤ)-((2*k : ℕ) : ℤ) := by
    dsimp only [gramDimensionDeficit,C,D]
    push_cast
    ring
  change (m : ℝ)^C*(d : ℝ)^D*(d : ℝ)⁻¹^(2*k)=
    ((m : ℝ)/(d : ℝ)^2)^C*(d : ℝ)^(2-gramDimensionDeficit p)
  rw [hexp,zpow_natCast_sub_natCast₀ hdR]
  calc
    _=((m : ℝ)/(d : ℝ)^2)^C*((d : ℝ)^(2*C+D)/(d : ℝ)^(2*k)) := by
      conv_lhs => rw [hmd,mul_pow,←pow_mul]
      rw [pow_add]
      simp only [div_eq_mul_inv,inv_pow]
      ring
    _=_ := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
