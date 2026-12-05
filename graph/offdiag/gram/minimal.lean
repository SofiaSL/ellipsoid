import graph.offdiag.gram.quotient_extensions
import graph.offdiag.gram.wick.label_count
import graph.exact_horizontal_chain_labels
import graph.vertical.initial.rooted.weight_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.offdiag.gram.active_sample_support

/-!
# Minimal

This module collects the following parts, each in its own section:

- `mass`: Actual Gram configurations reduce to their generated Wick minima
- `class_labels`: Exact numerical labels over the generated Gram Wick minimum
-/

/-! ## `mass` -/

section

/-! # Actual Gram configurations reduce to their generated Wick minima

The same original colored mate permutation is retained. All extra sample
and coordinate coincidences are summed by their genuine weighted deficit.
No leading-pattern or spectral estimate is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramExtensions

noncomputable local instance gramMassPairingFintype {k : ℕ}
    (p : GramWickPattern k) : Fintype (GramPatternPairing p) := Fintype.ofFinite _

abbrev GramPatternConfiguration (k : ℕ) := Σ p : GramWickPattern k,GramPatternPairing p

abbrev GramMinimalConfiguration (k : ℕ) :=
  Σ p : GramWickPattern k,{W : GramPatternPairing p // gramMinimalPattern W=p}

noncomputable instance gramMinimalConfigurationFintype (k : ℕ) :
    Fintype (GramMinimalConfiguration k) := Fintype.ofFinite _

noncomputable def gramMinimalCore {k : ℕ} (A : GramPatternConfiguration k) :
    GramMinimalConfiguration k :=
  ⟨gramMinimalPattern A.2,gramMinimalPairing A.2,
    gramMinimalPattern_eq_of_pairing_eq (gramMinimalPairing A.2) A.2 rfl⟩

theorem gramMinimalCore_raw {k : ℕ} (A : GramPatternConfiguration k) :
    (gramMinimalCore A).2.val.val=A.2.val := rfl

theorem gramMinimalCore_le {k : ℕ} (A : GramPatternConfiguration k) :
    (gramMinimalCore A).1.sample ≤ A.1.sample ∧
      (gramMinimalCore A).1.coordinate ≤ A.1.coordinate :=
  ⟨gramSampleSetoid_le A.2,gramCoordinateSetoid_le A.2⟩

theorem gramMinimalConfiguration_pattern_determined {k : ℕ}
    (A B : GramMinimalConfiguration k) (hraw : A.2.val.val=B.2.val.val) : A.1=B.1 := by
  rw [←A.2.property,←B.2.property]
  exact gramMinimalPattern_eq_of_pairing_eq A.2.val B.2.val hraw

def gramMinimalConfigurationRaw {k : ℕ} (A : GramMinimalConfiguration k) :
    GramRawPairing k := A.2.val.val

theorem gramMinimalConfigurationRaw_injective {k : ℕ} :
    Function.Injective (gramMinimalConfigurationRaw (k := k)) := by
  rintro ⟨p,W,hW⟩ ⟨q,V,hV⟩ h
  have hp : p=q := gramMinimalConfiguration_pattern_determined ⟨p,W,hW⟩ ⟨q,V,hV⟩ h
  subst q
  have hWV : W=V := Subtype.ext h
  subst V
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `class_labels` -/

section

/-! # Exact numerical labels over the generated Gram Wick minimum

Sample class labels are arbitrary functions. Coordinate class labels need
only preserve the two unequal ports of every original Gram edge. Thus this
regrouping includes every numerical coalescence exactly and retains the
same original colored mate permutation throughout.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

noncomputable local instance gramCoalescenceQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev GramCoordinateClassLabels {k : ℕ} (p : GramWickPattern k) (d : ℕ) :=
  {c : Quotient p.coordinate → Fin d //
    ∀e,c (Quotient.mk p.coordinate (e,0))≠c (Quotient.mk p.coordinate (e,1))}

abbrev GramMinimalClassLabels {k : ℕ} (p : GramWickPattern k) (d m : ℕ) :=
  (Quotient p.sample → Fin m) × GramCoordinateClassLabels p d

noncomputable instance gramCoordinateClassLabelsFintype {k : ℕ}
    (p : GramWickPattern k) (d : ℕ) : Fintype (GramCoordinateClassLabels p d) := Fintype.ofFinite _

noncomputable instance gramMinimalClassLabelsFintype {k : ℕ}
    (p : GramWickPattern k) (d m : ℕ) : Fintype (GramMinimalClassLabels p d m) := Fintype.ofFinite _

def gramClassLabelsToLabeling {k d m : ℕ} {p : GramWickPattern k}
    (L : GramMinimalClassLabels p d m) : GramWickLabeling k d m where
  sample x := L.1 (Quotient.mk p.sample x)
  coordinate x := L.2.val (Quotient.mk p.coordinate x)
  coordinate_distinct := L.2.property

theorem gramClassLabelsToLabeling_injective {k d m : ℕ} (p : GramWickPattern k) :
    Function.Injective (gramClassLabelsToLabeling (p := p) (d := d) (m := m)) := by
  intro L K h
  apply Prod.ext
  · funext C
    induction C using Quotient.inductionOn with
    | h x => exact congrFun (congrArg GramWickLabeling.sample h) x
  · apply Subtype.ext
    funext C
    induction C using Quotient.inductionOn with
    | h x => exact congrFun (congrArg GramWickLabeling.coordinate h) x

/-- The same raw original pairing is valid under arbitrary compatible
class labels; label coincidences introduce no new pairing choices. -/
def gramClassLabelsPairing {k d m : ℕ} {p : GramWickPattern k}
    (L : GramMinimalClassLabels p d m) (W : GramPatternPairing p) :
    GramPatternPairing (gramClassLabelsToLabeling L).pattern := by
  refine ⟨W.val,?_⟩
  intro x
  apply Prod.ext
  · apply Quotient.sound
    exact congrArg L.1 (congrArg Prod.fst (W.property x))
  · apply Quotient.sound
    exact congrArg L.2.val (congrArg Prod.snd (W.property x))

abbrev GramLabeledConfiguration (k d m : ℕ) :=
  Σ l : GramWickLabeling k d m,GramPatternPairing l.pattern

abbrev GramMinimalLabeledConfiguration (k d m : ℕ) :=
  Σ C : GramMinimalConfiguration k,GramMinimalClassLabels C.1 d m

noncomputable instance gramLabeledConfigurationFintype (k d m : ℕ) :
    Fintype (GramLabeledConfiguration k d m) := Fintype.ofFinite _

noncomputable instance gramMinimalLabeledConfigurationFintype (k d m : ℕ) :
    Fintype (GramMinimalLabeledConfiguration k d m) := Fintype.ofFinite _

def gramLabeledConfigurationData {k d m : ℕ} (A : GramLabeledConfiguration k d m) :
    GramWickLabeling k d m × GramRawPairing k := ⟨A.1,A.2.val⟩

theorem gramLabeledConfigurationData_injective {k d m : ℕ} :
    Function.Injective (gramLabeledConfigurationData (k := k) (d := d) (m := m)) := by
  rintro ⟨l,W⟩ ⟨j,V⟩ h
  have hl : l=j := congrArg Prod.fst h
  subst j
  have hv : W=V := Subtype.ext (congrArg Prod.snd h)
  subst V
  rfl

def gramMinimalLabelsToConfiguration {k d m : ℕ}
    (X : GramMinimalLabeledConfiguration k d m) : GramLabeledConfiguration k d m :=
  ⟨gramClassLabelsToLabeling X.2,gramClassLabelsPairing X.2 X.1.2.val⟩

theorem gramMinimalLabelsToConfiguration_raw {k d m : ℕ}
    (X : GramMinimalLabeledConfiguration k d m) :
    (gramMinimalLabelsToConfiguration X).2.val=gramMinimalConfigurationRaw X.1 := rfl

theorem gramMinimalLabelsToConfiguration_injective {k d m : ℕ} :
    Function.Injective (gramMinimalLabelsToConfiguration (k := k) (d := d) (m := m)) := by
  rintro ⟨C,L⟩ ⟨D,K⟩ h
  have hc : C=D := gramMinimalConfigurationRaw_injective
    (congrArg (fun A : GramLabeledConfiguration k d m => A.2.val) h)
  subst D
  have hl : L=K := gramClassLabelsToLabeling_injective C.1 (congrArg Sigma.fst h)
  subst K
  rfl

/-- Actual numerical labels descend to their mate-generated classes.
They may take equal values on distinct generated classes. -/
noncomputable def gramMinimalCoreClassLabels {k d m : ℕ}
    (A : GramLabeledConfiguration k d m) :
    GramMinimalClassLabels (gramMinimalCore ⟨A.1.pattern,A.2⟩).1 d m := by
  let C := gramMinimalCore ⟨A.1.pattern,A.2⟩
  have hs := (gramMinimalCore_le (⟨A.1.pattern,A.2⟩ : GramPatternConfiguration k)).1
  have hc := (gramMinimalCore_le (⟨A.1.pattern,A.2⟩ : GramPatternConfiguration k)).2
  refine ⟨Quotient.lift A.1.sample (fun a b h => hs h),
    ⟨Quotient.lift A.1.coordinate (fun a b h => hc h),?_⟩⟩
  exact A.1.coordinate_distinct

theorem gramMinimalCoreClassLabels_toLabeling {k d m : ℕ}
    (A : GramLabeledConfiguration k d m) :
    gramClassLabelsToLabeling (gramMinimalCoreClassLabels A)=A.1 := by
  apply GramWickLabeling.ext <;> rfl

theorem gramMinimalLabelsToConfiguration_surjective {k d m : ℕ} :
    Function.Surjective (gramMinimalLabelsToConfiguration (k := k) (d := d) (m := m)) := by
  intro A
  refine ⟨⟨gramMinimalCore ⟨A.1.pattern,A.2⟩,gramMinimalCoreClassLabels A⟩,?_⟩
  apply gramLabeledConfigurationData_injective
  apply Prod.ext
  · exact gramMinimalCoreClassLabels_toLabeling A
  · rfl

/-- Exact quotient coalescence: every actual numerical Wick configuration
corresponds to one generated minimum, compatible class labels and the same
raw original-slot matching. -/
noncomputable def gramMinimalClassLabelEquiv (k d m : ℕ) :
    GramMinimalLabeledConfiguration k d m ≃ GramLabeledConfiguration k d m :=
  Equiv.ofBijective gramMinimalLabelsToConfiguration
    ⟨gramMinimalLabelsToConfiguration_injective,gramMinimalLabelsToConfiguration_surjective⟩

noncomputable def gramTracePairingPhysicalEquiv {k d m : ℕ}
    (l : GramTraceLabeling k d m) :
    GramTracePairing l.val ≃ GramPatternPairing (GramWickLabeling.ofRaw l).pattern := by
  have he : (GramWickLabeling.ofRaw l).numericCoordinate=gramTraceCoordinate l.val :=
    funext (GramWickLabeling.ofRaw_numericCoordinate l)
  change GlobalNumericPairing (fun _ : GramTraceFactor k => 1)
    (gramTraceCoordinate l.val) ≃ _
  rw [←he]
  exact (GramWickLabeling.ofRaw l).pairingEquiv

/-- Literal cyclic raw labels and physical generated-minimum labels are
exactly equivalent, before any cardinality or norm estimate is taken. -/
noncomputable def offdiagGramTraceMinimalClassLabelEquiv (k d m : ℕ) :
    OffdiagGramTraceWickConfiguration k d m ≃ GramMinimalLabeledConfiguration k d m :=
  (Equiv.sigmaCongr (gramTracePhysicalLabelingEquiv k d m)
    gramTracePairingPhysicalEquiv).trans (gramMinimalClassLabelEquiv k d m).symm

theorem gramMinimalClassLabels_card {k d m : ℕ} (p : GramWickPattern k) :
    Nat.card (GramMinimalClassLabels p d m)=
      m^Nat.card (Quotient p.sample)*Nat.card (GramCoordinateClassLabels p d) := by
  simp only [GramMinimalClassLabels,Nat.card_prod,Nat.card_fun,Nat.card_fin]

/-- An exact finite count, including insufficient numerical alphabets.
No falling-factorial approximation or refinement upper bound is used. -/
theorem offdiagGramTraceWickConfiguration_card_eq_minimal_class_labels (k d m : ℕ) :
    Nat.card (OffdiagGramTraceWickConfiguration k d m)=
      ∑ C : GramMinimalConfiguration k,
        m^Nat.card (Quotient C.1.sample)*Nat.card (GramCoordinateClassLabels C.1 d) := by
  rw [Nat.card_congr (offdiagGramTraceMinimalClassLabelEquiv k d m),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro C _
  exact gramMinimalClassLabels_card C.1

end EllipsoidFitting.Graph.CompressedLiftGram

end
