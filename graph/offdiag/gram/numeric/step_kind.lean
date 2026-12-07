import graph.offdiag.gram.numeric.strip_state
import graph.offdiag.gram.actual.short_strip_counts
import graph.offdiag.gram.dirty.source_state_segments
import graph.offdiag.gram.rooted.local_word_family
import graph.numeric

/-!
# Clean and dirty strip steps through one interface

A strip step inserts an actual primitive at the active label of a numeric configuration. The clean
and dirty primitives differ only in their data: the length they add, their enabled and long
predicates, the primitive equivalence on actual last-rooted states with its tag and segment
transports, and their source counts and weight. `GramNumericStepKind` packages that data. Everything
numeric is built once from it:

- `read` and `primEquiv`: the primitive with every external `Fin N` label retained;
- `atLabelEquiv`: the primitive at any active label, restoring the root;
- `stripStepEquiv`: the dynamic step on variable-length strip states;
- the metadata laws: representatives, strip bases and units, cleanliness, source counts, weight.

The clean and dirty instances are `gramCleanStepKind` and `gramDirtyStepKind`.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-! ## Shared numeric helpers -/

/-- Restrict the actual rerooting equivalence to any actual-state property. -/
noncomputable def gramNumericActivePredicateRerootEquiv {n N : ℕ} (r i : Fin N)
    (P : GramActualTaggedLastRootConfiguration n → Prop) :
    {X : GramNumericLabeledLastRootConfiguration n N r //
      P (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X))} ≃
    {Y : GramNumericLabeledLastRootConfiguration n N i // P (gramNumericActiveLastState i Y)} :=
  Equiv.subtypeEquiv (gramNumericLabeledRerootEquiv r i) (fun _ => Iff.rfl)

/-- Labels around an actual state with a property, presented over the actual states. -/
noncomputable def gramNumericStateLabelsEquiv {n N : ℕ} (i : Fin N) (T : Type)
    (P : GramActualTaggedLastRootConfiguration n → Prop) :
    (T × {X : GramNumericLabeledLastRootConfiguration n N i // P (gramNumericActiveLastState i X)}) ≃
      Σ u : T × {Y : GramActualTaggedLastRootConfiguration n // P Y},
        NumericRootedLabels (GramIntrinsicTaggedCorePort u.2.val.1.1) i u.2.val.2.val where
  toFun u := ⟨(u.1, ⟨gramNumericActiveLastState i u.2.val, u.2.property⟩), ⟨u.2.val.val.2, rfl⟩⟩
  invFun u := ⟨u.1.1, ⟨gramNumericLastStateWithLabels i u.1.2.val u.2.val u.2.property,
    Eq.mp (congrArg P (gramNumericActiveLastState_withLabels i u.1.2.val u.2.val u.2.property)).symm
      u.1.2.property⟩⟩
  left_inv u := by
    rcases u with ⟨π, ⟨X, hX⟩⟩
    rfl
  right_inv u := by
    rcases u with ⟨⟨π, ⟨⟨A, ⟨z, hz⟩⟩, hY⟩⟩, ⟨e, he⟩⟩
    change Fin N ≃ GramIntrinsicTaggedCorePort A.1 at e
    change e i = z at he
    subst z
    rfl

/-- Injectivity through a natural index shift. -/
theorem gramNumericStripIndexedMap_injective {A B : ℕ → Type*} (c : ℕ)
    (f : ∀ n, A n → B (n+c)) (hf : ∀ n, Function.Injective (f n)) :
    Function.Injective (fun x : Sigma A => (⟨x.1+c, f x.1 x.2⟩ : Sigma B)) := by
  rintro ⟨n, x⟩ ⟨m, y⟩ h
  obtain rfl : n = m := Nat.add_right_cancel (congrArg Sigma.fst h)
  obtain rfl := hf n (eq_of_heq (Sigma.mk.inj h).2)
  rfl

/-- Surjectivity of a shifted indexed subtype map. -/
theorem gramNumericStripIndexedSubtypeRead_covers
    {A B : ℕ → Type*} (c : ℕ) (Q : ∀ n, B (n+c) → Prop)
    (f : ∀ n, A n ≃ {b : B (n+c) // Q n b}) (m : ℕ) (Y : {b : B (m+c) // Q m b}) :
    ∃ t : Sigma A, (⟨t.1+c, (f t.1 t.2).val⟩ : Sigma B) = ⟨m+c, Y.val⟩ := by
  obtain ⟨u, hu⟩ := (f m).surjective Y
  exact ⟨⟨m, u⟩, congrArg (fun T : {b : B (m+c) // Q m b} => (⟨m+c, T.val⟩ : Sigma B)) hu⟩

theorem GramCanonicalStripLength.two_lt_decode_iff (L : GramCanonicalStripLength) :
    2 < L.decode ↔ 2 ≤ L.base.val := by
  constructor
  · intro hl
    by_contra hb
    have hu := L.frozen (by omega)
    unfold GramCanonicalStripLength.decode at hl
    omega
  · intro hb
    unfold GramCanonicalStripLength.decode
    omega

theorem gramNumericLabeledNormalize_minimalWeight {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) (d m : ℕ) :
    gramMinimalColorWeight (gramNumericLabeledNormalize X i).val.1 d m =
      gramMinimalColorWeight X.1 d m := by
  simpa only [gramMinimalColorWeight_eq_generated, gramMinimalConfigurationRaw] using
    gramNumericLabeledNormalize_weight X i d m

namespace GramNumericStripState
variable {N : ℕ} {r : Fin N}
noncomputable def unit (X : GramNumericStripState N r) (i : Fin N) : ℕ :=
  gramNumericLabeledStripUnits X.word.val i
noncomputable def representative (X : GramNumericStripState N r) (i : Fin N) : Fin N :=
  gramNumericLabeledRepresentative X.word.val i
noncomputable def physicalLength (X : GramNumericStripState N r) (i : Fin N) : ℕ :=
  Nat.card (GramIntrinsicSegmentPhysicalEdge X.pattern
    (gramIntrinsicTaggedCorePortSegment X.pattern (X.word.val.2 i)))
noncomputable def allowed (X : GramNumericStripState N r) (i : Fin N) : Prop :=
  X.representative i = i ∧ 2 < X.physicalLength i
noncomputable def clean (X : GramNumericStripState N r) (i : Fin N) : Prop :=
  (gramIntrinsicTaggedCorePort_original (X.word.val.2 i)).1 ∈ gramIntrinsicCoveredEdges X.pattern

theorem unit_pos_iff (X : GramNumericStripState N r) (i : Fin N) :
    0 < X.unit i ↔ X.representative i = i ∧ 4 < X.physicalLength i :=
  gramNumericLabeledStripUnits_pos_iff X.word.val i

theorem allowed_iff_base (X : GramNumericStripState N r) (i : Fin N) :
    X.allowed i ↔ X.representative i = i ∧
      2 ≤ (gramNumericLabeledStripLength X.word.val i).base.val := by
  unfold allowed physicalLength
  rw [← gramNumericLabeledStripLength_decode, GramCanonicalStripLength.two_lt_decode_iff]

end GramNumericStripState

/-! ## The step-kind interface -/

/-- The data of a strip-step kind: an actual primitive adding `shift` original edges, from enabled
last-rooted states and an orientation onto long ones, with its transport of tagged ports and
segments, its effect on strip lengths, cleanliness and deficit, and its source counts and weight. -/
structure GramNumericStepKind where
  shift : ℕ
  Enabled : ∀ {n : ℕ}, GramActualTaggedLastRootConfiguration n → Prop
  Long : ∀ {n : ℕ}, GramActualTaggedLastRootConfiguration n → Prop
  prim : ∀ n, Equiv.Perm (Fin 2) × {X : GramActualTaggedLastRootConfiguration n // Enabled X} ≃
    {X : GramActualTaggedLastRootConfiguration (n+shift) // Long X}
  tags : ∀ {n} (u : Equiv.Perm (Fin 2) × {X : GramActualTaggedLastRootConfiguration n // Enabled X}),
    GramIntrinsicTaggedCorePort u.2.val.1.1 ≃ GramIntrinsicTaggedCorePort (prim n u).val.1.1
  tags_root : ∀ {n} u, tags (n := n) u u.2.val.2.val = (prim n u).val.2.val
  segments : ∀ {n} (u : Equiv.Perm (Fin 2) × {X : GramActualTaggedLastRootConfiguration n // Enabled X}),
    GramIntrinsicCoreSegmentClass u.2.val.1.1 ≃ GramIntrinsicCoreSegmentClass (prim n u).val.1.1
  tags_segment : ∀ {n} u w, gramIntrinsicTaggedCorePortSegment (prim n u).val.1.1 (tags u w) =
    segments u (gramIntrinsicTaggedCorePortSegment u.2.val.1.1 w)
  length_other : ∀ {n} u w,
    gramIntrinsicTaggedCorePortSegment u.2.val.1.1 u.2.val.2.val ≠
      gramIntrinsicTaggedCorePortSegment u.2.val.1.1 w →
    gramIntrinsicSegmentStripLength (prim n u).val.1.1
        (gramIntrinsicTaggedCorePortSegment (prim n u).val.1.1 (tags u w)) =
      gramIntrinsicSegmentStripLength u.2.val.1.1 (gramIntrinsicTaggedCorePortSegment u.2.val.1.1 w)
  length_selected : ∀ {n} u w,
    gramIntrinsicTaggedCorePortSegment u.2.val.1.1 u.2.val.2.val =
      gramIntrinsicTaggedCorePortSegment u.2.val.1.1 w →
    (gramIntrinsicSegmentStripLength (prim n u).val.1.1
        (gramIntrinsicTaggedCorePortSegment (prim n u).val.1.1 (tags u w))).base =
      (gramIntrinsicSegmentStripLength u.2.val.1.1
        (gramIntrinsicTaggedCorePortSegment u.2.val.1.1 w)).base ∧
    (gramIntrinsicSegmentStripLength (prim n u).val.1.1
        (gramIntrinsicTaggedCorePortSegment (prim n u).val.1.1 (tags u w))).units =
      (gramIntrinsicSegmentStripLength u.2.val.1.1
        (gramIntrinsicTaggedCorePortSegment u.2.val.1.1 w)).units + 1
  clean_iff : ∀ {n} u w,
    (gramIntrinsicTaggedCorePort_original (tags (n := n) u w)).1 ∈
        gramIntrinsicCoveredEdges (prim n u).val.1.1 ↔
      (gramIntrinsicTaggedCorePort_original w).1 ∈ gramIntrinsicCoveredEdges u.2.val.1.1
  deficit : ∀ {n} u, gramDimensionDeficit (prim n u).val.1.1 = gramDimensionDeficit u.2.val.1.1
  enabled_all_core : ∀ {n} (X : GramActualTaggedLastRootConfiguration n), Enabled X →
    ∀ v : GramIntrinsicDamagedVertex X.1.1, GramIntrinsicBridgeCore X.1.1 v
  long_all_core : ∀ {n} (X : GramActualTaggedLastRootConfiguration n), Long X →
    ∀ v : GramIntrinsicDamagedVertex X.1.1, GramIntrinsicBridgeCore X.1.1 v
  long_length : ∀ {n} (X : GramActualTaggedLastRootConfiguration n), Long X →
    4 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
      (gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val))
  shift_le : shift ≤ 2
  coveredGain : ℕ
  dirtyGain : ℕ
  gain : coveredGain + dirtyGain = shift
  covered_card : ∀ {n} u, (gramIntrinsicCoveredEdges (prim n u).val.1.1).card =
    (gramIntrinsicCoveredEdges u.2.val.1.1).card + coveredGain
  weightFactor : ℕ → ℕ → ℝ
  weight : ∀ {n} u d m, gramMinimalColorWeight (prim n u).val.1 d m =
    weightFactor d m * gramMinimalColorWeight u.2.val.1 d m

namespace GramNumericStepKind
variable (K : GramNumericStepKind)

/-! ## The primitive with all numeric labels retained -/

/-- Numeric configurations at the active label whose actual state is enabled. -/
abbrev EnabledState (n N : ℕ) (i : Fin N) :=
  {X : GramNumericLabeledLastRootConfiguration n N i // K.Enabled (gramNumericActiveLastState i X)}

/-- Numeric configurations at the active label whose actual state is long. -/
abbrev LongState (n N : ℕ) (i : Fin N) :=
  {X : GramNumericLabeledLastRootConfiguration (n+K.shift) N i //
    K.Long (gramNumericActiveLastState i X)}

/-- The actual primitive, lifted to rooted labels by its tag transport. -/
noncomputable def labeledPrim (n : ℕ) {N : ℕ} (i : Fin N) :
    (Σ u : Equiv.Perm (Fin 2) × {X : GramActualTaggedLastRootConfiguration n // K.Enabled X},
      NumericRootedLabels (GramIntrinsicTaggedCorePort u.2.val.1.1) i u.2.val.2.val) ≃
    (Σ v : PUnit × {X : GramActualTaggedLastRootConfiguration (n+K.shift) // K.Long X},
      NumericRootedLabels (GramIntrinsicTaggedCorePort v.2.val.1.1) i v.2.val.2.val) :=
  numericRootedLabelSigmaEquiv i ((K.prim n).trans (Equiv.punitProd _).symm)
    (fun u => GramIntrinsicTaggedCorePort u.2.val.1.1)
    (fun v => GramIntrinsicTaggedCorePort v.2.val.1.1)
    (fun u => u.2.val.2.val) (fun v => v.2.val.2.val) K.tags K.tags_root

/-- The primitive on numeric configurations at the active label; every label is retained. -/
noncomputable def primEquiv (n : ℕ) {N : ℕ} (i : Fin N) :
    (Equiv.Perm (Fin 2) × K.EnabledState n N i) ≃ K.LongState n N i :=
  ((gramNumericStateLabelsEquiv i _ K.Enabled).trans (K.labeledPrim n i)).trans
    ((gramNumericStateLabelsEquiv i PUnit K.Long).symm.trans (Equiv.punitProd _))

section Read
variable {n N : ℕ} (i : Fin N) (X : GramNumericLabeledLastRootConfiguration n N i)
  (h : K.Enabled (gramNumericActiveLastState i X)) (π : Equiv.Perm (Fin 2))
local notation "U" => (Prod.mk π (Subtype.mk (gramNumericActiveLastState i X) h) :
  Equiv.Perm (Fin 2) × {X : GramActualTaggedLastRootConfiguration n // K.Enabled X})

/-- The primitive read at the active label. -/
noncomputable def read : GramNumericLabeledLastRootConfiguration (n+K.shift) N i :=
  (K.primEquiv n i (π, ⟨X, h⟩)).val

theorem read_val_fst : (K.read i X h π).val.1 = (K.prim n U).val.1 := rfl

theorem read_label (j : Fin N) : (K.read i X h π).val.2 j = K.tags U (X.val.2 j) := rfl

theorem read_all_core :
    ∀ v : GramIntrinsicDamagedVertex (K.read i X h π).val.1.1,
      GramIntrinsicBridgeCore (K.read i X h π).val.1.1 v :=
  K.long_all_core _ (K.prim n U).property

theorem read_deficit :
    gramDimensionDeficit (K.read i X h π).val.1.1 = gramDimensionDeficit X.val.1.1 :=
  K.deficit U

theorem read_covered_card :
    (gramIntrinsicCoveredEdges (K.read i X h π).val.1.1).card =
      (gramIntrinsicCoveredEdges X.val.1.1).card + K.coveredGain :=
  K.covered_card U

theorem read_weight (d m : ℕ) :
    gramMinimalColorWeight (K.read i X h π).val.1 d m =
      K.weightFactor d m * gramMinimalColorWeight X.val.1 d m :=
  K.weight U d m

theorem read_representative (j : Fin N) :
    gramNumericLabeledRepresentative (K.read i X h π).val j =
      gramNumericLabeledRepresentative X.val j := by
  unfold gramNumericLabeledRepresentative
  exact finiteLabelSegmentRepresentative_transport X.val.2 (K.tags U) (K.segments U)
    (gramIntrinsicTaggedCorePortSegment X.val.1.1)
    (gramIntrinsicTaggedCorePortSegment (K.read i X h π).val.1.1)
    (gramIntrinsicTaggedCorePortSegment_surjective X.val.1.1 X.val.1.2.val (by omega)
      ⟨(X.val.2 j).1.val, (X.val.2 j).1.property⟩)
    (K.tags_segment U) j

theorem read_clean_iff (j : Fin N) :
    (gramIntrinsicTaggedCorePort_original ((K.read i X h π).val.2 j)).1 ∈
        gramIntrinsicCoveredEdges (K.read i X h π).val.1.1 ↔
      (gramIntrinsicTaggedCorePort_original (X.val.2 j)).1 ∈ gramIntrinsicCoveredEdges X.val.1.1 :=
  K.clean_iff U (X.val.2 j)

theorem read_stripLength_other (j : Fin N)
    (hne : gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i) ≠
      gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j)) :
    gramNumericLabeledStripLength (K.read i X h π).val j = gramNumericLabeledStripLength X.val j :=
  K.length_other U (X.val.2 j) hne

theorem read_stripLength_selected (j : Fin N)
    (hC : gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i) =
      gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j)) :
    (gramNumericLabeledStripLength (K.read i X h π).val j).base =
        (gramNumericLabeledStripLength X.val j).base ∧
      (gramNumericLabeledStripLength (K.read i X h π).val j).units =
        (gramNumericLabeledStripLength X.val j).units + 1 :=
  K.length_selected U (X.val.2 j) hC

theorem read_stripBase (j : Fin N) :
    (gramNumericLabeledStripLength (K.read i X h π).val j).base =
      (gramNumericLabeledStripLength X.val j).base := by
  grind [read_stripLength_selected, read_stripLength_other]

theorem read_stripUnits (j : Fin N) (hri : gramNumericLabeledRepresentative X.val i = i) :
    gramNumericLabeledStripUnits (K.read i X h π).val j =
      gramNumericLabeledStripUnits X.val j + if i = j then 1 else 0 := by
  unfold gramNumericLabeledStripUnits
  simp only [read_representative]
  by_cases hj : gramNumericLabeledRepresentative X.val j = j
  · rw [ite_eq_left hj, ite_eq_left hj]
    by_cases hij : i = j
    · subst j
      rw [(K.read_stripLength_selected i X h π i rfl).2, ite_eq_left rfl]
    · have hne : gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i) ≠
          gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j) := by
        intro hC
        have hr := (gramNumericLabeledRepresentative_eq_iff_segment_eq X.val i j).mpr hC
        rw [hri, hj] at hr
        exact hij hr
      have hunit := congrArg GramCanonicalStripLength.units (K.read_stripLength_other i X h π j hne)
      simpa only [ite_eq_right hij, Nat.add_zero] using hunit
  · rw [ite_eq_right hj, ite_eq_right hj]
    have hij : i ≠ j := by intro h; subst j; exact hj hri
    rw [ite_eq_right hij]

end Read

/-! ## The primitive at any active label -/

/-- Numeric configurations rooted at `r` whose state at the active label `i` is enabled. -/
abbrev EnabledAt (n N : ℕ) (r i : Fin N) :=
  {X : GramNumericLabeledLastRootConfiguration n N r //
    K.Enabled (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X))}

/-- Numeric configurations rooted at `r` whose state at the active label `i` is long. -/
abbrev LongAt (n N : ℕ) (r i : Fin N) :=
  {X : GramNumericLabeledLastRootConfiguration (n+K.shift) N r //
    K.Long (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X))}

/-- Normalize to the active label, read the primitive, and restore the root. -/
noncomputable def atLabelEquiv (n : ℕ) {N : ℕ} (r i : Fin N) :
    (Equiv.Perm (Fin 2) × K.EnabledAt n N r i) ≃ K.LongAt n N r i :=
  ((Equiv.prodCongr (Equiv.refl _) (gramNumericActivePredicateRerootEquiv r i K.Enabled)).trans
    (K.primEquiv n i)).trans (gramNumericActivePredicateRerootEquiv r i K.Long).symm

section AtLabel
variable {n N : ℕ} (r i : Fin N) (u : Equiv.Perm (Fin 2) × K.EnabledAt n N r i)

theorem atLabelEquiv_apply :
    (K.atLabelEquiv n r i u).val = gramNumericLabeledNormalize (K.read i (gramNumericLabeledNormalize u.2.val.val i) u.2.property u.1).val r := rfl

theorem atLabelEquiv_all_core :
    ∀ v : GramIntrinsicDamagedVertex (K.atLabelEquiv n r i u).val.val.1.1,
      GramIntrinsicBridgeCore (K.atLabelEquiv n r i u).val.val.1.1 v :=
  gramNumericLabeledNormalize_all_core _ r (K.read_all_core i _ u.2.property u.1)

theorem atLabelEquiv_deficit :
    gramDimensionDeficit (K.atLabelEquiv n r i u).val.val.1.1 =
      gramDimensionDeficit u.2.val.val.1.1 :=
  (gramNumericLabeledNormalize_deficit (K.read i (gramNumericLabeledNormalize u.2.val.val i) u.2.property u.1).val r).trans
    ((K.read_deficit i _ u.2.property u.1).trans (gramNumericLabeledNormalize_deficit u.2.val.val i))

theorem atLabelEquiv_representative (j : Fin N) :
    gramNumericLabeledRepresentative (K.atLabelEquiv n r i u).val.val j =
      gramNumericLabeledRepresentative u.2.val.val j :=
  (gramNumericLabeledNormalize_representative (K.read i (gramNumericLabeledNormalize u.2.val.val i) u.2.property u.1).val r j).trans
    ((K.read_representative i _ u.2.property u.1 j).trans
      (gramNumericLabeledNormalize_representative u.2.val.val i j))

theorem atLabelEquiv_stripBase (j : Fin N) :
    (gramNumericLabeledStripLength (K.atLabelEquiv n r i u).val.val j).base =
      (gramNumericLabeledStripLength u.2.val.val j).base :=
  (congrArg GramCanonicalStripLength.base (gramNumericLabeledNormalize_stripLength (K.read i (gramNumericLabeledNormalize u.2.val.val i) u.2.property u.1).val r j)).trans
    ((K.read_stripBase i _ u.2.property u.1 j).trans
      (congrArg GramCanonicalStripLength.base (gramNumericLabeledNormalize_stripLength u.2.val.val i j)))

theorem atLabelEquiv_stripUnits (j : Fin N)
    (hri : gramNumericLabeledRepresentative u.2.val.val i = i) :
    gramNumericLabeledStripUnits (K.atLabelEquiv n r i u).val.val j =
      gramNumericLabeledStripUnits u.2.val.val j + if i = j then 1 else 0 := by
  have hi : gramNumericLabeledRepresentative (gramNumericLabeledNormalize u.2.val.val i).val i = i :=
    (gramNumericLabeledNormalize_representative u.2.val.val i i).trans hri
  exact (gramNumericLabeledNormalize_stripUnits (K.read i (gramNumericLabeledNormalize u.2.val.val i) u.2.property u.1).val r j).trans
    ((K.read_stripUnits i _ u.2.property u.1 j hi).trans
      (congrArg (fun l : ℕ => l + if i = j then 1 else 0)
        (gramNumericLabeledNormalize_stripUnits u.2.val.val i j)))

theorem atLabelEquiv_clean_iff (j : Fin N) :
    (gramIntrinsicTaggedCorePort_original ((K.atLabelEquiv n r i u).val.val.2 j)).1 ∈
        gramIntrinsicCoveredEdges (K.atLabelEquiv n r i u).val.val.1.1 ↔
      (gramIntrinsicTaggedCorePort_original (u.2.val.val.2 j)).1 ∈
        gramIntrinsicCoveredEdges u.2.val.val.1.1 :=
  (gramNumericLabeledNormalize_clean_iff (K.read i (gramNumericLabeledNormalize u.2.val.val i) u.2.property u.1).val r j).trans
    ((K.read_clean_iff i _ u.2.property u.1 j).trans
      (gramNumericLabeledNormalize_clean_iff u.2.val.val i j))

theorem atLabelEquiv_covered_card :
    (gramIntrinsicCoveredEdges (K.atLabelEquiv n r i u).val.val.1.1).card =
      (gramIntrinsicCoveredEdges u.2.val.val.1.1).card + K.coveredGain :=
  (gramNumericLabeledNormalize_covered_card (K.read i (gramNumericLabeledNormalize u.2.val.val i) u.2.property u.1).val r).trans
    ((K.read_covered_card i _ u.2.property u.1).trans
      (congrArg (· + K.coveredGain) (gramNumericLabeledNormalize_covered_card u.2.val.val i)))

theorem atLabelEquiv_dirty_card :
    (gramIntrinsicDirtyOriginalEdges (K.atLabelEquiv n r i u).val.val.1.1).card =
      (gramIntrinsicDirtyOriginalEdges u.2.val.val.1.1).card + K.dirtyGain := by
  have h := K.atLabelEquiv_covered_card r i u
  have hn := gramIntrinsicDirtyOriginalEdges_card_add_covered (K.atLabelEquiv n r i u).val.val.1.1
  have ho := gramIntrinsicDirtyOriginalEdges_card_add_covered u.2.val.val.1.1
  have hg := K.gain
  omega

theorem atLabelEquiv_weight (d m : ℕ) :
    gramMinimalColorWeight (K.atLabelEquiv n r i u).val.val.1 d m =
      K.weightFactor d m * gramMinimalColorWeight u.2.val.val.1 d m :=
  (gramNumericLabeledNormalize_minimalWeight (K.read i (gramNumericLabeledNormalize u.2.val.val i) u.2.property u.1).val r d m).trans
    ((K.read_weight i _ u.2.property u.1 d m).trans
      (congrArg (K.weightFactor d m * ·) (gramNumericLabeledNormalize_minimalWeight u.2.val.val i d m)))

end AtLabel

theorem enabledAt_all_core {n N : ℕ} (r i : Fin N) (X : K.EnabledAt n N r i) :
    ∀ v : GramIntrinsicDamagedVertex X.val.val.1.1, GramIntrinsicBridgeCore X.val.val.1.1 v := by
  have hb := gramNumericLabeledNormalize_all_core (gramNumericLabeledRerootEquiv r i X.val).val r
    (K.enabled_all_core _ X.property)
  have he := (gramNumericLabeledRerootEquiv r i).symm_apply_apply X.val
  change (∀ v : GramIntrinsicDamagedVertex
      ((gramNumericLabeledRerootEquiv r i).symm (gramNumericLabeledRerootEquiv r i X.val)).val.1.1,
    GramIntrinsicBridgeCore
      ((gramNumericLabeledRerootEquiv r i).symm (gramNumericLabeledRerootEquiv r i X.val)).val.1.1 v) at hb
  rwa [he] at hb

/-! ## The dynamic strip step -/

section Strip
variable {N : ℕ} (r i : Fin N)

/-- The step is enabled at the active label `i`. -/
noncomputable def StepEnabled {r : Fin N} (i : Fin N) (X : GramNumericStripState N r) : Prop :=
  K.Enabled (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X.word))

/-- The active label `i` carries a long segment of this kind. -/
noncomputable def StepLong {r : Fin N} (i : Fin N) (X : GramNumericStripState N r) : Prop :=
  K.Long (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X.word))

abbrev StepInput := Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // K.StepEnabled i X}

abbrev StepOutput := {X : GramNumericStripState N r // K.StepLong i X}

/-- The step input as a length-indexed record. -/
noncomputable def payload (u : K.StepInput r i) :
    Σ n : ℕ, Equiv.Perm (Fin 2) × K.EnabledAt n N r i :=
  ⟨u.2.val.index, u.1, ⟨u.2.val.word, u.2.property⟩⟩

private noncomputable def inputOfPayload (t : Σ n : ℕ, Equiv.Perm (Fin 2) × K.EnabledAt n N r i) :
    K.StepInput r i :=
  (t.2.1, ⟨⟨⟨t.1, t.2.2.val⟩, K.enabledAt_all_core r i t.2.2⟩, t.2.2.property⟩)

private theorem payload_inputOf (t : Σ n : ℕ, Equiv.Perm (Fin 2) × K.EnabledAt n N r i) :
    K.payload r i (K.inputOfPayload r i t) = t := by
  rcases t with ⟨n, π, X⟩
  rfl

private theorem payload_injective : Function.Injective (K.payload r i) := by
  rintro ⟨π, ⟨⟨⟨n, X⟩, hf⟩, he⟩⟩ ⟨σ, ⟨⟨⟨m, Y⟩, hg⟩, hh⟩⟩ hab
  obtain rfl : n = m := (Sigma.mk.inj hab).1
  have hp := eq_of_heq (Sigma.mk.inj hab).2
  obtain rfl : π = σ := congrArg Prod.fst hp
  obtain rfl : X = Y := congrArg (fun a : Equiv.Perm (Fin 2) × K.EnabledAt n N r i => a.2.val) hp
  rfl

/-- The data of the step's output, as a length-indexed word. -/
noncomputable def readData (u : Σ n : ℕ, Equiv.Perm (Fin 2) × K.EnabledAt n N r i) :
    Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r :=
  ⟨u.1+K.shift, (K.atLabelEquiv u.1 r i u.2).val⟩

private theorem readData_injective : Function.Injective (K.readData r i) :=
  gramNumericStripIndexedMap_injective
    (A := fun n => Equiv.Perm (Fin 2) × K.EnabledAt n N r i)
    (B := fun n => GramNumericLabeledLastRootConfiguration n N r) K.shift
    (fun n u => (K.atLabelEquiv n r i u).val)
    (fun n => Subtype.val_injective.comp (K.atLabelEquiv n r i).injective)

/-- The dynamic strip step. -/
noncomputable def stripStepRead (u : K.StepInput r i) : K.StepOutput r i :=
  ⟨⟨⟨_, (K.atLabelEquiv (K.payload r i u).1 r i (K.payload r i u).2).val⟩,
    K.atLabelEquiv_all_core r i (K.payload r i u).2⟩,
    (K.atLabelEquiv (K.payload r i u).1 r i (K.payload r i u).2).property⟩

theorem stripStepRead_data (u : K.StepInput r i) :
    (K.stripStepRead r i u).val.data = K.readData r i (K.payload r i u) := rfl

theorem stripStepRead_index (u : K.StepInput r i) :
    (K.stripStepRead r i u).val.index = u.2.val.index + K.shift := rfl

theorem stripStepRead_injective : Function.Injective (K.stripStepRead r i) := fun _ _ hab =>
  K.payload_injective r i (K.readData_injective r i
    (congrArg (fun Z : K.StepOutput r i => Z.val.data) hab))

theorem stripStepRead_surjective : Function.Surjective (K.stripStepRead r i) := by
  rintro ⟨⟨⟨n, X⟩, hf⟩, hl⟩
  have hn : 2 ≤ n := gramNumericLabeledLong_raw_index
    (gramNumericLabeledNormalize X.val i).val i
      (K.long_length (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X)) hl)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + K.shift := ⟨n - K.shift, by have := K.shift_le; omega⟩
  obtain ⟨t, ht⟩ := gramNumericStripIndexedSubtypeRead_covers
    (A := fun n => Equiv.Perm (Fin 2) × K.EnabledAt n N r i)
    (B := fun n => GramNumericLabeledLastRootConfiguration n N r) K.shift
    (fun _ X => K.Long (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X)))
    (fun n => K.atLabelEquiv n r i) m ⟨X, hl⟩
  refine ⟨K.inputOfPayload r i t, Subtype.ext (GramNumericStripState.ext _ _ ?_)⟩
  exact (K.stripStepRead_data r i _).trans
    ((congrArg (K.readData r i) (K.payload_inputOf r i t)).trans ht)

/-- The dynamic strip step as an equivalence. -/
noncomputable def stripStepEquiv : K.StepInput r i ≃ K.StepOutput r i :=
  Equiv.ofBijective (K.stripStepRead r i) ⟨K.stripStepRead_injective r i, K.stripStepRead_surjective r i⟩

section Laws
variable (u : K.StepInput r i)

theorem stripStepRead_deficit : (K.stripStepRead r i u).val.deficit = u.2.val.deficit :=
  K.atLabelEquiv_deficit r i (K.payload r i u).2

theorem stripStepRead_representative (j : Fin N) :
    (K.stripStepRead r i u).val.representative j = u.2.val.representative j :=
  K.atLabelEquiv_representative r i (K.payload r i u).2 j

theorem stripStepRead_unit (j : Fin N) (hri : u.2.val.representative i = i) :
    (K.stripStepRead r i u).val.unit j = u.2.val.unit j + if i = j then 1 else 0 :=
  K.atLabelEquiv_stripUnits r i (K.payload r i u).2 j hri

theorem stripStepRead_allowed_iff (j : Fin N) :
    (K.stripStepRead r i u).val.allowed j ↔ u.2.val.allowed j := by
  rw [GramNumericStripState.allowed_iff_base, GramNumericStripState.allowed_iff_base]
  exact and_congr (Iff.of_eq (congrArg (· = j) (K.stripStepRead_representative r i u j)))
    (Iff.of_eq (congrArg (fun b : Fin 4 => 2 ≤ b.val) (K.atLabelEquiv_stripBase r i (K.payload r i u).2 j)))

theorem stripStepRead_clean_iff (j : Fin N) :
    (K.stripStepRead r i u).val.clean j ↔ u.2.val.clean j :=
  K.atLabelEquiv_clean_iff r i (K.payload r i u).2 j

theorem stripStepRead_covered_card :
    (gramIntrinsicCoveredEdges (K.stripStepRead r i u).val.pattern).card =
      (gramIntrinsicCoveredEdges u.2.val.pattern).card + K.coveredGain :=
  K.atLabelEquiv_covered_card r i (K.payload r i u).2

theorem stripStepRead_dirty_card :
    (gramIntrinsicDirtyOriginalEdges (K.stripStepRead r i u).val.pattern).card =
      (gramIntrinsicDirtyOriginalEdges u.2.val.pattern).card + K.dirtyGain :=
  K.atLabelEquiv_dirty_card r i (K.payload r i u).2

theorem stripStepRead_weight (d m : ℕ) :
    gramMinimalColorWeight (K.stripStepRead r i u).val.word.val.1 d m =
      K.weightFactor d m * gramMinimalColorWeight u.2.val.word.val.1 d m :=
  K.atLabelEquiv_weight r i (K.payload r i u).2 d m

end Laws
end Strip

end GramNumericStepKind
end EllipsoidFitting.Graph.CompressedLiftGram
