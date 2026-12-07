import graph.offdiag.gram.numeric.strip_state
import graph.offdiag.gram.numeric.dirty_at_label_equiv
import graph.offdiag.gram.actual.short_strip_counts
import graph.numeric

/-!
# Native degree fibers

This module collects the following parts, each in its own section:

- `native_terminal_equiv`: All external numeric terminals equal the native genuine short family
- `native_terminal_metadata`: Actual all-tag and segment metadata of the native terminal bridge
- `native_stream_equiv`: The exact independent stream family on external and native terminals
- `native_stream_degree`: Exact degree through the genuine independent terminal-stream bridge
-/

/-! ## `native_terminal_equiv` -/

section

/-! # All external numeric terminals equal the native genuine short family

The actual variable-length terminal is first repacked with all its labels.
Its derived scalar short scheme is bounded by the real occurrence ledger.
The label bijection then fixes the unique external cardinality, yielding
exactly the native91 family without any additional label entropy.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramActualLastTaggedShortSchemeNumericLabels (δ N : ℕ) (r : Fin N):=
  ΣS : GramActualLastTaggedShortCoreScheme δ,
    NumericRootedLabels (GramIntrinsicTaggedCorePort S.val.1.2.val.1) r S.val.2

noncomputable def gramActualLastShortTerminalLabelsEquiv (δ N : ℕ) (r : Fin N) :
    GramActualLastShortTerminalNumericLabels δ N r ≃
      GramActualLastTaggedShortSchemeNumericLabels δ N r:=
  numericRootedLabelSigmaEquiv r (gramActualLastShortTerminalEquiv δ)
    (fun t=>GramIntrinsicTaggedCorePort t.2.val.1.1)
    (fun S=>GramIntrinsicTaggedCorePort S.val.1.2.val.1)
    (fun t=>t.2.val.2.val) (fun S=>S.val.2)
    (fun _=>Equiv.refl _) (fun _=>rfl)

noncomputable def gramNumericShortTerminalAtSchemeEquiv (δ N : ℕ) (r : Fin N) :
    GramNumericShortTerminal δ N r ≃ GramActualLastTaggedShortSchemeNumericLabels δ N r:=
  (gramNumericShortTerminalLabelsEquiv δ N r).trans
    (gramActualLastShortTerminalLabelsEquiv δ N r)

abbrev GramNumericAllShortTerminal (δ : ℕ):=
  ΣL : ℕ,GramNumericShortTerminal δ (L+1) (0 : Fin (L+1))

noncomputable def gramNumericShortTerminalLabelSwap (δ : ℕ) :
    (ΣL : ℕ,GramActualLastTaggedShortSchemeNumericLabels δ (L+1) (0 : Fin (L+1))) ≃
      (ΣS : GramActualLastTaggedShortCoreScheme δ,
        ΣL : ℕ,NumericRootedLabels (GramIntrinsicTaggedCorePort S.val.1.2.val.1)
          (0 : Fin (L+1)) S.val.2) where
  toFun x:=⟨x.2.1,x.1,x.2.2⟩
  invFun x:=⟨x.2.1,x.1,x.2.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

noncomputable def gramNumericAllShortTerminalEquiv (δ : ℕ) :
    GramNumericAllShortTerminal δ ≃ GramActualLabeledShortCoreScheme δ:=
  ((Equiv.sigmaCongrRight (fun L=>gramNumericShortTerminalAtSchemeEquiv δ (L+1)
    (0 : Fin (L+1)))).trans (gramNumericShortTerminalLabelSwap δ)).trans
      (Equiv.sigmaCongrRight (fun S=>numericSuccRootedLabelsEquiv S.val.2))

theorem gramNumericAllShortTerminalEquiv_length {δ : ℕ} (X : GramNumericAllShortTerminal δ) :
    (gramNumericAllShortTerminalEquiv δ X).core.1.val=X.2.val.index+1:=rfl

theorem gramNumericAllShortTerminalEquiv_weight {δ : ℕ} (X : GramNumericAllShortTerminal δ)
    (d m : ℕ) : gramMinimalColorWeight (gramNumericAllShortTerminalEquiv δ X).core.2.val d m=
      gramMinimalColorWeight X.2.val.word.val.1 d m:=rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `native_terminal_metadata` -/

section

/-! # Actual all-tag and segment metadata of the native terminal bridge

The external positive carrier is cast solely by the real tag cardinality.
Every original label, least true-component representative and frozen or
dirty status is preserved. Coincident original attachment copies remain
separate labels throughout this bridge.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramNumericAllShortTerminalLabelCarrier {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) :
    Fin (X.1+1) ≃ (gramNumericAllShortTerminalEquiv δ X).Label:=
  finCongr (show X.1+1=Nat.card (GramIntrinsicTaggedCorePort
    (gramNumericAllShortTerminalEquiv δ X).pattern) from by
      change X.1+1=Nat.card (GramIntrinsicTaggedCorePort X.2.val.pattern)
      exact (Nat.card_fin (X.1+1)).symm.trans (Nat.card_congr X.2.val.word.val.2))

theorem gramNumericAllShortTerminalEquiv_label {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (i : Fin (X.1+1)) :
    (gramNumericAllShortTerminalEquiv δ X).labels.val
      (gramNumericAllShortTerminalLabelCarrier X i)=X.2.val.word.val.2 i:=by
  let z:=X.2.val.word.val.2 (0 : Fin (X.1+1))
  let x:ΣL : ℕ,NumericRootedLabels (GramIntrinsicTaggedCorePort X.2.val.pattern)
      (0 : Fin (L+1)) z:=⟨X.1,⟨X.2.val.word.val.2,rfl⟩⟩
  change (numericSuccRootedLabelsEquiv z x).val (numericSuccRootedLabelCarrier z x i)=_
  exact numericSuccRootedLabelsEquiv_apply z x i

theorem gramNumericAllShortTerminalEquiv_labels {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) :
    (gramNumericAllShortTerminalEquiv δ X).labels.val=
      (gramNumericAllShortTerminalLabelCarrier X).symm.trans X.2.val.word.val.2:=by
  apply Equiv.ext
  intro j
  have h:=gramNumericAllShortTerminalEquiv_label X
    ((gramNumericAllShortTerminalLabelCarrier X).symm j)
  change (gramNumericAllShortTerminalEquiv δ X).labels.val j=
    X.2.val.word.val.2 ((gramNumericAllShortTerminalLabelCarrier X).symm j)
  simpa only [Equiv.apply_symm_apply] using h

theorem gramNumericAllShortTerminalEquiv_representative {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (i : Fin (X.1+1)) :
    (gramNumericAllShortTerminalEquiv δ X).representative
      (gramNumericAllShortTerminalLabelCarrier X i)=
        gramNumericAllShortTerminalLabelCarrier X
          (gramNumericLabeledRepresentative X.2.val.word.val i):=by
  change finiteLabelSegmentRepresentative (gramNumericAllShortTerminalEquiv δ X).labels.val
      (gramIntrinsicTaggedCorePortSegment X.2.val.pattern) _
      (gramNumericAllShortTerminalLabelCarrier X i)=_
  rw [gramNumericAllShortTerminalEquiv_labels]
  exact finiteLabelSegmentRepresentative_finCongr X.2.val.word.val.2
    (gramIntrinsicTaggedCorePortSegment X.2.val.pattern)
    (gramIntrinsicTaggedCorePortSegment_surjective X.2.val.pattern X.2.val.pairing (by omega)
      ⟨(X.2.val.word.val.2 i).1.val,(X.2.val.word.val.2 i).1.property⟩) _ i

theorem gramNumericAllShortTerminalEquiv_frozen_iff {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (i : Fin (X.1+1)) :
    (gramNumericAllShortTerminalEquiv δ X).frozen
      (gramNumericAllShortTerminalLabelCarrier X i) ↔
        Nat.card (GramIntrinsicSegmentPhysicalEdge X.2.val.pattern
          (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i)))≤2:=by
  change Nat.card (GramIntrinsicSegmentPhysicalEdge X.2.val.pattern
    (gramIntrinsicTaggedCorePortSegment X.2.val.pattern
      ((gramNumericAllShortTerminalEquiv δ X).labels.val
        (gramNumericAllShortTerminalLabelCarrier X i))))≤2 ↔ _
  rw [gramNumericAllShortTerminalEquiv_label]

theorem gramNumericAllShortTerminalEquiv_dirty_iff {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (i : Fin (X.1+1)) :
    (gramNumericAllShortTerminalEquiv δ X).dirty
      (gramNumericAllShortTerminalLabelCarrier X i) ↔
        gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
          (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i)):=by
  change gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
    (gramIntrinsicTaggedCorePortSegment X.2.val.pattern
      ((gramNumericAllShortTerminalEquiv δ X).labels.val
        (gramNumericAllShortTerminalLabelCarrier X i))) ↔ _
  rw [gramNumericAllShortTerminalEquiv_label]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `native_stream_equiv` -/

section

/-! # The exact independent stream family on external and native terminals

Every external true representative carries an arbitrary orientation list;
all other labels and physical bases one/two are empty. The unique actual
carrier cast identifies this with precisely the native independent family.
No original raw-word reconstruction is assumed in this terminal bridge.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

structure GramNumericShortTerminalStreams {δ : ℕ} (X : GramNumericAllShortTerminal δ) where
  orientations : Fin (X.1+1) → List (Equiv.Perm (Fin 2))
  nonrepresentative_empty : ∀i,gramNumericLabeledRepresentative X.2.val.word.val i≠i  →  orientations i=[]
  frozen_empty : ∀i,Nat.card (GramIntrinsicSegmentPhysicalEdge X.2.val.pattern
    (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i)))≤2  →  orientations i=[]

@[ext] theorem GramNumericShortTerminalStreams.ext {δ : ℕ} {X : GramNumericAllShortTerminal δ}
    (u v : GramNumericShortTerminalStreams X) (h : ∀i,u.orientations i=v.orientations i) : u=v:=by
  cases u with
  | mk a ha hb=>
    cases v with
    | mk b hc hd=>
      have he:a=b:=funext h
      subst b
      rfl

noncomputable def gramNumericShortTerminalStreamsToNative {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (u : GramNumericShortTerminalStreams X) :
    GramActualLabeledStripStreams (gramNumericAllShortTerminalEquiv δ X) where
  orientations j:=u.orientations ((gramNumericAllShortTerminalLabelCarrier X).symm j)
  nonrepresentative_empty:=by
    intro j hn
    let E:=gramNumericAllShortTerminalLabelCarrier X
    let i:=E.symm j
    apply u.nonrepresentative_empty i
    intro hi
    apply hn
    have hr:=gramNumericAllShortTerminalEquiv_representative X i
    change (gramNumericAllShortTerminalEquiv δ X).representative (E i)=
      E (gramNumericLabeledRepresentative X.2.val.word.val i) at hr
    rw [hi] at hr
    simpa only [i,Equiv.apply_symm_apply] using hr
  frozen_empty:=by
    intro j hj
    let E:=gramNumericAllShortTerminalLabelCarrier X
    apply u.frozen_empty (E.symm j)
    apply (gramNumericAllShortTerminalEquiv_frozen_iff X (E.symm j)).mp
    simpa only [E,Equiv.apply_symm_apply] using hj

noncomputable def gramNumericShortTerminalStreamsOfNative {δ : ℕ}
    (X : GramNumericAllShortTerminal δ)
    (u : GramActualLabeledStripStreams (gramNumericAllShortTerminalEquiv δ X)) :
    GramNumericShortTerminalStreams X where
  orientations i:=u.orientations (gramNumericAllShortTerminalLabelCarrier X i)
  nonrepresentative_empty:=by
    intro i hn
    apply u.nonrepresentative_empty
    intro hi
    rw [gramNumericAllShortTerminalEquiv_representative] at hi
    exact hn ((gramNumericAllShortTerminalLabelCarrier X).injective hi)
  frozen_empty:=by
    intro i hi
    exact u.frozen_empty _ ((gramNumericAllShortTerminalEquiv_frozen_iff X i).mpr hi)

noncomputable def gramNumericShortTerminalStreamsEquiv {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) : GramNumericShortTerminalStreams X ≃
      GramActualLabeledStripStreams (gramNumericAllShortTerminalEquiv δ X) where
  toFun:=gramNumericShortTerminalStreamsToNative X
  invFun:=gramNumericShortTerminalStreamsOfNative X
  left_inv u:=by
    apply GramNumericShortTerminalStreams.ext
    intro i
    exact congrArg u.orientations ((gramNumericAllShortTerminalLabelCarrier X).symm_apply_apply i)
  right_inv u:=by
    apply GramActualLabeledStripStreams.ext
    intro i
    exact congrArg u.orientations ((gramNumericAllShortTerminalLabelCarrier X).apply_symm_apply i)

abbrev GramNumericAllShortStripFamily (δ : ℕ):=
  ΣX : GramNumericAllShortTerminal δ,GramNumericShortTerminalStreams X

abbrev GramActualLabeledStripFamily (δ : ℕ):=
  ΣS : GramActualLabeledShortCoreScheme δ,GramActualLabeledStripStreams S

noncomputable def gramNumericNativeStripFamilyEquiv (δ : ℕ) :
    GramNumericAllShortStripFamily δ ≃ GramActualLabeledStripFamily δ:=
  Equiv.sigmaCongr (gramNumericAllShortTerminalEquiv δ) gramNumericShortTerminalStreamsEquiv

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `native_stream_degree` -/

section

/-! # Exact degree through the genuine independent terminal-stream bridge

All stream lengths and computed clean/dirty unit sums are transported by
the unique actual label-carrier cast. The original raw degree is the real
terminal length plus twice each clean and once each dirty extension.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramNumericShortTerminalStreamsEquiv_orientation {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (u : GramNumericShortTerminalStreams X)
    (i : Fin (X.1+1)) :
    (gramNumericShortTerminalStreamsEquiv X u).orientations
      (gramNumericAllShortTerminalLabelCarrier X i)=u.orientations i:=by
  exact congrArg u.orientations ((gramNumericAllShortTerminalLabelCarrier X).symm_apply_apply i)

end EllipsoidFitting.Graph.CompressedLiftGram

end
