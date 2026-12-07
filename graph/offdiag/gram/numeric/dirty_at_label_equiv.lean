import graph.offdiag.gram.numeric.step_kind
import graph.offdiag.gram.numeric.clean_at_label_equiv
import graph.offdiag.gram.clean.last_state
import graph.offdiag.gram.clean.step_source_weights
import graph.offdiag.gram.dirty.step_source_weights
import graph.offdiag.gram.last.short_terminal_equiv

/-!
# Clean and dirty step kinds

This module collects the following parts, each in its own section:

- `short_terminal_labels`: Zero-unit numeric terminals retain all original labels
- `step_kinds`: The clean and dirty primitives as instances of `GramNumericStepKind`

The clean primitive inserts two covered original edges at weight `m d(d-1)/d⁴`; the dirty
primitive inserts one dirty original edge at weight `m/d²`. All numeric constructions over them come
from `graph.offdiag.gram.numeric.step_kind`.
-/

/-! ## `short_terminal_labels` -/

section

/-! # Zero-unit numeric terminals retain all original labels

The zero-unit condition is exactly the actual all-segment shortness
condition. Repacking the genuine word and all its rooted labels yields
a literal inverse presentation, before any numeric carrier is eliminated.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramNumericShortTerminal (δ N : ℕ) (r : Fin N):=
  {X : GramNumericStripState N r // X.units=0 ∧ X.deficit.toNat=δ}

abbrev GramActualLastShortTerminalNumericLabels (δ N : ℕ) (r : Fin N):=
  Σt : GramActualLastShortTerminal δ,
    NumericRootedLabels (GramIntrinsicTaggedCorePort t.2.val.1.1) r t.2.val.2.val

noncomputable def gramNumericShortTerminalToLabels {δ N : ℕ} {r : Fin N}
    (X : GramNumericShortTerminal δ N r) : GramActualLastShortTerminalNumericLabels δ N r:=by
  let Y:=gramNumericActiveLastState r X.val.word
  have hs:∀C : GramIntrinsicCoreSegmentClass X.val.pattern,
      Nat.card (GramIntrinsicSegmentPhysicalEdge X.val.pattern C)≤4:=
    (gramNumericLabeledTotalStripUnits_eq_zero_iff_segments X.val.word.val r).mp X.property.1
  exact ⟨⟨X.val.index,⟨Y,X.val.all_core,X.property.2,hs⟩⟩,⟨X.val.word.val.2,rfl⟩⟩

noncomputable def gramNumericShortTerminalOfLabels {δ N : ℕ} {r : Fin N}
    (Y : GramActualLastShortTerminalNumericLabels δ N r) : GramNumericShortTerminal δ N r:=by
  let W:=gramNumericLastStateWithLabels r Y.1.2.val Y.2.val Y.2.property
  let X:GramNumericStripState N r:=⟨⟨Y.1.1,W⟩,Y.1.2.property.1⟩
  have ht:X.units=0:=
    (gramNumericLabeledTotalStripUnits_eq_zero_iff_segments W.val r).mpr Y.1.2.property.2.2
  exact ⟨X,ht,Y.1.2.property.2.1⟩

noncomputable def gramNumericShortTerminalLabelsEquiv (δ N : ℕ) (r : Fin N) :
    GramNumericShortTerminal δ N r ≃ GramActualLastShortTerminalNumericLabels δ N r where
  toFun:=gramNumericShortTerminalToLabels
  invFun:=gramNumericShortTerminalOfLabels
  left_inv:=by
    rintro ⟨⟨⟨n,⟨⟨A,e⟩,hr⟩⟩,hf⟩,ht,hd⟩
    rfl
  right_inv:=by
    rintro ⟨⟨n,⟨⟨A,⟨z,hz⟩⟩,hf,hd,hs⟩⟩,⟨e,he⟩⟩
    change Fin N ≃ GramIntrinsicTaggedCorePort A.1 at e
    change e r=z at he
    subst z
    rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `step_kinds` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- The clean primitive: two covered original edges, from an enabled clean state. -/
noncomputable def gramCleanStepKind : GramNumericStepKind where
  shift := 2
  Enabled := GramCleanStateEnabled
  Long := GramCleanStateLong
  prim := gramCleanLastPrimitiveEquiv
  tags u := gramCleanLastStateReaderTaggedPortEquiv u.2.val u.2.property.1 u.2.property.2.1 u.1
  tags_root u := gramCleanLastStateReaderTaggedPortEquiv_root u.2.val u.2.property.1 u.2.property.2.1 u.1
  segments u := gramCleanLastStateReaderSegmentEquiv u.2.val u.2.property.1 u.2.property.2.1 u.1
  tags_segment u :=
    gramCleanLastStateReaderTaggedPort_segment u.2.val u.2.property.1 u.2.property.2.1 u.1
  length_other u :=
    gramCleanLastStateReaderTaggedPort_normalForm_other u.2.val u.2.property.1 u.2.property.2.1 u.1
  length_selected u w hC :=
    gramCleanLastStateReaderTaggedPort_normalForm_selected u.2.val u.2.property.1 u.2.property.2.1
      u.1 w hC (by rw [← hC]; exact (gramCleanStateEnabled_actual _ u.2.property).2.2)
  clean_iff u :=
    gramCleanLastStateReaderTaggedPort_clean_iff u.2.val u.2.property.1 u.2.property.2.1 u.1
  deficit u := gramCleanLastStateReader_deficit u.2.val u.2.property.1 u.2.property.2.1 u.1
  enabled_all_core X h := (gramCleanStateEnabled_actual X h).1
  long_all_core _ h := h.1
  long_length _ h := h.2.2
  shift_le := le_rfl
  coveredGain := 2
  dirtyGain := 0
  gain := rfl
  covered_card u := gramCleanLastStateReader_covered_card u.2.val u.2.property.1 u.2.property.2.1 u.1
  weightFactor d m := (m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4
  weight u d m := by
    simp only [gramMinimalColorWeight_eq_generated, gramMinimalConfigurationRaw]
    exact gramCleanLastStateReader_weight u.2.val u.2.property.1 u.2.property.2.1 u.1 d m

/-- The dirty primitive: one dirty original edge, from an enabled dirty state. -/
noncomputable def gramDirtyStepKind : GramNumericStepKind where
  shift := 1
  Enabled := GramDirtyStateEnabled
  Long := GramDirtyStateLong
  prim := gramDirtyLastPrimitiveEquiv
  tags := gramDirtyLastPrimitiveTags
  tags_root := gramDirtyLastPrimitiveTags_root
  segments := gramDirtyLastPrimitiveSegments
  tags_segment := gramDirtyLastPrimitiveTags_segment
  length_other := gramDirtyLastPrimitiveTag_normalForm_other
  length_selected := gramDirtyLastPrimitiveTag_normalForm_selected
  clean_iff u w := by
    simpa only [gramIntrinsicDirtyOriginalEdges, Finset.mem_sdiff, Finset.mem_univ, true_and,
      not_not] using not_congr (gramDirtyLastPrimitiveTags_dirty_iff u w)
  deficit := gramDirtyLastPrimitiveEquiv_deficit
  enabled_all_core _ h := h.1
  long_all_core _ h := h.1
  long_length _ h := h.2.2
  shift_le := by norm_num
  coveredGain := 0
  dirtyGain := 1
  gain := rfl
  covered_card := gramDirtyLastPrimitiveEquiv_covered_card
  weightFactor d m := (m : ℝ)*(d : ℝ)⁻¹^2
  weight := gramDirtyLastPrimitiveEquiv_weight

end EllipsoidFitting.Graph.CompressedLiftGram

end
