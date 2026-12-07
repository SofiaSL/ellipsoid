import graph.offdiag.gram.numeric.labeled
import graph.offdiag.gram.clean.last_writer_tags
import graph.numeric
import graph.offdiag.gram.clean.last_state

/-!
# Clean at label equiv

This module collects the following parts, each in its own section:

- `active_last_state`: Actual active last states with a fixed numeric label carrier
- `clean_enabled_actual`: Clean enabledness through the actual proper presentation

The clean primitive at a numeric label is the clean instance of the step-kind interface
(`graph.offdiag.gram.numeric.step_kind`).
-/

/-! ## `active_last_state` -/

section

/-! # Actual active last states with a fixed numeric label carrier

Passing to the selected genuine last tag forgets no numeric labels: the
label equivalence remains separately available and reconstructs the whole
numeric configuration. These are literal state conversions, not an
assumed graph decoder or a strip-family equivalence.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- The actual last-rooted state at the fixed active numeric label. -/
noncomputable def gramNumericActiveLastState {n N : ℕ} (i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration n N i) :
    GramActualTaggedLastRootConfiguration n :=
  ⟨X.val.1,⟨X.val.2 i,X.property⟩⟩

/-- Restore all fixed numeric labels around a genuine actual last state. -/
noncomputable def gramNumericLastStateWithLabels {n N : ℕ} (i : Fin N)
    (Y : GramActualTaggedLastRootConfiguration n)
    (e : Fin N ≃ GramIntrinsicTaggedCorePort Y.1.1) (hi : e i=Y.2.val) :
    GramNumericLabeledLastRootConfiguration n N i :=
  ⟨⟨Y.1,e⟩,(congrArg (fun z=> (gramIntrinsicTaggedCorePort_original z).1) hi).trans Y.2.property⟩

@[simp] theorem gramNumericActiveLastState_root {n N : ℕ} (i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration n N i) :
    (gramNumericActiveLastState i X).2.val=X.val.2 i := rfl

@[simp] theorem gramNumericLastStateWithLabels_labels {n N : ℕ} (i : Fin N)
    (Y : GramActualTaggedLastRootConfiguration n)
    (e : Fin N ≃ GramIntrinsicTaggedCorePort Y.1.1) (hi : e i=Y.2.val) :
    (gramNumericLastStateWithLabels i Y e hi).val.2=e := rfl

@[simp] theorem gramNumericActiveLastState_withLabels {n N : ℕ} (i : Fin N)
    (Y : GramActualTaggedLastRootConfiguration n)
    (e : Fin N ≃ GramIntrinsicTaggedCorePort Y.1.1) (hi : e i=Y.2.val) :
    gramNumericActiveLastState i (gramNumericLastStateWithLabels i Y e hi)=Y := by
  apply gramActualTaggedLastRootConfiguration_ext
  · rfl
  · exact congrArg (fun z=>(gramIntrinsicTaggedCorePort_original z).2) hi
  · exact congrArg gramIntrinsicTaggedCorePortKind hi

@[simp] theorem gramNumericLastStateWithLabels_active {n N : ℕ} (i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration n N i) :
    gramNumericLastStateWithLabels i (gramNumericActiveLastState i X) X.val.2 rfl=X := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_enabled_actual` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def GramCleanStateActualEnabled {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) : Prop :=
  (∀ v : GramIntrinsicDamagedVertex X.1.1, GramIntrinsicBridgeCore X.1.1 v) ∧
    (gramIntrinsicTaggedCorePort_original X.2.val).1 ∈ gramIntrinsicCoveredEdges X.1.1 ∧
      2 < gramCleanPrimitiveRootLength X

/-- Canonical generated presentation is the same proper actual state;
enabledness therefore gives the real lower physical length bound. -/
theorem gramCleanStateEnabled_actual {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) (h : GramCleanStateEnabled X) :
    GramCleanStateActualEnabled X := by
  have he := gramCleanReaderCanonicalOldLastState_eq X
  change GramCleanStateActualEnabled
    (gramCleanReaderOldLastState X.1.1 X.1.2.val (gramCleanLastStateCanonicalRoot X)
      (gramCleanLastStateCanonicalRoot_last X)) at h
  exact Eq.mp (congrArg GramCleanStateActualEnabled he) h

/-- The converse uses the same proved equality of proper presentations. -/
theorem gramCleanStateActualEnabled_enabled {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) (h : GramCleanStateActualEnabled X) :
    GramCleanStateEnabled X := by
  have he := gramCleanReaderCanonicalOldLastState_eq X
  have hc := Eq.mp (congrArg GramCleanStateActualEnabled he.symm) h
  exact hc

end EllipsoidFitting.Graph.CompressedLiftGram

end
