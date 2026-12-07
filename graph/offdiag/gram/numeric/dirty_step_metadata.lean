import graph.offdiag.gram.numeric.dirty_at_label_equiv
import graph.offdiag.gram.numeric.native_degree_fibers

/-!
# Dirty step metadata

This module collects the following parts, each in its own section:

- `strip_domains`: Computed local domains of the actual independent strip family
- `allowed_native_streams`: The exact enabled-label mask of the native independent family
- `dirty_strip_domains`: Literal dirty domains of the computed strip system
-/

/-! ## `strip_domains` -/

section

/-! # Computed local domains of the actual independent strip family

A permitted label is the true minimum representative of a physical strip
whose base is three or four. The latter condition is preserved by strip
extension. The clean primitive domains are equivalent to literal old-edge
cleanliness and the actual lower/upper physical length inequalities.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

namespace GramNumericStripState
variable {N : ℕ} {r : Fin N}

theorem cleanStepEnabled_iff (X : GramNumericStripState N r) (i : Fin N) :
    gramCleanStepKind.StepEnabled i X ↔ X.clean i ∧ 2 < X.physicalLength i := by
  let Y := gramNumericLabeledRerootEquiv r i X.word
  have hlen : gramCleanPrimitiveRootLength (gramNumericActiveLastState i Y) = X.physicalLength i :=
    gramNumericLabeledNormalize_length X.word.val i i
  constructor
  · intro he
    have ha := gramCleanStateEnabled_actual (gramNumericActiveLastState i Y) he
    exact ⟨(gramNumericLabeledNormalize_clean_iff X.word.val i i).mp ha.2.1,
      Eq.mp (congrArg (fun l : ℕ => 2 < l) hlen) ha.2.2⟩
  · rintro ⟨hc, hl⟩
    apply gramCleanStateActualEnabled_enabled (gramNumericActiveLastState i Y)
    exact ⟨gramNumericLabeledNormalize_all_core X.word.val i X.all_core,
      (gramNumericLabeledNormalize_clean_iff X.word.val i i).mpr hc,
      Eq.mp (congrArg (fun l : ℕ => 2 < l) hlen.symm) hl⟩

theorem cleanStepLong_iff (X : GramNumericStripState N r) (i : Fin N) :
    gramCleanStepKind.StepLong i X ↔ X.clean i ∧ 4 < X.physicalLength i := by
  let Y := gramNumericLabeledRerootEquiv r i X.word
  have hlen : gramCleanPrimitiveRootLength (gramNumericActiveLastState i Y) = X.physicalLength i :=
    gramNumericLabeledNormalize_length X.word.val i i
  constructor
  · intro he
    exact ⟨(gramNumericLabeledNormalize_clean_iff X.word.val i i).mp he.2.1,
      Eq.mp (congrArg (fun l : ℕ => 4 < l) hlen) he.2.2⟩
  · rintro ⟨hc, hl⟩
    exact ⟨gramNumericLabeledNormalize_all_core X.word.val i X.all_core,
      (gramNumericLabeledNormalize_clean_iff X.word.val i i).mpr hc,
      Eq.mp (congrArg (fun l : ℕ => 4 < l) hlen.symm) hl⟩

end GramNumericStripState
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `allowed_native_streams` -/

section

/-! # The exact enabled-label mask of the native independent family

The generic codec permits a stream exactly when its actual terminal label
is a true representative and its physical base exceeds two. Its one
negated-enabled mask is equivalent to the native two empty conditions.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem GramNumericStripState.units_eq_zero_iff {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) : X.units=0 ↔ ∀i,X.unit i=0:=by
  change (∑i,X.unit i)=0 ↔ ∀i,X.unit i=0
  simp only [Finset.sum_eq_zero_iff,Finset.mem_univ,true_implies]

abbrev GramNumericShortTerminalAllowedStreams {δ : ℕ} (X : GramNumericAllShortTerminal δ):=
  {L : Fin (X.1+1) → List (Equiv.Perm (Fin 2)) // ∀i,¬X.2.val.allowed i  →  L i=[]}

noncomputable def gramNumericShortTerminalAllowedStreamsEquiv {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) :
    GramNumericShortTerminalAllowedStreams X ≃ GramNumericShortTerminalStreams X where
  toFun u:=
    {orientations:=u.val
     nonrepresentative_empty:=by
       intro i hn
       apply u.property i
       intro hi
       exact hn hi.1
     frozen_empty:=by
       intro i hf
       apply u.property i
       intro hi
       have hp:2 < X.2.val.physicalLength i:=hi.2
       change X.2.val.physicalLength i ≤ 2 at hf
       omega}
  invFun u:=⟨u.orientations,by
    intro i hn
    by_cases hr:gramNumericLabeledRepresentative X.2.val.word.val i=i
    · apply u.frozen_empty i
      change X.2.val.physicalLength i ≤ 2
      by_contra hf
      apply hn
      exact ⟨hr,by omega⟩
    · exact u.nonrepresentative_empty i hr⟩
  left_inv _:=rfl
  right_inv u:=by
    apply GramNumericShortTerminalStreams.ext
    intro i
    rfl

abbrev GramNumericAllShortAllowedStripFamily (δ : ℕ):=
  ΣX : GramNumericAllShortTerminal δ,GramNumericShortTerminalAllowedStreams X

noncomputable def gramNumericAllowedNativeStripFamilyEquiv (δ : ℕ) :
    GramNumericAllShortAllowedStripFamily δ ≃ GramActualLabeledStripFamily δ:=
  (Equiv.sigmaCongrRight gramNumericShortTerminalAllowedStreamsEquiv).trans
    (gramNumericNativeStripFamilyEquiv δ)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_strip_domains` -/

section

/-! # Literal dirty domains of the computed strip system

The active original edge is dirty exactly when it is not covered by an
intrinsic clean block. The lower and upper domains retain their genuine
physical length bounds; all-core comes from the actual state.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
namespace GramNumericStripState
variable {N : ℕ} {r : Fin N}

private theorem activeLast_dirty_iff (X : GramNumericStripState N r) (i : Fin N) :
    Fin.last X.index ∈ gramIntrinsicDirtyOriginalEdges
      (gramNumericLabeledRerootEquiv r i X.word).val.1.1 ↔ ¬ X.clean i := by
  let Y := gramNumericLabeledRerootEquiv r i X.word
  have h := gramNumericLabeledNormalize_dirty_iff X.word.val i i
  change (gramIntrinsicTaggedCorePort_original (Y.val.2 i)).1 ∈
    gramIntrinsicDirtyOriginalEdges Y.val.1.1 ↔
      (gramIntrinsicTaggedCorePort_original (X.word.val.2 i)).1 ∈
        gramIntrinsicDirtyOriginalEdges X.pattern at h
  rw [Y.property] at h
  simpa only [clean, gramIntrinsicDirtyOriginalEdges, Finset.mem_sdiff,
    Finset.mem_univ, true_and] using h

theorem dirtyStepEnabled_iff (X : GramNumericStripState N r) (i : Fin N) :
    gramDirtyStepKind.StepEnabled i X ↔ ¬ X.clean i ∧ 2 < X.physicalLength i := by
  let Y := gramNumericLabeledRerootEquiv r i X.word
  have hlen : gramIntrinsicTaggedCorePortPhysicalLength
      (gramNumericActiveLastState i Y).1.1 (gramNumericActiveLastState i Y).2.val =
        X.physicalLength i := gramNumericLabeledNormalize_length X.word.val i i
  constructor
  · intro he
    exact ⟨(activeLast_dirty_iff X i).mp he.2.1,
      Eq.mp (congrArg (fun l : ℕ => 2 < l) hlen) he.2.2⟩
  · rintro ⟨hc, hl⟩
    exact ⟨gramNumericLabeledNormalize_all_core X.word.val i X.all_core,
      (activeLast_dirty_iff X i).mpr hc,
      Eq.mp (congrArg (fun l : ℕ => 2 < l) hlen.symm) hl⟩

theorem dirtyStepLong_iff (X : GramNumericStripState N r) (i : Fin N) :
    gramDirtyStepKind.StepLong i X ↔ ¬ X.clean i ∧ 4 < X.physicalLength i := by
  let Y := gramNumericLabeledRerootEquiv r i X.word
  have hlen : gramIntrinsicTaggedCorePortPhysicalLength
      (gramNumericActiveLastState i Y).1.1 (gramNumericActiveLastState i Y).2.val =
        X.physicalLength i := gramNumericLabeledNormalize_length X.word.val i i
  constructor
  · intro he
    exact ⟨(activeLast_dirty_iff X i).mp he.2.1,
      Eq.mp (congrArg (fun l : ℕ => 4 < l) hlen) he.2.2⟩
  · rintro ⟨hc, hl⟩
    exact ⟨gramNumericLabeledNormalize_all_core X.word.val i X.all_core,
      (activeLast_dirty_iff X i).mpr hc,
      Eq.mp (congrArg (fun l : ℕ => 4 < l) hlen.symm) hl⟩

end GramNumericStripState
end EllipsoidFitting.Graph.CompressedLiftGram

end
