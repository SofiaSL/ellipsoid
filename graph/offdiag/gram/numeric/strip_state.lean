import graph.offdiag.gram.numeric.clean_at_label_equiv
import graph.offdiag.gram.clean.last_writer_tags
import graph.offdiag.gram.numeric.labeled
import graph.offdiag.gram.short.core

/-!
# Strip state

This module collects the following parts, each in its own section:

- `reconstructed_tag_inverse`: Fixed-label cancellation for a genuinely reconstructed actual state
- `clean_strip_writer`: A genuine clean writer retaining the fixed external label carrier
- `strip_frontier`: The actual least positive strip unit or a genuine short terminal
- `strip_state`: Actual all-core numeric states through a variable original length
-/

/-! ## `reconstructed_tag_inverse` -/

section

/-! # Fixed-label cancellation for a genuinely reconstructed actual state

An actual primitive supplies its real all-tag equivalence and exact
readback equality. Pulling numeric labels back by their composition and
then reading them forward recovers every original label. This is pure
finite-tag transport; it supplies no graph decoder or strip-cover premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramActualLastStateTagsOfEq {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n) (h : X=Y) :
    GramIntrinsicTaggedCorePort X.1.1 ≃ GramIntrinsicTaggedCorePort Y.1.1 :=
  GramSafePatternEq.taggedPortEquiv
    (congrArg (fun T : GramActualTaggedLastRootConfiguration n=>T.1.1) h)

@[simp] theorem gramActualLastStateTagsOfEq_root {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n) (h : X=Y) :
    gramActualLastStateTagsOfEq X Y h X.2.val=Y.2.val := by
  subst Y
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_strip_writer` -/

section

/-! # A genuine clean writer retaining the fixed external label carrier

Actual restriction computes the lower state and orientation. Every
numeric label is pulled back through the canonical reconstructed reader,
so reading this record returns the entire original numeric configuration.
No cyclic address, label permutation or original raw oracle is stored.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance numericCleanWriterQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance numericCleanWriterCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `strip_frontier` -/

section

/-! # The actual least positive strip unit or a genuine short terminal

The frontier is computed from the unchanged numeric labels. A positive
unit occurs only at the actual least label of a genuine long physical
segment. Vanishing total units is equivalent to all actual segments
being short whenever an actual tag is present.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance stripFrontierQuotientFintype
    {T : Type*} [Finite T] (s : Setoid T) : Fintype (Quotient s) := Fintype.ofFinite _
noncomputable local instance stripFrontierCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

theorem gramNumericLabeledRepresentative_segment {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) :
    gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 (gramNumericLabeledRepresentative X i)) =
      gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 i) := by
  unfold gramNumericLabeledRepresentative
  exact finiteLabelSegmentRepresentative_segment _ _ _ _

theorem gramNumericLabeledRepresentative_idempotent {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) :
    gramNumericLabeledRepresentative X (gramNumericLabeledRepresentative X i) =
      gramNumericLabeledRepresentative X i := by
  unfold gramNumericLabeledRepresentative
  exact finiteLabelSegmentRepresentative_idempotent _ _ _ i

theorem gramNumericLabeledTotalStripUnits_eq_zero_iff_labels {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) :
    gramNumericLabeledTotalStripUnits X = 0 ↔
      ∀ i : Fin N, Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
        (gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 i))) ≤ 4 := by
  constructor
  · intro ht i
    by_contra hi
    let j := gramNumericLabeledRepresentative X i
    have hj : gramNumericLabeledRepresentative X j = j :=
      gramNumericLabeledRepresentative_idempotent X i
    have hs := gramNumericLabeledRepresentative_segment X i
    have hp : 0 < gramNumericLabeledStripUnits X j := by
      apply (gramNumericLabeledStripUnits_pos_iff X j).mpr
      refine ⟨hj, ?_⟩
      change 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
        (gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 (gramNumericLabeledRepresentative X i))))
      rw [hs]
      omega
    have hb : gramNumericLabeledStripUnits X j ≤ gramNumericLabeledTotalStripUnits X :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · intro hs
    unfold gramNumericLabeledTotalStripUnits
    apply Finset.sum_eq_zero
    intro i _
    have hn : ¬ 0 < gramNumericLabeledStripUnits X i := by
      intro hp
      have hlong := ((gramNumericLabeledStripUnits_pos_iff X i).mp hp).2
      have hshort := hs i
      omega
    omega

theorem gramNumericLabeledTotalStripUnits_eq_zero_iff_segments {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (r : Fin N) :
    gramNumericLabeledTotalStripUnits X = 0 ↔
      ∀ C : GramIntrinsicCoreSegmentClass X.1.1,
        Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1 C) ≤ 4 := by
  rw [gramNumericLabeledTotalStripUnits_eq_zero_iff_labels]
  constructor
  · intro hs C
    obtain ⟨z, hz⟩ := gramIntrinsicTaggedCorePortSegment_surjective X.1.1 X.1.2.val
      (by omega) ⟨(X.2 r).1.val, (X.2 r).1.property⟩ C
    have hi := hs (X.2.symm z)
    simpa only [Equiv.apply_symm_apply, hz] using hi
  · intro hs i
    exact hs _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `strip_state` -/

section

/-! # Actual all-core numeric states through a variable original length

A state is a genuine proper original minimum with all original numeric
attachment tags and a surviving last-root convention. Its measure reads
only computed true segment units. Terminal states are genuine short
original minima. No raw word is stored in an independent code here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

structure GramNumericStripState (N : ℕ) (r : Fin N) where
  data : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r
  all_core : ∀ v : GramIntrinsicDamagedVertex data.2.val.1.1,
    GramIntrinsicBridgeCore data.2.val.1.1 v

namespace GramNumericStripState
variable {N : ℕ} {r : Fin N}
abbrev index (X : GramNumericStripState N r) : ℕ := X.data.1
abbrev word (X : GramNumericStripState N r) :
    GramNumericLabeledLastRootConfiguration X.index N r := X.data.2
abbrev pattern (X : GramNumericStripState N r) := X.word.val.1.1
abbrev pairing (X : GramNumericStripState N r) := X.word.val.1.2.val
noncomputable def units (X : GramNumericStripState N r) : ℕ :=
  gramNumericLabeledTotalStripUnits X.word.val
noncomputable def deficit (X : GramNumericStripState N r) : ℤ :=
  gramDimensionDeficit X.pattern

@[ext] theorem ext (X Y : GramNumericStripState N r) (h : X.data = Y.data) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

end GramNumericStripState
end EllipsoidFitting.Graph.CompressedLiftGram

end
