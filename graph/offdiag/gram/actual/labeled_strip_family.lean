import graph.offdiag.gram.last.tagged
import graph.offdiag.gram.tagged.short_core_mass
import graph.offdiag.gram.normalization_mark_maps
import graph.finite.label.single_class_merge
import graph.offdiag.gram.intrinsic.segment
import Mathlib.Data.Set.Finite.List

/-! # Independent actual terminal cores and orientation streams

A terminal is a genuine short all-core word, its original last-rooted
attachment tag and ALL root-fixed labels. Every actual segment has one
computed minimum-label representative. Only that representative can carry
an orientation list; lengths one and two are genuinely frozen. No mask,
chart, cyclic address, reconstruction map or family bijection is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramActualLabeledAllCoreConfiguration (δ n : ℕ) :=
  {X : GramActualLabeledLastRootConfiguration n //
    (∀v : GramIntrinsicDamagedVertex X.1.1.1,GramIntrinsicBridgeCore X.1.1.1 v) ∧
      (gramDimensionDeficit X.1.1.1).toNat=δ}

noncomputable instance gramActualLabeledAllCoreConfigurationFintype (δ n : ℕ) :
    Fintype (GramActualLabeledAllCoreConfiguration δ n):=inferInstance

abbrev GramActualLabeledShortCoreScheme (δ : ℕ) :=
  Σ S : {S : GramActualTaggedShortCoreScheme δ //
    (gramIntrinsicTaggedCorePort_original S.2).1.val+1=S.1.1.val},
      RootFixedFiniteLabels (GramIntrinsicTaggedCorePort S.val.1.2.val.1) S.val.2

noncomputable instance gramActualLabeledShortCoreSchemeFintype (δ : ℕ) :
    Fintype (GramActualLabeledShortCoreScheme δ):=
  inferInstanceAs (Fintype (Σ S : {S : GramActualTaggedShortCoreScheme δ //
    (gramIntrinsicTaggedCorePort_original S.2).1.val+1=S.1.1.val},
      RootFixedFiniteLabels (GramIntrinsicTaggedCorePort S.val.1.2.val.1) S.val.2))

namespace GramActualLabeledShortCoreScheme
variable {δ : ℕ} (S : GramActualLabeledShortCoreScheme δ)
abbrev core : GramActualShortCoreScheme δ:=S.1.val.1
abbrev pattern : GramWickPattern S.core.1.val:=S.core.2.val.1
abbrev pairing : GramPatternPairing S.pattern:=S.core.2.val.2.val
abbrev root : GramIntrinsicTaggedCorePort S.pattern:=S.1.val.2
abbrev labels : RootFixedFiniteLabels (GramIntrinsicTaggedCorePort S.pattern) S.root:=S.2
abbrev Label:=Fin (Nat.card (GramIntrinsicTaggedCorePort S.pattern))

theorem length_pos : 0 < S.core.1.val:=S.core.2.property.1

theorem attachments_nonempty : (gramIntrinsicCoreAttachments S.pattern).Nonempty:=
  S.core.2.property.2.2.1

noncomputable def segment (i : S.Label) : GramIntrinsicCoreSegmentClass S.pattern:=
  gramIntrinsicTaggedCorePortSegment S.pattern (S.labels.val i)

noncomputable def representative (i : S.Label) : S.Label:=
  finiteLabelSegmentRepresentative S.labels.val (gramIntrinsicTaggedCorePortSegment S.pattern)
    (gramIntrinsicTaggedCorePortSegment_surjective S.pattern S.pairing S.length_pos S.attachments_nonempty) i

noncomputable def dirty (i : S.Label) : Prop:=
  gramIntrinsicSegmentIsDirty S.pattern S.pairing (S.segment i)

noncomputable def frozen (i : S.Label) : Prop:=
  Nat.card (GramIntrinsicSegmentPhysicalEdge S.pattern (S.segment i)) ≤ 2

end GramActualLabeledShortCoreScheme

structure GramActualLabeledStripStreams {δ : ℕ} (S : GramActualLabeledShortCoreScheme δ) where
  orientations : S.Label→ List (Equiv.Perm (Fin 2))
  nonrepresentative_empty : ∀ i,S.representative i≠i → orientations i=[]
  frozen_empty : ∀ i,S.frozen i → orientations i=[]

namespace GramActualLabeledStripStreams
variable {δ : ℕ} {S : GramActualLabeledShortCoreScheme δ}

@[ext] theorem ext {u v : GramActualLabeledStripStreams S}
    (h : ∀ i,u.orientations i=v.orientations i) : u=v := by
  cases u with
  | mk a ha hb=>
    cases v with
    | mk c hc hd=>
      have he : a=c:=funext h
      cases he
      rfl

end GramActualLabeledStripStreams

end EllipsoidFitting.Graph.CompressedLiftGram
