import graph.local_group_support_code
import graph.offdiag.gram.core.path_segment_status
import graph.offdiag.gram.original.singleton_mark_transport
import graph.offdiag.gram.glued.intrinsic_tagged_ports

/-!
# Normalization mark maps

This module collects the following parts, each in its own section:

- `segment_strip_normal_form`: Computed terminal masks of genuine physical segments
- `normalization_mark_maps`: Composable actual core and enriched-mark maps
-/

/-! ## `segment_strip_normal_form` -/

section

/-! # Computed terminal masks of genuine physical segments

The canonical base and extension count are computed from each original
physical-edge fiber. Actual clean insertion changes only the selected
fiber by two incidences. In the admissible long branch its terminal base
stays fixed and its extension count increases by exactly one.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance stripNormalFormFiniteFintype {T : Type*} [Finite T] :
    Fintype T:=Fintype.ofFinite T

theorem gramIntrinsicSegmentPhysicalEdge_card_pos {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) :
    0 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C) := by
  induction C using Quotient.inductionOn with
  | h d=>
    exact Nat.card_pos_iff.mpr ⟨⟨⟨gramIntrinsicCoreDartPhysicalEdge p d,
      gramIntrinsicCorePhysicalEdgeSegment_at_dart p d⟩⟩,inferInstance⟩

noncomputable def gramIntrinsicSegmentStripLength {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) : GramCanonicalStripLength:=
  gramCanonicalStripLengthOf (Nat.card (GramIntrinsicSegmentPhysicalEdge p C))
    (gramIntrinsicSegmentPhysicalEdge_card_pos p C)

theorem gramIntrinsicSegmentStripLength_decode {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) :
    (gramIntrinsicSegmentStripLength p C).decode=
      Nat.card (GramIntrinsicSegmentPhysicalEdge p C):=
  gramCanonicalStripLengthOf_decode _ _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `normalization_mark_maps` -/

section

/-! # Composable actual core and enriched-mark maps

Every transport includes the full attachment-tagged original endpoint
formula at a specified literal embedding. The primitive maps below come
from actual leading insertion, covered singleton erasure, and cyclic
reindexing. They make no counting or canonical-fiber assertion.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

structure GramCoreMarkTransport {j k : ℕ} (p : GramWickPattern j) (q : GramWickPattern k)
    (f : GramSampleEndpoint j ↪ GramSampleEndpoint k) where
  core : gramIntrinsicCoreGraph p ≃g gramIntrinsicCoreGraph q
  attachments : gramIntrinsicCoreAttachments p ≃ gramIntrinsicCoreAttachments q
  tagged : GramIntrinsicTaggedCorePort p ≃ GramIntrinsicTaggedCorePort q
  original : ∀z : GramIntrinsicTaggedCorePort p,
    gramIntrinsicTaggedCorePort_original (tagged z)=f (gramIntrinsicTaggedCorePort_original z)

namespace GramCoreMarkTransport

noncomputable def refl {k : ℕ} (p : GramWickPattern k) :
    GramCoreMarkTransport p p (Function.Embedding.refl _) where
  core := SimpleGraph.Iso.refl
  attachments := Equiv.refl _
  tagged := Equiv.refl _
  original _ := rfl

noncomputable def trans {j k l : ℕ} {p : GramWickPattern j} {q : GramWickPattern k}
    {r : GramWickPattern l} {f : GramSampleEndpoint j ↪ GramSampleEndpoint k}
    {g : GramSampleEndpoint k ↪ GramSampleEndpoint l}
    (A : GramCoreMarkTransport p q f) (B : GramCoreMarkTransport q r g) :
    GramCoreMarkTransport p r (f.trans g) where
  core := A.core.trans B.core
  attachments := A.attachments.trans B.attachments
  tagged := A.tagged.trans B.tagged
  original z := by
    change gramIntrinsicTaggedCorePort_original (B.tagged (A.tagged z))=
      g (f (gramIntrinsicTaggedCorePort_original z))
    rw [B.original,A.original]

noncomputable def congrSource {j k : ℕ} {p r : GramWickPattern j}
    {q : GramWickPattern k} {f : GramSampleEndpoint j ↪ GramSampleEndpoint k}
    (h : p=r) (A : GramCoreMarkTransport p q f) : GramCoreMarkTransport r q f := by
  subst r
  exact A

end GramCoreMarkTransport

noncomputable def gramCyclicCoreMarkTransport {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    GramCoreMarkTransport (p.cyclicReindex e) p
      (gramSampleEndpointCyclicEquiv e).toEmbedding where
  core := gramIntrinsicCoreGraphCyclicIso p e he
  attachments := gramIntrinsicCoreAttachmentCyclicEquiv p e he
  tagged := gramIntrinsicTaggedCorePortCyclicEquiv p W e he
  original z := gramIntrinsicTaggedCorePortCyclicEquiv_original p W e he z

noncomputable def gramLeadingCoreMarkTransport {k n : ℕ} (hk : 0< k) (a : Fin k)
    (hn : n≤ k) (hn0 : 0< n) (hq0 : 0< k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hδ : gramDimensionDeficit p=0) :
    GramCoreMarkTransport (gramMinimalPattern V) (gramClosedIntervalGluedPattern hk a hn p q W V)
      (gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) where
  core := gramGluedIntrinsicCoreGraphIso hk a hn hn0 hq0 p q W V hδ
  attachments := gramGluedIntrinsicCoreAttachmentEquiv hk a hn hn0 hq0 p q W V hδ
  tagged := gramGluedIntrinsicTaggedCorePortEquiv hk a hn hn0 hq0 p q W V hδ
  original z := gramGluedIntrinsicTaggedCorePortEquiv_original hk a hn hn0 hq0 p q W V hδ z

end EllipsoidFitting.Graph.CompressedLiftGram

end
