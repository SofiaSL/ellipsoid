import graph.offdiag.gram.sample.bridge
import graph.offdiag.gram.intrinsic.local
import graph.offdiag.gram.intrinsic.damaged_incidence
import graph.graph.root_wedge_transport
import graph.offdiag.gram.closed.interval
import graph.offdiag.gram.core.source
import graph.offdiag.gram.glued.core_source_ports
import graph.offdiag.gram.intrinsic.attachment_erasure

/-!
# Attachment normalization step

This module collects the following parts, each in its own section:

- `bridge_local_coordinate_quotient`: Both original coordinate classes of every clean bridge-side block
- `bridge_opposite_edges`: The opposite bridge side is the exact complementary original edge set
- `attachment_normalization_step`: Rooted actual normalization at a core-sample attachment
-/

/-! ## `bridge_local_coordinate_quotient` -/

section

/-! # Both original coordinate classes of every clean bridge-side block

The local coordinate quotient is its literal original class image. That
image is the disjoint union of the unordered pairs of actual far clean
blocks, giving precisely two classes per block without choosing an anchor.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance sampleBridgeLocalCoordinateQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_opposite_edges` -/

section

/-! # The opposite bridge side is the exact complementary original edge set -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramIntrinsicFar_swap_iff_not {k : ℕ} (p : GramWickPattern k) (hk : 0< k)
    (x y : GramIntrinsicDamagedVertex p)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(x,y)) (v : GramIntrinsicDamagedVertex p) :
    GramIntrinsicFarComponent p x y v ↔ ¬GramIntrinsicFarComponent p y x v := by
  have hs : s(y,x)=s(x,y) := Sym2.eq_swap
  simp only [GramIntrinsicFarComponent,hs]
  exact graphDeleteEdge_component_iff_not_other _ (gramIntrinsicDamagedGraph_connected p hk) x y hbridge v

theorem gramIntrinsicFarEdges_swap_complement {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (x y : GramIntrinsicDamagedVertex p)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(x,y)) :
    gramIntrinsicFarEdges p x y=Finset.univ\gramIntrinsicFarEdges p y x := by
  ext e
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,
    mem_gramIntrinsicFarEdges_iff_blockOfEdge p W]
  exact gramIntrinsicFar_swap_iff_not p hk x y hbridge _

theorem GramIntrinsicSampleAttachmentClosedInterval.complement_edges {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (y : GramIntrinsicDamagedVertex p)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y))
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length)=
      gramIntrinsicFarEdges p y (.inl (Quotient.mk p.sample a)) := by
  rw [gramLocalCyclicComplementEdges hk I.start I.bound,I.edges_eq]
  symm
  have hs : s(y,Sum.inl (Quotient.mk p.sample a))=s(Sum.inl (Quotient.mk p.sample a),y) := Sym2.eq_swap
  exact gramIntrinsicFarEdges_swap_complement p W hk y _ (by simpa only [hs] using hbridge)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `attachment_normalization_step` -/

section

/-! # Rooted actual normalization at a core-sample attachment

This is the other genuine bipartite boundary case. Single clean loop
branches are included by the actual closed-interval theorem. The source
root is retained through the original exterior edge map, and every
original colored mate is reconstructed from the removed word and child.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (y : GramIntrinsicDamagedVertex p)
variable (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
variable (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (hy : ¬GramIntrinsicBridgeCore p y)
variable (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y)
include hmin

local notation "V" => I.exteriorPairing p W hk a y hxy hx hy
local notation "ι" => gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk I.start I.length)
  (Nat.sub_le k I.length)

theorem GramIntrinsicSampleAttachmentClosedInterval.coreSourcePorts_eq_image :
    gramIntrinsicCoreSourcePorts p=
      (gramIntrinsicCoreSourcePorts (gramMinimalPattern V)).image ι := by
  have hδ := gramIntrinsicSampleAttachmentClosedInterval_zero_deficit p W hk a y hxy hx hy I
  have hq : 0< k-I.length := by have hh := I.length_lt p W hmin hk a y hxy hx hy;omega
  have h := gramGluedCoreSourcePorts_eq_image hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (I.pairing p W hk a y hxy hx hy) V hδ
  rw [I.rebuild_pattern p W hmin hk a y hxy hx hy] at h
  exact h

noncomputable def GramIntrinsicSampleAttachmentClosedInterval.prependNormalizationCode
    (child : GramCoreSourceNormalizationCode (k-I.length)) : GramCoreSourceNormalizationCode k :=
  .leading hk I.start I.bound I.positive
    (by have hh := I.length_lt p W hmin hk a y hxy hx hy;omega)
      (I.pairing p W hk a y hxy hx hy).val child

/-- The exterior stays attachment-free when the actual original core is.
This is transported by the proved graft equivalence, not assumed. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.exterior_attachments_empty
    (hA : gramIntrinsicCoreAttachments p=∅) :
    gramIntrinsicCoreAttachments (gramMinimalPattern V)=∅ := by
  have hδ := gramIntrinsicSampleAttachmentClosedInterval_zero_deficit p W hk a y hxy hx hy I
  have hq : 0< k-I.length := by have hh := I.length_lt p W hmin hk a y hxy hx hy;omega
  let E := gramGluedIntrinsicCoreAttachmentEquiv hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (I.pairing p W hk a y hxy hx hy) V hδ
  have E' : gramIntrinsicCoreAttachments (gramMinimalPattern V) ≃ gramIntrinsicCoreAttachments p :=
    (congrArg (fun r : GramWickPattern k =>
      gramIntrinsicCoreAttachments (gramMinimalPattern V) ≃ gramIntrinsicCoreAttachments r)
      (I.rebuild_pattern p W hmin hk a y hxy hx hy)).mp E
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have h := (E' ⟨v,hv⟩).property
  simp [hA] at h

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
