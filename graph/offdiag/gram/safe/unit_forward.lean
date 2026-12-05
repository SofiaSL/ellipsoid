import graph.offdiag.gram.safe.unit
import graph.offdiag.gram.core.path_graph_iso
import graph.offdiag.gram.core.path_endpoint_ports
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Unit forward

This module collects the following parts, each in its own section:

- `unit_forward_graph`: Genuine original graph reconstruction at a safe clean pivot
- `unit_forward_core`: Original core, marks and reconstructed tagged ports at a safe pivot
-/

/-! ## `unit_forward_graph` -/

section

/-! # Genuine original graph reconstruction at a safe clean pivot

The reconstructed pattern equality supplies only literal quotient type
transport. The actual full damaged graph is the proved clean-incidence
subdivision, with no old-core or full-core-normalization hypothesis.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance safeGraphQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_forward_core` -/

section

/-! # Original core, marks and reconstructed tagged ports at a safe pivot

The OLD actual core-edge membership assumptions are explicit and separate
from intrinsic segment degree. The actual graph operation and raw rebuild
need neither assumption. Pattern equality transports every reconstructed
original tag, retaining duplicate attachment tags and literal endpoints.
This is not an old-to-new tagged-port naturality claim under subdivision.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance safeCoreQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance safeCoreVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

namespace GramSafePatternEq
variable {k : ℕ} {p q : GramWickPattern k}

noncomputable def taggedPortEquiv (h : p=q) :
    GramIntrinsicTaggedCorePort p≃GramIntrinsicTaggedCorePort q := by
  cases h
  exact Equiv.refl _

/-- Reconstructed-forward to ORIGINAL transport retains the literal
original endpoint and each duplicate attachment tag. -/
@[simp] theorem taggedPortEquiv_original (h : p=q) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePort_original (taggedPortEquiv h z)=
      gramIntrinsicTaggedCorePort_original z := by
  cases h
  rfl

end GramSafePatternEq

namespace GramSafeUnitErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
  (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
    gramActiveSamples p (gramIntrinsicCleanBlockEdges p B))
include L p W hmin B N hne X hneighbors hN A hroot

/-- Exact reconstructed-target tag transport. OLD tags across the
subdivision require the additional literal selected-endpoint map; that
separate map is not replaced by this equality transport. -/
noncomputable def reconstructedTaggedPortEquiv :
    GramIntrinsicTaggedCorePort (forwardPattern L p W hmin B N hne X hneighbors hN A hroot)≃
      GramIntrinsicTaggedCorePort p :=
  GramSafePatternEq.taggedPortEquiv (forwardPattern_eq L p W hmin B N hne X hneighbors hN A hroot)

@[simp] theorem reconstructedTaggedPort_original
    (z : GramIntrinsicTaggedCorePort (forwardPattern L p W hmin B N hne X hneighbors hN A hroot)) :
    gramIntrinsicTaggedCorePort_original
      (reconstructedTaggedPortEquiv L p W hmin B N hne X hneighbors hN A hroot z)=
        gramIntrinsicTaggedCorePort_original z :=
  GramSafePatternEq.taggedPortEquiv_original _ z

variable
  (hBc : GramIntrinsicBridgeCore (gramCorePathRestrictedOldPattern L p W N hN)
    (.inr (.inl (oldBlock L p W hmin B N hne X hneighbors hN A hroot))))
  (hSc : GramIntrinsicBridgeCore (gramCorePathRestrictedOldPattern L p W N hN)
    (.inl (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass))
include hBc hSc

end GramSafeUnitErasure
end EllipsoidFitting.Graph.CompressedLiftGram

end
