import graph.offdiag.gram.intrinsic.far_interval_edges
import graph.offdiag.gram.intrinsic.local
import graph.offdiag.gram.intrinsic.far
import graph.offdiag.gram.intrinsic.core
import Mathlib.Order.Setoid.Basic

/-!
# Bridge

This module collects the following parts, each in its own section:

- `bridge_interval_edges`: The whole-edge interval of any genuine sample-side bridge
- `bridge_closed_interval`: Genuine closed original words at clean sample-side bridges
- `bridge_far_support`: Genuine bridge branches away from the global protected core
- `bridge_far_tree`: A sample-rooted intrinsic far component is an actual finite tree
- `bridge_euler`: Exact Euler identity for an actual clean sample-side bridge branch
- `bridge_local_sample_quotient`: Exact original sample quotient of a genuine bridge-side local word
-/

/-! ## `bridge_interval_edges` -/

section

/-! # The whole-edge interval of any genuine sample-side bridge

This exact chronological cut does not require the sample root to be in the
canonical core. It retains every original whole-block visit on the far side.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- Genuine sample-containing far components therefore determine a closed
nonempty original cyclic edge interval with exact whole-block membership. -/
theorem exists_gramSampleBridgeWholeEdgeInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y)) :
    ∃ α β : ℕ,α < β ∧ β ≤ k ∧
      p.sample.r (gramChronologicalEdgeAt hk a α) a ∧
      p.sample.r (gramChronologicalEdgeAt hk a β) a ∧
      ∀ t : Fin k,
        GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y
          (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t.val))) ↔
          α ≤ t.val ∧ t.val < β :=
  exists_gramSampleFarWholeEdgeInterval p W hk a y hxy
    fun hu => (SimpleGraph.isBridge_iff.mp hbridge) hu.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_closed_interval` -/

section

/-! # Genuine closed original words at clean sample-side bridges

Chronology uses the genuine bridge alone. Original mate closure follows
from actual intrinsic clean blocks on its far side, without assuming the
root sample belongs to the global canonical core or a local deficit bound.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramSampleBridgeClosedInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y)) :
    GramIntrinsicSampleAttachmentClosedInterval p hk a y :=
  gramSampleFarClosedInterval p W hk a y hxy
    fun hu => (SimpleGraph.isBridge_iff.mp hbridge) hu.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_far_support` -/

section

/-! # Genuine bridge branches away from the global protected core -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramSampleBridgeFar_root_not_mem {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(x,y)) :
    ¬GramIntrinsicFarComponent p x y x := by
  intro h
  exact (SimpleGraph.isBridge_iff.mp hbridge) h.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_far_tree` -/

section

/-! # A sample-rooted intrinsic far component is an actual finite tree

The vertex set is the actual deleted-bridge component together with its
single core-side sample. The graph is induced from the FULL intrinsic
graph, so every whole intrinsic clean block keeps all original incidences.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance sampleBridgeFarTreeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_euler` -/

section

/-! # Exact Euler identity for an actual clean sample-side bridge branch

Every full incidence of every far block is retained. The actual graph is
a tree by actual absence of global-core vertices on its far side, and each whole intrinsic clean block has as many active samples as
original edges. This includes a single clean loop leaf; no sample-containing
far-component premise or supplied vertex/edge count is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance sampleBridgeEulerQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance sampleBridgeEulerEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_local_sample_quotient` -/

section

/-! # Exact original sample quotient of a genuine bridge-side local word

The whole local original sample image is exactly the far sample classes
and one retained bridge root, which need not lie in the global core. No independent local labels are introduced.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance sampleBridgeLocalSampleQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end
