import graph.offdiag.gram.intrinsic.far
import graph.offdiag.gram.attachment.degree_budget

/-!
# Attachment marks

This module collects the following parts, each in its own section:

- `excursion_confinement`: Actual offcore excursions return to the same core vertex
- `attachment_marks`: Canonical bounded core-port marks retain original cyclic chronology
-/

/-! ## `excursion_confinement` -/

section

/-! # Actual offcore excursions return to the same core vertex

A whole original offcore component has only one possible core attachment.
The proof uses the literal boundary bridge and the original offcore graph,
without a chosen tree, phase classification, or reconstruction premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramIntrinsicOffcoreGraph_le_delete_core_edge {k : ℕ}
    (p : GramWickPattern k) (u y : GramIntrinsicDamagedVertex p)
    (hu : GramIntrinsicBridgeCore p u) :
    gramIntrinsicOffcoreGraph p≤(gramIntrinsicDamagedGraph p).deleteEdges {s(u,y)} := by
  intro a b hab
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨hab.1,?_⟩
  simp only [Set.mem_singleton_iff]
  intro he
  rcases Sym2.eq_iff.mp he with ⟨ha,_⟩|⟨_,hb⟩
  · exact hab.2.1 (ha.symm ▸ hu)
  · exact hab.2.2 (hb.symm ▸ hu)

theorem gramIntrinsicOffcoreReachable_far {k : ℕ}
    (p : GramWickPattern k) (u y z : GramIntrinsicDamagedVertex p)
    (hu : GramIntrinsicBridgeCore p u)
    (hr : (gramIntrinsicOffcoreGraph p).Reachable y z) :
    GramIntrinsicFarComponent p u y z :=
  SimpleGraph.Reachable.mono (gramIntrinsicOffcoreGraph_le_delete_core_edge p u y hu) hr

/-- Even an arbitrarily long actual offcore excursion cannot connect two
different core vertices. The original offcore connectivity is retained. -/
theorem gramIntrinsicOffcore_component_core_neighbor_unique {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k)
    (u y z v : GramIntrinsicDamagedVertex p)
    (hu : GramIntrinsicBridgeCore p u) (hy : ¬GramIntrinsicBridgeCore p y)
    (huy : (gramIntrinsicDamagedGraph p).Adj u y)
    (hr : (gramIntrinsicOffcoreGraph p).Reachable y z)
    (hzv : (gramIntrinsicDamagedGraph p).Adj z v)
    (hv : GramIntrinsicBridgeCore p v) : v=u := by
  have hfar := gramIntrinsicOffcoreReachable_far p u y z hu hr
  rcases gramIntrinsicFar_full_neighbor p hk u y huy hu hy z v hfar hzv with h|h
  · exact False.elim (gramIntrinsicFar_not_core p hk u y huy hu hy v h hv)
  · exact h

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `attachment_marks` -/

section

/-! # Canonical bounded core-port marks retain original cyclic chronology

Only actual retained CORE incidences at literal attachments are marked.
Unbounded full-graph hanging returns remain in the original corner data.
Dirty local decorations and distinguished original cyclic position zero
are included explicitly. This is a true finite metadata budget, not yet a
uniform varying-pattern reconstruction theorem.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
noncomputable local instance coreMarkQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
end EllipsoidFitting.Graph.CompressedLiftGram

end
