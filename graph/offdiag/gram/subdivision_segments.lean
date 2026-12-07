import graph.graph.marked_edge_segments_iso
import graph.offdiag.gram.physical_edge_segment_relation

/-!
# Segment classes under a three-edge subdivision of the core graph

A pattern `new` whose core graph is the three-edge subdivision of the core graph of `old` at an
edge `ab`, with the same attachments, has the same segment classes. The physical edges of a
class grow by two exactly at the class of `ab`. Both the clean-path insertion and the fresh dirty
strip use this.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k l : ℕ} {old : GramWickPattern k} {new : GramWickPattern l}
variable {a b : GramIntrinsicCoreVertex old} (hab : (gramIntrinsicCoreGraph old).Adj a b)
variable (f : graphEdgeSubdivision3 (gramIntrinsicCoreGraph old) a b ≃g gramIntrinsicCoreGraph new)
variable (hm : ∀ v, graphSubdivisionMarks
  (fun x : GramIntrinsicCoreVertex old=>x∈gramIntrinsicCoreAttachments old) v ↔
    (fun x : GramIntrinsicCoreVertex new=>x∈gramIntrinsicCoreAttachments new) (f v))

/-- Segment classes transported through the subdivision. -/
noncomputable def gramSubdivisionSegmentEquiv :
    GramIntrinsicCoreSegmentClass old ≃ GramIntrinsicCoreSegmentClass new :=
  (gramIntrinsicCorePhysicalSegmentEquiv old).symm.trans
    ((graphSubdivisionMarkedSegmentEquiv (gramIntrinsicCoreGraph old) hab
      (fun x : GramIntrinsicCoreVertex old=>x∈gramIntrinsicCoreAttachments old)).symm.trans
      ((graphMarkedEdgeSegmentIso f _ _ hm).trans (gramIntrinsicCorePhysicalSegmentEquiv new)))

/-- A physical edge of `new`, collapsed back to `old`. -/
noncomputable def gramSubdivisionPhysicalEdgeCollapse (e : GramIntrinsicCorePhysicalEdge new) :
    GramIntrinsicCorePhysicalEdge old :=
  graphSubdivisionEdgeCollapse (gramIntrinsicCoreGraph old) hab (f.mapEdgeSet.symm e)

theorem gramSubdivisionSegmentEquiv_symm_at_edge (e : GramIntrinsicCorePhysicalEdge new) :
    (gramSubdivisionSegmentEquiv hab f hm).symm (gramIntrinsicCorePhysicalEdgeSegment new e)=
      gramIntrinsicCorePhysicalEdgeSegment old (gramSubdivisionPhysicalEdgeCollapse hab f e) := by
  rw [←gramIntrinsicCorePhysicalSegmentEquiv_mk new e]
  simp only [gramSubdivisionSegmentEquiv,Equiv.symm_trans_apply,Equiv.symm_apply_apply,Equiv.symm_symm]
  rfl

/-- The physical edges of a transported class are the subdivided edges over the old class. -/
noncomputable def gramSubdivisionSegmentPhysicalFiberEquiv (C : GramIntrinsicCoreSegmentClass old) :
    GramIntrinsicSegmentPhysicalEdge new (gramSubdivisionSegmentEquiv hab f hm C) ≃
      {e : (graphEdgeSubdivision3 (gramIntrinsicCoreGraph old) a b).edgeSet //
        gramIntrinsicCorePhysicalEdgeSegment old
          (graphSubdivisionEdgeCollapse (gramIntrinsicCoreGraph old) hab e)=C} :=
  Equiv.subtypeEquiv f.mapEdgeSet.symm (fun e=>by
    change gramIntrinsicCorePhysicalEdgeSegment new e=gramSubdivisionSegmentEquiv hab f hm C ↔
      gramIntrinsicCorePhysicalEdgeSegment old (gramSubdivisionPhysicalEdgeCollapse hab f e)=C
    rw [←gramSubdivisionSegmentEquiv_symm_at_edge hab f hm e]
    exact ⟨fun h=>by rw [h,Equiv.symm_apply_apply],fun h=>by
      apply (gramSubdivisionSegmentEquiv hab f hm).symm.injective
      simpa only [Equiv.symm_apply_apply] using h⟩)

theorem gramSubdivisionSegmentPhysicalEdge_card (C : GramIntrinsicCoreSegmentClass old) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new (gramSubdivisionSegmentEquiv hab f hm C))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge old C)+
        if gramIntrinsicCorePhysicalEdgeSegment old (⟨s(a,b),hab⟩ : GramIntrinsicCorePhysicalEdge old)=C
          then 2 else 0 := by
  rw [Nat.card_congr (gramSubdivisionSegmentPhysicalFiberEquiv hab f hm C)]
  have h:=graphSubdivisionEdgeCollapse_label_fiber_card (gramIntrinsicCoreGraph old) hab
    (gramIntrinsicCorePhysicalEdgeSegment old) C
  by_cases hC : gramIntrinsicCorePhysicalEdgeSegment old
      (⟨s(a,b),hab⟩ : GramIntrinsicCorePhysicalEdge old)=C
  · simpa only [ite_eq_left hC] using h
  · simpa only [ite_eq_right hC] using h

end
end EllipsoidFitting.Graph.CompressedLiftGram
