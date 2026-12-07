import graph.graph.marked_edge_segments_iso
import graph.offdiag.gram.subdivision_segments
import graph.offdiag.gram.physical_edge_segment_relation
import graph.offdiag.gram.fresh.clean_attachments
import graph.offdiag.gram.normalization_mark_maps

/-!
# Dirty strip normal form

This module collects the following parts, each in its own section:

- `dirty_segments`: True segment transport under an actual dirty nonloop split
- `dirty_segment_mass`: True segment transport under an actual dirty nonloop split
-/

/-! ## `dirty_segments` -/

section

/-! # True segment transport under an actual dirty nonloop split

The original dirty incidence is replaced by its literal three-edge chain.
Actual enriched attachments are exactly the old ones. These equivalences
use actual physical-edge components, with no independently supplied labels.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))
variable (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
variable (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
  Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
local notation "old" => gramMinimalPattern W
local notation "new" => gramFreshInsertedPattern p W π
local notation "oldB" => gramFreshDirtyOldBlockCore p W hd
local notation "oldS" => gramFreshDirtyOldTargetCore p W hd hne
local notation "Mo" => (fun x : GramIntrinsicCoreVertex old=>x∈gramIntrinsicCoreAttachments old)
local notation "Mn" => (fun x : GramIntrinsicCoreVertex new=>x∈gramIntrinsicCoreAttachments new)
local notation "f" => gramFreshDirtyCoreGraphIso p W π hd hne
include hd hne

theorem gramFreshDirtyCore_subdivision_edge :
    (gramIntrinsicCoreGraph old).Adj oldB oldS:=
  gramFreshDirtySubdivision_old_edge p W hd

theorem gramFreshDirtyCore_subdivision_marks (v : GramIntrinsicCoreVertex old ⊕ Fin 2) :
    graphSubdivisionMarks Mo v ↔ Mn (f v) := by
  cases v with
  | inl x => exact (gramFreshDirtyCoreAttachments_old p W π hd hne x).symm
  | inr i =>
    exact iff_of_false (fun h => h)
      (gramFreshDirtyCoreAttachments_new_not p W π hd hne i)

noncomputable def gramFreshDirtySegmentEquiv :
    GramIntrinsicCoreSegmentClass old ≃ GramIntrinsicCoreSegmentClass new:=
  gramSubdivisionSegmentEquiv (gramFreshDirtyCore_subdivision_edge p W hd hne) f (gramFreshDirtyCore_subdivision_marks p W π hd hne)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_segment_mass` -/

section

/-! # True segment transport under an actual dirty nonloop split

The original dirty incidence is replaced by its literal three-edge chain.
Actual enriched attachments are exactly the old ones. These equivalences
use actual physical-edge components, with no independently supplied labels.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))
variable (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
variable (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
  Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
local notation "old" => gramMinimalPattern W
local notation "new" => gramFreshInsertedPattern p W π
local notation "oldB" => gramFreshDirtyOldBlockCore p W hd
local notation "oldS" => gramFreshDirtyOldTargetCore p W hd hne
local notation "f" => gramFreshDirtyCoreGraphIso p W π hd hne

local notation "E" => gramFreshDirtySegmentEquiv p W π hd hne
local notation "hab" => gramFreshDirtyCore_subdivision_edge p W hd hne

noncomputable def gramFreshDirtyPhysicalEdgeCollapse (e : GramIntrinsicCorePhysicalEdge new) :
    GramIntrinsicCorePhysicalEdge old:=
  gramSubdivisionPhysicalEdgeCollapse hab f e

theorem gramFreshDirtySegmentEquiv_symm_at_edge (e : GramIntrinsicCorePhysicalEdge new) :
    (E).symm (gramIntrinsicCorePhysicalEdgeSegment new e)=
      gramIntrinsicCorePhysicalEdgeSegment old (gramFreshDirtyPhysicalEdgeCollapse p W π hd hne e) :=
  gramSubdivisionSegmentEquiv_symm_at_edge hab f (gramFreshDirtyCore_subdivision_marks p W π hd hne) e

noncomputable def gramFreshDirtySegmentPhysicalFiberEquiv (C : GramIntrinsicCoreSegmentClass old) :
    GramIntrinsicSegmentPhysicalEdge new (E C) ≃
      {e : (graphEdgeSubdivision3 (gramIntrinsicCoreGraph old) oldB oldS).edgeSet //
        gramIntrinsicCorePhysicalEdgeSegment old
          (graphSubdivisionEdgeCollapse (gramIntrinsicCoreGraph old) hab e)=C}:=
  gramSubdivisionSegmentPhysicalFiberEquiv hab f (gramFreshDirtyCore_subdivision_marks p W π hd hne) C

theorem gramFreshDirtySegmentPhysicalEdge_card (C : GramIntrinsicCoreSegmentClass old) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new (E C))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge old C)+
        if gramIntrinsicCorePhysicalEdgeSegment old (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old)=C
          then 2 else 0 :=
  gramSubdivisionSegmentPhysicalEdge_card hab f (gramFreshDirtyCore_subdivision_marks p W π hd hne) C

theorem gramFreshDirtySegmentPhysicalEdge_card_selected :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new
      (E (gramIntrinsicCorePhysicalEdgeSegment old (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old))))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge old
        (gramIntrinsicCorePhysicalEdgeSegment old (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old)))+2:=by
  rw [gramFreshDirtySegmentPhysicalEdge_card p W π hd hne,ite_eq_left rfl]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
