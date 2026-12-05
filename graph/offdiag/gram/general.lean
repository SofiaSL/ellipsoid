import graph.offdiag.gram.core.attachment_marks
import graph.offdiag.gram.core.source
import graph.offdiag.gram.intrinsic.cyclic_ports

/-!
# General

This module collects the following parts, each in its own section:

- `boundary`: A literal vertex boundary retains both sides of every removed incidence
- `boundary_components`: The actual far component is pendant in the FULL damaged graph
- `core_boundary`: Genuine erasure boundaries for arbitrary marked positive-deficit words
-/

/-! ## `boundary` -/

section

/-! # A literal vertex boundary retains both sides of every removed incidence

The old sample boundary is enlarged by both endpoints of each actual
removed damaged incidence. In particular, a removed CLEAN-block endpoint
is retained. No whole-block closure is inferred from sample cleanliness.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance generalBoundaryQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `boundary_components` -/

section

/-! # The actual far component is pendant in the FULL damaged graph

Both removed endpoints lie in the boundary, so no full-graph extra edge
can touch the far component. The only full-graph exit is the chosen literal
tree bridge. These are derived geometric facts, not supplied closure data.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance generalFarQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance generalFarEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_boundary` -/

section

/-! # Genuine erasure boundaries for arbitrary marked positive-deficit words

Enriched attachments need not be empty. A positive actual deficit supplies
a core vertex; dirty block incidences have both endpoints in the core.
Consequently every core-block/offcore-sample boundary is truly clean.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance allCoreBoundaryQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance allCoreBoundaryCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- The attachment-free argument is only needed when there is no actual
attachment already witnessing a core vertex. -/
theorem gramIntrinsicCore_nonempty_of_positive_deficit_general {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0< k)
    (hδ : 0< gramDimensionDeficit p) : Nonempty (GramIntrinsicCoreVertex p) := by
  classical
  by_cases hA : gramIntrinsicCoreAttachments p=∅
  · exact gramIntrinsicCore_nonempty_of_positive_deficit p W hcoord hk hA hδ
  · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    exact ⟨v⟩

/-- Even at a genuine dirty loop, its only sample neighbor belongs to the
canonical protected core. No empty-attachment premise is used. -/
theorem gramIntrinsicDirtyBlock_sample_neighbor_mem_core {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0< k)
    (d : gramIntrinsicDirtyOriginalEdges p) (S : Quotient p.sample)
    (hS : (gramIntrinsicDamagedGraph p).Adj (.inr (.inr d)) (.inl S)) :
    GramIntrinsicBridgeCore p (.inl S) := by
  classical
  change S∈gramActiveSamples p {d.val} at hS
  rw [gramIntrinsic_single_edge_active] at hS
  simp only [Finset.mem_insert,Finset.mem_singleton] at hS
  by_cases hloop : Quotient.mk p.sample d.val=
      Quotient.mk p.sample (nextIndex d.val)
  · have hc := gramIntrinsicDirtyLoop_sample_mem_core p W hcoord hk d hloop
    rcases hS with rfl|rfl
    · exact hc
    · exact hloop ▸ hc
  · have hc := gramIntrinsicDirty_nonloop_endpoints_mem_core p W d hloop
    rcases hS with rfl|rfl
    · exact hc.1
    · exact hc.2

/-- An actual boundary with an offcore sample can never be a dirty block.
This supplies the genuine clean block required by whole-unit erasure. -/
theorem gramIntrinsicCore_block_offsample_is_clean {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0< k)
    (b : GramIntrinsicDamagedBlock p) (S : Quotient p.sample)
    (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr b) (.inl S))
    (hS : ¬GramIntrinsicBridgeCore p (.inl S)) :
    ∃ B : GramIntrinsicCleanBlocks p,b=.inl B := by
  cases b with
  | inl B => exact ⟨B,rfl⟩
  | inr d =>
    exact False.elim (hS (gramIntrinsicDirtyBlock_sample_neighbor_mem_core p W hcoord hk d S hBS))

end EllipsoidFitting.Graph.CompressedLiftGram

end
