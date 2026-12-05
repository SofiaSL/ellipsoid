import graph.offdiag.gram.bare.core
import graph.offdiag.gram.intrinsic.segment_coordinates
import graph.offdiag.gram.intrinsic.segment_pivot_geometry
import graph.offdiag.gram.intrinsic.dirty_strip_outgoing
import graph.offdiag.gram.intrinsic.segment

/-!
# Core

This module collects the following parts, each in its own section:

- `core_size`: Literal original length is controlled by actual all-core incidence size
- `core_strip_pivot`: Genuine clean or dirty contraction pivots in a long all-core strip
-/

/-! ## `core_size` -/

section

/-! # Literal original length is controlled by actual all-core incidence size

Clean support length equals its actual sample-incidence count. Dirty
original loops contribute the explicit one-incidence correction already
present in the checked ledger. Thus this is an occurrence bound, not an
inference that a small quotient alone forces a short original word.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance allCoreSizeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance allCoreSizeVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _
noncomputable local instance allCoreSizeEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

theorem gramIntrinsic_length_le_damaged_incidences {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) :
    k≤ Nat.card (GramIntrinsicDamagedIncidence p) := by
  have hI := gramIntrinsicDamagedIncidence_card_add_loops p W
  have hloop := Finset.card_le_card (Finset.subset_univ (gramIntrinsicDirtyLoopEdges p))
  simp only [Finset.card_univ,Fintype.card_coe] at hloop
  omega

theorem gramIntrinsic_length_le_full_edges {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) :
    k≤(gramIntrinsicDamagedGraph p).edgeFinset.card := by
  have hE : (gramIntrinsicDamagedGraph p).edgeFinset.card=
      Nat.card (GramIntrinsicDamagedIncidence p) := by
    rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card]
    exact (Nat.card_congr (gramIntrinsicDamagedIncidenceEdgeEquiv p)).symm
  rw [hE]
  exact gramIntrinsic_length_le_damaged_incidences p W

/-- A genuine all-core minimum retains enough actual physical incidences
to control every original edge occurrence. -/
theorem gramAllCore_length_le_core_edges {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (_hmin : gramMinimalPattern W=p) (_hk : 0< k)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    k≤(gramIntrinsicCoreGraph p).edgeFinset.card := by
  rw [(gramBareCoreGraphIso p hfull).card_edgeFinset_eq]
  exact gramIntrinsic_length_le_full_edges p W

theorem gramAllCore_length_le_core_physical_edges {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hmin : gramMinimalPattern W=p) (hk : 0< k)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    k≤ Nat.card (GramIntrinsicCorePhysicalEdge p) := by
  simpa only [GramIntrinsicCorePhysicalEdge,SimpleGraph.edgeFinset_card,
    ←Nat.card_eq_fintype_card] using gramAllCore_length_le_core_edges p W hmin hk hfull

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_strip_pivot` -/

section

/-! # Genuine clean or dirty contraction pivots in a long all-core strip

Every datum is chosen from original incidences. The clean alternative
contains the actual full sample neighbor fiber and a two-edge intrinsic
clean block; the dirty alternative is an actual original singleton with
a dirty outgoing edge. No endpoint cover or old-clean inverse is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance stripPivotQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance stripPivotCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

structure GramCleanLongStripPivot {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) where
  B : GramIntrinsicCleanBlocks p
  N : GramIntrinsicCleanBlocks p
  S : Quotient p.sample
  X : Quotient p.sample
  s : GramIntrinsicCoreVertex p
  n : GramIntrinsicCoreVertex p
  x : GramIntrinsicCoreVertex p
  b : GramIntrinsicCoreVertex p
  sample_left : s.val=Sum.inl S
  block_unit : n.val=Sum.inr (Sum.inl N)
  sample_fresh : x.val=Sum.inl X
  block_retained : b.val=Sum.inr (Sum.inl B)
  left_adj : (gramIntrinsicCoreGraph p).Adj s n
  middle_adj : (gramIntrinsicCoreGraph p).Adj n x
  right_adj : (gramIntrinsicCoreGraph p).Adj x b
  sample_ne : S≠X
  block_ne : B≠N
  unit_unmarked : n∉gramIntrinsicCoreAttachments p
  sample_unmarked : x∉gramIntrinsicCoreAttachments p
  component : Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
    (⟨(n,x),middle_adj⟩ : GramIntrinsicCoreDart p)=C
  full_neighbors : (gramIntrinsicDamagedGraph p).neighborFinset (Sum.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)}
  unit_card : (gramIntrinsicCleanBlockEdges p N).card=2
  no_fold : S∉gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)

/-- The selected original singleton retains its true long-component
location, so later nonloop exclusion can use the actual four-cycle lemma. -/
structure GramDirtyLongStripPivot {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) where
  incidence : GramInternalBlockSampleDart p C
  edge : gramIntrinsicDirtyOriginalEdges p
  block_eq : incidence.block=Sum.inr edge
  index : Fin k
  sample_eq : Quotient.mk p.sample index=incidence.sample
  singleton : ∀j,p.sample.r index j → j=index
  outgoing_dirty : index∈gramIntrinsicDirtyOriginalEdges p

end EllipsoidFitting.Graph.CompressedLiftGram

end
