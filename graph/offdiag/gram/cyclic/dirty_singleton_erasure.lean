import graph.offdiag.gram.fresh.dirty_tagged_segments
import graph.offdiag.gram.cyclic.unit_chart
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.fresh.core_source_ports

/-! # Original-position dirty singleton contraction with actual cyclic ports

The original outgoing edge is noncovered and the original sample is truly
globally singleton. Cyclic reindexing places that same edge at literal last.
Dirty-old status is derived; the collapsed-loop branch is retained. In the
nonloop branch every enriched tag and original endpoint is transported by
the real dirty subdivision and the explicit original cyclic rotation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance cyclicDirtySingletonQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cyclicDirtySingletonCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+2)) (W : GramPatternPairing p)
variable (i : Fin (n+2)) (hsingle : ∀j,p.sample.r i j→ j=i)
local notation "e" => gramSingletonRotation i
local notation "R" => gramPatternPairingReindex W e (gramSingletonRotation_next i)
local notation "hs" => gramSingletonRotation_preserves_singleton p i hsingle

/-- This is generation of the actual rotated raw, not an assumed kernel. -/
theorem gramCyclicDirtySingleton_rotated_minimal :
    gramMinimalPattern R=(gramMinimalPattern W).cyclicReindex e := by
  apply GramWickPattern.ext
  · exact gramSampleSetoid_reindex_eq W.val e (gramSingletonRotation_next i)
  · exact gramCoordinateSetoid_reindex_eq W.val e

variable (hncovered : i∉gramIntrinsicCoveredEdges (gramMinimalPattern W))
include hncovered

theorem gramCyclicDirtySingleton_rotated_noncovered :
    Fin.last (n+1)∉gramIntrinsicCoveredEdges (gramMinimalPattern R) := by
  rw [gramCyclicDirtySingleton_rotated_minimal p W i]
  intro h
  have hh := (gramIntrinsicCoveredEdges_cyclic_mem (gramMinimalPattern W) e
    (gramSingletonRotation_next i) (Fin.last (n+1))).mp h
  rw [gramSingletonRotation_last] at hh
  exact hncovered hh

/-- Actual oldlast dirty is inferred after the true original rotation. -/
theorem gramCyclicDirtySingletonErased_last_dirty :
    Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramCyclicSingletonErasedPattern p W i hsingle) :=
  gramDirtySingletonErased_last_dirty (p.cyclicReindex e) R hs
    (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered)

/-- The condition deliberately keeps the collapsed dirty-loop branch. -/
def GramCyclicDirtySingletonNonloop : Prop :=
  GramDirtySingletonErasedNonloop (p.cyclicReindex e) R hs

noncomputable def gramCyclicDirtySingletonErasedTaggedPortEquiv
    (hne : GramCyclicDirtySingletonNonloop p W i hsingle) :
    GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle) ≃
      GramIntrinsicTaggedCorePort (gramMinimalPattern W) := by
  let E := gramDirtySingletonErasedTaggedPortEquiv (p.cyclicReindex e) R hs
    (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered) hne
  let E' : GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle) ≃
      GramIntrinsicTaggedCorePort ((gramMinimalPattern W).cyclicReindex e) :=
    (congrArg (fun r : GramWickPattern (n+2) =>
      GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle) ≃
        GramIntrinsicTaggedCorePort r) (gramCyclicDirtySingleton_rotated_minimal p W i)).mp E
  exact E'.trans (gramIntrinsicTaggedCorePortCyclicEquiv (gramMinimalPattern W) (gramMinimalPairing W) e
    (gramSingletonRotation_next i))

/-- Every original endpoint includes its actual attachment tag's choice
at the subdivided dirty incidence, followed by the original cyclic chart. -/
@[simp] theorem gramCyclicDirtySingletonErasedTaggedPortEquiv_original
    (hne : GramCyclicDirtySingletonNonloop p W i hsingle)
    (z : GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle)) :
    gramIntrinsicTaggedCorePort_original
      (gramCyclicDirtySingletonErasedTaggedPortEquiv p W i hsingle hncovered hne z)=
        gramSampleEndpointCyclicEquiv e
          (gramFreshDirtyTaggedEndpoint (gramCyclicSingletonErasedPattern p W i hsingle)
            (gramCyclicSingletonErasedPairing p W i hsingle)
            (gramCyclicDirtySingletonErased_last_dirty p W i hsingle hncovered) z.1.val
              (gramIntrinsicTaggedCorePort_original z)) := by
  let E := gramDirtySingletonErasedTaggedPortEquiv (p.cyclicReindex e) R hs
    (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered) hne
  let E' : GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle) ≃
      GramIntrinsicTaggedCorePort ((gramMinimalPattern W).cyclicReindex e) :=
    (congrArg (fun r : GramWickPattern (n+2) =>
      GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle) ≃
        GramIntrinsicTaggedCorePort r) (gramCyclicDirtySingleton_rotated_minimal p W i)).mp E
  change gramIntrinsicTaggedCorePort_original
    (gramIntrinsicTaggedCorePortCyclicEquiv (gramMinimalPattern W) (gramMinimalPairing W) e
      (gramSingletonRotation_next i) (E' z))=_
  rw [gramIntrinsicTaggedCorePortCyclicEquiv_original]
  apply congrArg (gramSampleEndpointCyclicEquiv e)
  have hcast : gramIntrinsicTaggedCorePort_original (E' z)=
      gramIntrinsicTaggedCorePort_original (E z) :=
    original_port_cast_equiv (gramCyclicDirtySingleton_rotated_minimal p W i) E z
  have horiginal := @gramDirtySingletonErasedTaggedPortEquiv_original n
    (p.cyclicReindex e) R hs
      (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered) hne z
  have hE : E=gramDirtySingletonErasedTaggedPortEquiv (p.cyclicReindex e) R hs
      (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered) hne := rfl
  have hpoint := congrArg
    (fun F : GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle) ≃
        GramIntrinsicTaggedCorePort (gramMinimalPattern R) =>
      gramIntrinsicTaggedCorePort_original (F z)) hE
  change gramIntrinsicTaggedCorePort_original (E' z)=
    gramFreshDirtyTaggedEndpoint
      (gramFreshSingletonErasedPattern (p.cyclicReindex e) R hs)
      (gramFreshSingletonErasedPairing (p.cyclicReindex e) R hs)
      (gramDirtySingletonErased_last_dirty (p.cyclicReindex e) R hs
        (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered)) z.1.val
        (gramIntrinsicTaggedCorePort_original z)
  exact hcast.trans (hpoint.trans horiginal)

end
end EllipsoidFitting.Graph.CompressedLiftGram
