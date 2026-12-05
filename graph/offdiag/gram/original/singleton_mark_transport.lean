import graph.offdiag.gram.core.source
import Mathlib.Order.Circular.ZMod
import graph.offdiag.gram.fresh.core_source_ports
import graph.offdiag.gram.intrinsic.cyclic_ports

/-!
# Singleton mark transport

This module collects the following parts, each in its own section:

- `cyclic_order`: The retained original edge maps preserve true cyclic order
- `singleton_source_ports`: Original outgoing root retention under a covered singleton erasure
- `singleton_core_attachments`: Actual enriched attachments under a covered singleton erasure
- `singleton_mark_transport`: Actual original-position core marks under covered singleton erasure
-/

/-! ## `cyclic_order` -/

section

/-! # The retained original edge maps preserve true cyclic order

Literal interval erasure and inverse singleton charts retain the cyclic
order of every triple of original positions. Composing these embeddings
therefore retains the chronological source spine through normalization.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramFinCycle_val {k : ℕ} (r i : Fin k) :
    (finCycle r i).val=if i.val+r.val< k then i.val+r.val else i.val+r.val-k := by
  change (i.val+r.val)%k=_
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have he : i.val+r.val=(i.val+r.val-k)+k := by omega
    calc
      _=((i.val+r.val-k)+k)%k := congrArg (fun x : ℕ => x%k) he
      _=(i.val+r.val-k)%k := by
        simp only [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
      _=_ := Nat.mod_eq_of_lt (by have hi := i.isLt;have hr := r.isLt;omega)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `singleton_source_ports` -/

section

/-! # Original outgoing root retention under a covered singleton erasure

Coverage is an actual hypothesis about the erased original edge. A
singleton sample alone does not imply it. The inverse chart maps the
retained source edge, with no source/target exchange.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem cyclic_source_image {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    gramIntrinsicCoreSourcePorts p=(gramIntrinsicCoreSourcePorts (p.cyclicReindex e)).image e := by
  ext i
  constructor
  · intro hi
    refine Finset.mem_image.mpr ⟨e.symm i,?_,e.apply_symm_apply i⟩
    apply (gramIntrinsicCoreSourcePorts_cyclic_mem p W e he _).mpr
    simpa only [Equiv.apply_symm_apply] using hi
  · intro hi
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hi
    exact heq ▸ (gramIntrinsicCoreSourcePorts_cyclic_mem p W e he j).mp hj

theorem gramOriginalSingleton_coreSourcePorts_eq_image {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 2≤ k)
    (i : Fin k) (hsingle : ∀j,p.sample.r i j → j=i)
    (hcovered : i∈gramIntrinsicCoveredEdges (gramMinimalPattern W)) :
    gramIntrinsicCoreSourcePorts (gramMinimalPattern W)=
      (gramIntrinsicCoreSourcePorts (gramOriginalSingletonErasedPattern p W hk i hsingle)).image
        (gramOriginalSingletonRetainedEdge hk i) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      let e := gramSingletonRotation i
      let R := gramPatternPairingReindex W e (gramSingletonRotation_next i)
      have hR : gramMinimalPattern R=(gramMinimalPattern W).cyclicReindex e := by
        apply GramWickPattern.ext
        · exact gramSampleSetoid_reindex_eq W.val e (gramSingletonRotation_next i)
        · exact gramCoordinateSetoid_reindex_eq W.val e
      have hcov : Fin.last (n+1)∈gramIntrinsicCoveredEdges (gramMinimalPattern R) := by
        rw [hR]
        apply (gramIntrinsicCoveredEdges_cyclic_mem (gramMinimalPattern W) e
          (gramSingletonRotation_next i) (Fin.last (n+1))).mpr
        simpa only [e,gramSingletonRotation_last] using hcovered
      have hfresh := gramFreshSingletonErasedCoreSourcePorts_eq_image
        (p.cyclicReindex e) R (gramSingletonRotation_preserves_singleton p i hsingle) hcov
      have hrot : gramIntrinsicCoreSourcePorts (gramMinimalPattern W)=
          (gramIntrinsicCoreSourcePorts (gramMinimalPattern R)).image e := by
        rw [hR]
        exact cyclic_source_image (gramMinimalPattern W) (gramMinimalPairing W) e
          (gramSingletonRotation_next i)
      rw [hrot,hfresh,Finset.image_image]
      rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `singleton_core_attachments` -/

section

/-! # Actual enriched attachments under a covered singleton erasure

The original cyclic chart and genuine clean inverse carry the canonical
core attachments. No core-stability premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramOriginalSingletonErasedAttachmentEquiv {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 2≤ k)
    (i : Fin k) (hsingle : ∀j,p.sample.r i j → j=i)
    (hcovered : i∈gramIntrinsicCoveredEdges (gramMinimalPattern W)) :
    gramIntrinsicCoreAttachments (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃
      gramIntrinsicCoreAttachments (gramMinimalPattern W) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      let e := gramSingletonRotation i
      let R := gramPatternPairingReindex W e (gramSingletonRotation_next i)
      have hR : gramMinimalPattern R=(gramMinimalPattern W).cyclicReindex e := by
        apply GramWickPattern.ext
        · exact gramSampleSetoid_reindex_eq W.val e (gramSingletonRotation_next i)
        · exact gramCoordinateSetoid_reindex_eq W.val e
      have hcov : Fin.last (n+1)∈gramIntrinsicCoveredEdges (gramMinimalPattern R) := by
        rw [hR]
        apply (gramIntrinsicCoveredEdges_cyclic_mem (gramMinimalPattern W) e
          (gramSingletonRotation_next i) (Fin.last (n+1))).mpr
        simpa only [e,gramSingletonRotation_last] using hcovered
      let E := gramFreshSingletonErasedAttachmentEquiv (p.cyclicReindex e) R
        (gramSingletonRotation_preserves_singleton p i hsingle) hcov
      have E' : gramIntrinsicCoreAttachments (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃
          gramIntrinsicCoreAttachments ((gramMinimalPattern W).cyclicReindex e) :=
        (congrArg (fun r : GramWickPattern (n+2) =>
          gramIntrinsicCoreAttachments (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃
            gramIntrinsicCoreAttachments r) hR).mp E
      exact E'.trans (gramIntrinsicCoreAttachmentCyclicEquiv (gramMinimalPattern W) e
        (gramSingletonRotation_next i))

theorem gramOriginalSingletonErased_attachments_empty {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 2≤ k)
    (i : Fin k) (hsingle : ∀j,p.sample.r i j → j=i)
    (hcovered : i∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
    (hA : gramIntrinsicCoreAttachments (gramMinimalPattern W)=∅) :
    gramIntrinsicCoreAttachments (gramOriginalSingletonErasedPattern p W hk i hsingle)=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have h := (gramOriginalSingletonErasedAttachmentEquiv p W hk i hsingle hcovered ⟨v,hv⟩).property
  simp [hA] at h

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `singleton_mark_transport` -/

section

/-! # Actual original-position core marks under covered singleton erasure

The canonical endpoint map keeps both original sides. In particular an
incoming endpoint of the split edge moves to the new edge; this is not the
outgoing retained-edge map. Every attachment tag survives distinctly.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance singletonMarkQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance singletonMarkCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end
