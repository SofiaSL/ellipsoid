import graph.offdiag.gram.marked.prefix_decoder_exists
import graph.offdiag.gram.tagged.short_core_mass
import graph.offdiag.gram.fresh.dirty_tagged_segments
import graph.offdiag.gram.intrinsic.reflected_segments
import graph.offdiag.gram.dirty.boundary_root_chart
import graph.offdiag.gram.clean.last_root_roundtrip

/-!
# Target old root

This module collects the following parts, each in its own section:

- `tag_status`: Actual dirty status of retained attachment-tagged ports
- `reflected_segment_status`: Computed segment kind under dirty insertion and reflection
- `target_old_root`: The genuine inverse old root of a dirty target strip
-/

/-! ## `tag_status` -/

section

/-! # Actual dirty status of retained attachment-tagged ports

The attachment-dependent split endpoint is tested on its literal edge.
Both ordinary endpoints and the alternate dirty-block endpoint reflect
actual dirty membership. Thus the computed inverse boundary tag is a
true dirty old root, without assuming its status as decoder data.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramFreshOldEndpoint_dirty_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (x : GramSampleEndpoint (n+1)) :
    (gramFreshOldEndpoint n x).1∈gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π) ↔
      x.1∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W) := by
  rcases x with ⟨e,u⟩
  fin_cases u
  · change (gramFreshOldEndpoint n (e,0)).1∈
      gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π) ↔
        e∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)
    rw [gramFreshOldEndpoint_source]
    exact gramFreshDirtyEdge_old_iff p W π e
  · change (gramFreshOldEndpoint n (e,1)).1∈
      gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π) ↔
        e∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)
    by_cases he : e=Fin.last n
    · subst e
      rw [gramFreshOldEndpoint_target_last]
      exact gramFreshDirtyEdge_new_iff p W π
    · rw [gramFreshOldEndpoint_target_other n e he]
      exact gramFreshDirtyEdge_old_iff p W π e

theorem gramFreshDirtyTaggedEndpoint_dirty_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (u : GramIntrinsicCoreVertex (gramMinimalPattern W)) (x : GramSampleEndpoint (n+1)) :
    (gramFreshDirtyTaggedEndpoint p W hd u x).1∈
      gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π) ↔
      x.1∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W) := by
  by_cases h : u.val=Sum.inr (gramFreshOldDirtyBlock p W hd) ∧ x=(Fin.last n,1)
  · obtain ⟨hu,rfl⟩ := h
    rw [gramFreshDirtyTaggedEndpoint_block p W hd u hu]
    exact gramFreshDirtyEdge_old_iff p W π (Fin.last n)
  · simp only [gramFreshDirtyTaggedEndpoint,ite_eq_right h]
    exact gramFreshOldEndpoint_dirty_iff p W π x

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `reflected_segment_status` -/

section

/-! # Computed segment kind under dirty insertion and reflection

True original-tag dirty membership and true tagged segment naturality
determine the kind of each marked physical component. No independently
supplied component status word occurs.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section Dirty
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (π : Equiv.Perm (Fin 2))
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
  (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
    Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
local notation "old" => gramMinimalPattern W
local notation "new" => gramFreshInsertedPattern p W π

theorem gramFreshDirtyTaggedPort_dirty_iff (z : GramIntrinsicTaggedCorePort old) :
    (gramIntrinsicTaggedCorePort_original
      (gramFreshDirtyTaggedCorePortEquiv p W π hd hne z)).1∈gramIntrinsicDirtyOriginalEdges new ↔
        (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges old := by
  rw [gramFreshDirtyTaggedCorePortEquiv_original]
  exact gramFreshDirtyTaggedEndpoint_dirty_iff p W π hd z.1.val
    (gramIntrinsicTaggedCorePort_original z)

end Dirty

section Reflection
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)

theorem gramIntrinsicTaggedCorePort_reflected_dirty_iff
    (z : GramIntrinsicTaggedCorePort p.reflected) :
    (gramIntrinsicTaggedCorePort_original
      (gramIntrinsicTaggedCorePortReflectionEquiv p W z)).1∈gramIntrinsicDirtyOriginalEdges p ↔
        (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p.reflected := by
  rw [gramIntrinsicTaggedCorePortReflectionEquiv_original]
  change Fin.rev (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p ↔
    (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p.reflected
  exact (gramIntrinsicDirtyOriginalEdges_reflected_mem p
    (gramIntrinsicTaggedCorePort_original z).1).symm

end Reflection
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `target_old_root` -/

section

/-! # The genuine inverse old root of a dirty target strip

The actual boundary singleton determines its chart. Its inverse tag is
proved to lie at literal old-last/target, using the original endpoint
formula and the injectivity of the actual endpoint embedding. No old root
position or cyclic chart is added as independent reader data.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- A target on the inserted last edge has the unique ordinary old
last-target preimage. The alternate block endpoint cannot equal it. -/
theorem gramFreshDirtyTaggedEndpoint_last_target_preimage {n : ℕ}
    (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (u : GramIntrinsicCoreVertex (gramMinimalPattern W)) (x : GramSampleEndpoint (n+1))
    (hx : gramFreshDirtyTaggedEndpoint p W hd u x=(Fin.last (n+1),1)) :
    x=(Fin.last n,1) := by
  by_cases h : u.val=Sum.inr (gramFreshOldDirtyBlock p W hd) ∧ x=(Fin.last n,1)
  · exact h.2
  · have ho : gramFreshOldEndpoint n x=(Fin.last (n+1),1) := by
      simpa only [gramFreshDirtyTaggedEndpoint,ite_eq_right h] using hx
    apply (gramFreshOldEndpoint n).injective
    exact ho.trans (gramFreshOldEndpoint_target_last n).symm

private theorem dirtyRoot_raw_unrotate {k : ℕ} (P Q : GramRawPairing k)
    (e : Equiv.Perm (Fin k)) (h : gramRawPairingReindex P e.symm=Q) :
    P=gramRawPairingReindex Q e := by
  have hh := congrArg (fun R : GramRawPairing k => gramRawPairingReindex R e) h
  have hr := gramRawPairingReindex_symm P e.symm
  simp only [Equiv.symm_symm] at hr
  exact hr.symm.trans hh

section
variable {n : ℕ} (A : GramMinimalConfiguration (n+2))
  (hfull : ∀v : GramIntrinsicDamagedVertex A.1,GramIntrinsicBridgeCore A.1 v)
  (z : GramIntrinsicTaggedCorePort A.1)
  (hd : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges A.1)
  (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge A.1
    (gramIntrinsicCoreBoundarySegmentProjection A.1 (gramIntrinsicTaggedCorePortBoundary A.1 z))))
  (ht : (gramIntrinsicTaggedCorePort_original z).2=1)

local notation "D" => gramMarkedDirtyBoundaryPivot
  (Sigma.fst A) (Subtype.val (Sigma.snd A)) hfull z hd hlong
local notation "Q" => gramMarkedDirtyBoundaryErased A hfull z hd hlong
local notation "zold" => gramMarkedDirtyBoundaryErasedRootTag A hfull z hd hlong
local notation "π" => gramMarkedDirtyBoundaryOrientation A hfull z hd hlong
local notation "hdQ" => gramMarkedDirtyBoundaryErased_dirty A hfull z hd hlong
include A hfull z hd hlong ht

/-- The real forward endpoint of the inverse tag is the inserted
last-target endpoint in its actual singleton chart. -/
theorem gramMarkedDirtyTargetErasedRoot_forwardEndpoint :
    gramFreshDirtyTaggedEndpoint (Q).1 (Q).2.val hdQ
      (zold).1.val (gramIntrinsicTaggedCorePort_original zold)=(Fin.last (n+1),1) := by
  let e := gramSingletonRotation (D).index
  let E := gramCyclicDirtySingletonErasedTaggedPortEquiv A.1 A.2.val (D).index (D).singleton
    (GramDirtyLongStripPivot.outgoing_noncovered D A.2.val A.2.property)
    (GramDirtyLongStripPivot.erased_nonloop D A.2.val hfull hlong)
  let x := gramFreshDirtyTaggedEndpoint (Q).1 (Q).2.val hdQ
    (zold).1.val (gramIntrinsicTaggedCorePort_original zold)
  have hpoint : gramSampleEndpointCyclicEquiv e x=gramIntrinsicTaggedCorePort_original z := by
    have h := congrArg gramIntrinsicTaggedCorePort_original
      (gramMarkedDirtyBoundaryErasedRootTag_rebuild A hfull z hd hlong)
    change gramIntrinsicTaggedCorePort_original (gramTaggedPatternEquiv A.2.property (E zold))=_ at h
    rw [gramTaggedPatternEquiv_original] at h
    have hf := @gramCyclicDirtySingletonErasedTaggedPortEquiv_original n
      A.1 A.2.val (D).index (D).singleton
      (GramDirtyLongStripPivot.outgoing_noncovered D A.2.val A.2.property)
      (GramDirtyLongStripPivot.erased_nonloop D A.2.val hfull hlong) zold
    change gramIntrinsicTaggedCorePort_original (E zold)=gramSampleEndpointCyclicEquiv e x at hf
    exact hf.symm.trans h
  have hi : (D).index=(gramIntrinsicTaggedCorePort_original z).1 :=
    gramMarkedDirtyBoundary_target_index A.1 A.2.val (by omega) hfull z hd hlong ht
  have hx : x=(Fin.last (n+1),1) := by
    apply (gramSampleEndpointCyclicEquiv e).injective
    apply hpoint.trans
    apply Prod.ext
    · exact hi.symm.trans (gramSingletonRotation_last (D).index).symm
    · exact ht
  exact hx

/-- The actual inverse dirty tag has literal old-last/target endpoint. -/
theorem gramMarkedDirtyTargetErasedRoot_original :
    gramIntrinsicTaggedCorePort_original zold=(Fin.last n,1) :=
  gramFreshDirtyTaggedEndpoint_last_target_preimage (Q).1 (Q).2.val hdQ
    (zold).1.val (gramIntrinsicTaggedCorePort_original zold)
    (gramMarkedDirtyTargetErasedRoot_forwardEndpoint A hfull z hd hlong ht)

/-- The independent dirty reader computes its output root from its old
tag, then normalizes that actual root at last. On the genuine target
chart this reconstructs every original raw mate. -/
theorem gramMarkedDirtyTarget_last_raw_roundtrip
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last (n+1)) :
    gramMinimalConfigurationRaw A=
      gramRawPairingReindex
        (gramFreshInsert n π (gramMinimalConfigurationRaw Q))
        (gramSingletonRotation
          (gramFreshDirtyTaggedEndpoint (Q).1 (Q).2.val hdQ
            (zold).1.val (gramIntrinsicTaggedCorePort_original zold)).1) := by
  let e := gramSingletonRotation (D).index
  let P := gramFreshInsert n π (gramMinimalConfigurationRaw Q)
  let x := gramFreshDirtyTaggedEndpoint (Q).1 (Q).2.val hdQ
    (zold).1.val (gramIntrinsicTaggedCorePort_original zold)
  have hraw : P=gramRawPairingReindex (gramMinimalConfigurationRaw A) e :=
    dirtyRoot_raw_unrotate P (gramMinimalConfigurationRaw A) e
      (gramMarkedDirtyBoundaryErased_raw_rebuild A hfull z hd hlong)
  have hx : x=(Fin.last (n+1),1) :=
    gramMarkedDirtyTargetErasedRoot_forwardEndpoint A hfull z hd hlong ht
  have hi : e x.1=Fin.last (n+1) := by
    rw [hx]
    exact (gramSingletonRotation_last (D).index).trans
      ((gramMarkedDirtyBoundary_target_index A.1 A.2.val (by omega) hfull z hd hlong ht).trans hzlast)
  exact (gramCleanRoot_raw_rotation_recovery (gramMinimalConfigurationRaw A) P e
    (gramSingletonRotation_next (D).index) x.1 hi hraw).symm

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
