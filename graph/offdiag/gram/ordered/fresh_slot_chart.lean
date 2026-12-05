import graph.offdiag.gram.intrinsic.reflected_segments
import graph.offdiag.gram.ordered.dirty_singleton_family
import graph.offdiag.gram.normalization_mark_maps

/-!
# Fresh slot chart

This module collects the following parts, each in its own section:

- `fresh_mark_transport`: Actual enriched marks through the ordered covered fresh chart
- `fresh_slot_chart`: Original-slot chart for the checked cyclic fresh insertion. This exposes its exact old and new endpoint images, so local closed intervals can be compared with stationary singleton surgery literally.
-/

/-! ## `fresh_mark_transport` -/

section

/-! # Actual enriched marks through the ordered covered fresh chart

The endpoint map is the inverse old cyclic chart, the true fresh endpoint
injection, and the inverse parent cyclic chart. In particular it retains
the incoming-side movement at the split. The core, attachment and tagged
port equivalences are composed from the actual primitive equivalences.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

namespace GramCoreMarkTransport

/-- Inversion is available along a genuine literal endpoint equivalence;
no inverse of an arbitrary embedding is asserted. -/
noncomputable def inverseEquiv {j k : ℕ} {p : GramWickPattern j} {q : GramWickPattern k}
    (E : GramSampleEndpoint j≃GramSampleEndpoint k)
    (T : GramCoreMarkTransport p q E.toEmbedding) :
    GramCoreMarkTransport q p E.symm.toEmbedding where
  core := T.core.symm
  attachments := T.attachments.symm
  tagged := T.tagged.symm
  original z := by
    apply E.injective
    change E (gramIntrinsicTaggedCorePort_original (T.tagged.symm z))=
      E (E.symm (gramIntrinsicTaggedCorePort_original z))
    rw [Equiv.apply_symm_apply]
    have h := T.original (T.tagged.symm z)
    change gramIntrinsicTaggedCorePort_original (T.tagged (T.tagged.symm z))=
      E (gramIntrinsicTaggedCorePort_original (T.tagged.symm z)) at h
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

end GramCoreMarkTransport

/-- A true length cast preserves both original endpoint coordinates. -/
def gramEndpointLengthEquiv {j k : ℕ} (h : j=k) :
    GramSampleEndpoint j≃GramSampleEndpoint k :=
  Equiv.cast (congrArg GramSampleEndpoint h)

noncomputable def gramLengthCoreMarkTransport {j k : ℕ} (h : j=k)
    (Q : GramMinimalConfiguration j) :
    GramCoreMarkTransport Q.1 (gramMinimalConfigurationLengthEquiv h Q).1
      (gramEndpointLengthEquiv h).toEmbedding := by
  cases h
  exact GramCoreMarkTransport.refl Q.1

/-- The actual original endpoint embedding, retaining the incoming-side
movement of the selected split as well as the two cyclic charts. -/
def gramOrderedFreshRetainedEndpoint {n : ℕ} (i : Fin (n+1)) :
    GramSampleEndpoint (n+1)↪GramSampleEndpoint (n+2) :=
  ((gramSampleEndpointCyclicEquiv (finCycle (gramOrderedFreshOldStart i))).symm.toEmbedding).trans
    ((gramFreshOldEndpoint n).trans
      (gramSampleEndpointCyclicEquiv (finCycle (gramOrderedFreshParentStart i)).symm).symm.toEmbedding)

@[simp] theorem gramOrderedFreshRetainedEndpoint_side {n : ℕ} (i : Fin (n+1))
    (x : GramSampleEndpoint (n+1)) :
    (gramOrderedFreshRetainedEndpoint i x).2=x.2 := rfl

/-- A genuinely covered fresh split transports every true enriched tag
through its actual wedge. The whole old word may be marked. -/
noncomputable def gramOrderedFreshCoreMarkTransport_of_covered {n : ℕ}
    (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1))
    (hcovered : i∈gramIntrinsicCoveredEdges Q.1) :
    GramCoreMarkTransport Q.1 (gramOrderedFreshInsert i π Q).1
      (gramOrderedFreshRetainedEndpoint i) := by
  let e := finCycle (gramOrderedFreshOldStart i)
  let f := finCycle (gramOrderedFreshParentStart i)
  let R := gramMinimalConfigurationReindex Q e (finCycle_nextIndex (gramOrderedFreshOldStart i))
  let F := (gramFreshSingletonConfiguration n (π,R)).val
  let hB := exists_gramOrderedFreshRotatedCleanBlock_of_covered i Q hcovered
  let B := Classical.choose hB
  have hBlast := Classical.choose_spec hB
  let T0 := GramCoreMarkTransport.inverseEquiv (gramSampleEndpointCyclicEquiv e)
    (gramCyclicCoreMarkTransport Q.1 Q.2.val e (finCycle_nextIndex (gramOrderedFreshOldStart i)))
  let T1 : GramCoreMarkTransport (gramMinimalPattern R.2.val)
      (gramFreshInsertedPattern R.1 R.2.val π) (gramFreshOldEndpoint n) :=
    { core := gramFreshCleanCoreGraphIso R.1 R.2.val π B hBlast
      attachments := gramFreshCleanCoreAttachmentEquiv R.1 R.2.val π B hBlast
      tagged := gramFreshCleanTaggedCorePortEquiv R.1 R.2.val π B hBlast
      original := gramFreshCleanTaggedCorePortEquiv_original R.1 R.2.val π B hBlast }
  let T2 := GramCoreMarkTransport.inverseEquiv (gramSampleEndpointCyclicEquiv f.symm)
    (gramCyclicCoreMarkTransport F.1 F.2.val f.symm
      (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i))))
  exact T0.trans ((T1.congrSource R.2.property).trans T2)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `fresh_slot_chart` -/

section

/-! Original-slot chart for the checked cyclic fresh insertion. This
exposes its exact old and new endpoint images, so local closed intervals
can be compared with stationary singleton surgery literally. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof
variable {n : ℕ}

theorem gramSlotReindex_outgoing (e : Equiv.Perm (Fin n)) (i : Fin n) (u : Fin 2) :
    gramSlotReindex e (gramOutgoingSlot i u)=gramOutgoingSlot (e i) u:=by
  fin_cases u <;> rfl

theorem gramSlotReindex_incoming (e : Equiv.Perm (Fin n)) (i : Fin n) (u : Fin 2) :
    gramSlotReindex e (gramIncomingSlot i u)=gramIncomingSlot (e i) u:=by
  fin_cases u <;> rfl

noncomputable def gramOrderedFreshSlotEquiv (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) :
    GramWickSlot (n+1)⊕GramWickSlot 1≃GramWickSlot (n+2):=
  (Equiv.sumCongr (gramSlotReindex (finCycle (gramOrderedFreshOldStart i))).symm (Equiv.refl _)).trans
    ((gramFreshSlotEquiv n π).trans (gramSlotReindex (finCycle (gramOrderedFreshParentStart i))))

noncomputable def gramOrderedFreshRawInsert (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) : GramRawPairing (n+2):=
  gramRawPairingReindex (gramFreshInsert n π
    (gramRawPairingReindex P (finCycle (gramOrderedFreshOldStart i))))
      (finCycle (gramOrderedFreshParentStart i)).symm

theorem gramOrderedFreshRawInsert_old (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (z : GramWickSlot (n+1)) :
    (gramOrderedFreshRawInsert i π P).val (gramOrderedFreshSlotEquiv i π (.inl z))=
      gramOrderedFreshSlotEquiv i π (.inl (P.val z)):=by
  simp only [gramOrderedFreshRawInsert,gramRawPairingReindex_apply,gramSlotReindex_symm,
    Equiv.symm_symm,gramOrderedFreshSlotEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,
    Sum.map_inl,Equiv.symm_apply_apply]
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    ((gramFreshInsert n π (gramRawPairingReindex P (finCycle (gramOrderedFreshOldStart i)))).val
      (gramFreshOldSlot n π ((gramSlotReindex (finCycle (gramOrderedFreshOldStart i))).symm z)))=_
  rw [gramFreshInsert_old,gramRawPairingReindex_apply,Equiv.apply_symm_apply]
  rfl

theorem gramOrderedFreshRawInsert_new (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (z : GramWickSlot 1) :
    (gramOrderedFreshRawInsert i π P).val (gramOrderedFreshSlotEquiv i π (.inr z))=
      gramOrderedFreshSlotEquiv i π (.inr (gramOneLoopRawPairing.val z)):=by
  simp only [gramOrderedFreshRawInsert,gramRawPairingReindex_apply,gramSlotReindex_symm,
    Equiv.symm_symm,gramOrderedFreshSlotEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,
    Sum.map_inr,Equiv.refl_apply,Equiv.symm_apply_apply]
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    ((gramFreshInsert n π (gramRawPairingReindex P (finCycle (gramOrderedFreshOldStart i)))).val
      (gramFreshNewSlot n π z))=_
  rw [gramFreshInsert_new]
  rfl

theorem gramOrderedFreshSlotEquiv_old_outgoing (i j : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramOrderedFreshSlotEquiv i π (.inl (gramOutgoingSlot j u))=
      gramOutgoingSlot (gramOrderedFreshRetainedEdge i j) u:=by
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    (gramFreshOldSlot n π ((gramSlotReindex (finCycle (gramOrderedFreshOldStart i))).symm
      (gramOutgoingSlot j u)))=_
  rw [←gramSlotReindex_symm,gramSlotReindex_outgoing,gramFreshOldSlot_outgoing,gramSlotReindex_outgoing]
  rfl

theorem gramOrderedFreshSlotEquiv_old_incoming_split (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramOrderedFreshSlotEquiv i π (.inl (gramIncomingSlot i u))=
      gramIncomingSlot (gramOrderedFreshPosition i) (π u):=by
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    (gramFreshOldSlot n π ((gramSlotReindex (finCycle (gramOrderedFreshOldStart i))).symm
      (gramIncomingSlot i u)))=_
  rw [←gramSlotReindex_symm,gramSlotReindex_incoming]
  have hi : (finCycle (gramOrderedFreshOldStart i)).symm i=Fin.last n:=by
    apply (finCycle (gramOrderedFreshOldStart i)).injective
    rw [Equiv.apply_symm_apply,gramOrderedFreshOldStart_last]
  rw [hi,gramFreshOldSlot_incoming_last,gramSlotReindex_incoming,gramOrderedFreshParentStart_last]

theorem gramOrderedFreshSlotEquiv_old_incoming_other (i j : Fin (n+1)) (hji : j≠i)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramOrderedFreshSlotEquiv i π (.inl (gramIncomingSlot j u))=
      gramIncomingSlot (gramOrderedFreshRetainedEdge i j) u:=by
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    (gramFreshOldSlot n π ((gramSlotReindex (finCycle (gramOrderedFreshOldStart i))).symm
      (gramIncomingSlot j u)))=_
  rw [←gramSlotReindex_symm,gramSlotReindex_incoming]
  have hj : (finCycle (gramOrderedFreshOldStart i)).symm j≠Fin.last n:=by
    intro h
    apply hji
    have hh:=congrArg (finCycle (gramOrderedFreshOldStart i)) h
    rw [Equiv.apply_symm_apply,gramOrderedFreshOldStart_last] at hh
    exact hh
  rw [gramFreshOldSlot_incoming_other n π _ hj,gramSlotReindex_incoming]
  rfl

theorem gramOrderedFreshSlotEquiv_new_outgoing (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramOrderedFreshSlotEquiv i π (.inr (gramOutgoingSlot 0 u))=
      gramOutgoingSlot (gramOrderedFreshPosition i) (π u):=by
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    (gramFreshNewSlot n π (gramOutgoingSlot 0 u))=_
  rw [gramFreshNewSlot_outgoing,gramSlotReindex_outgoing,gramOrderedFreshParentStart_last]

theorem gramOrderedFreshSlotEquiv_new_incoming (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramOrderedFreshSlotEquiv i π (.inr (gramIncomingSlot 0 u))=
      gramIncomingSlot (gramOrderedFreshRetainedEdge i i) u:=by
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    (gramFreshNewSlot n π (gramIncomingSlot 0 u))=_
  rw [gramFreshNewSlot_incoming,gramSlotReindex_incoming]
  congr 2
  have hi : (finCycle (gramOrderedFreshOldStart i)).symm i=Fin.last n:=by
    apply (finCycle (gramOrderedFreshOldStart i)).injective
    rw [Equiv.apply_symm_apply,gramOrderedFreshOldStart_last]
  simp only [hi]

theorem gramOrderedFreshRawInsert_configuration (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
    (Q : GramMinimalConfiguration (n+1)) :
    gramOrderedFreshRawInsert i π (gramMinimalConfigurationRaw Q)=
      gramMinimalConfigurationRaw (gramOrderedFreshInsert i π Q):=rfl
end EllipsoidFitting.Graph.CompressedLiftGram

end
