import graph.offdiag.gram.intrinsic.bridge_core
import graph.offdiag.gram.endpoint_slots
import graph.offdiag.gram.one_edge_loop
import graph.offdiag.gram.pairing_fiber_uniqueness

/-!
# Support core

This module collects the following parts, each in its own section:

- `sample_mates`: Actual two-state mates at a sample with two dirty endpoints
- `support_core`: Actual dirty sample endpoints belong to the enriched boundary core
-/

/-! ## `sample_mates` -/

section

/-! # Actual two-state mates at a sample with two dirty endpoints

Only the dirty endpoint fiber is restricted. The sample may also carry
arbitrary hanging clean excursions. Every displayed mate is the original
raw colored mate; no new compatible matching is chosen.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramDirtyEndpointPortMap {k : ℕ} {p : GramWickPattern k}
    (W : GramPatternPairing p) (a : GramSampleEndpoint k) (u : Fin 2) : Fin 2 :=
  gramSlotPort (W.val.val (gramEndpointSlot a u))

theorem gram_same_endpoint_mate_impossible {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (a : GramSampleEndpoint k) (u : Fin 2) :
    gramSlotEndpoint (W.val.val (gramEndpointSlot a u))≠a := by
  intro ha
  have hm : W.val.val (gramEndpointSlot a u)=
      gramEndpointSlot a (gramDirtyEndpointPortMap W a u) := by
    have hh := gramEndpointSlot_eta (W.val.val (gramEndpointSlot a u))
    rw [ha] at hh
    exact hh.symm
  have hc := congrArg Prod.snd (W.property (gramEndpointSlot a u))
  change Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val (gramEndpointSlot a u)).1)=
    Quotient.mk p.coordinate (gramFactorCoordinate (gramEndpointSlot a u).1) at hc
  rw [hm,gramEndpointSlot_coordinate,gramEndpointSlot_coordinate] at hc
  have he := gramCoordinateClass_port_injective p a.1 hc
  have hraw : W.val.val (gramEndpointSlot a u)=gramEndpointSlot a u := by rw [hm,he]
  exact W.val.property.2 (gramEndpointSlot a u) (congrArg Sigma.fst hraw)

/-- The two actual dirty endpoint occurrences can have the same edge
position (the two ends of an original loop). Their endpoint tags stay
distinct, and the original mate must cross to the other occurrence. -/
theorem gram_dirty_endpoint_mate {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (a b : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicDirtyOriginalEdges p) (hS : gramSampleEndpointClass p a=S)
    (hcover : ∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
      gramSampleEndpointClass p c=S → c=a ∨ c=b) (u : Fin 2) :
    W.val.val (gramEndpointSlot a u)=
      gramEndpointSlot b (gramDirtyEndpointPortMap W a u) := by
  let y := W.val.val (gramEndpointSlot a u)
  have hdy : y.1.1∈gramIntrinsicDirtyOriginalEdges p := by
    apply (gramIntrinsicDirtyOriginalSlots_mate_mem_iff p W (gramEndpointSlot a u)).mpr
    simpa only [gramEndpointSlot_edge] using ha
  have hsy : gramSampleEndpointClass p (gramSlotEndpoint y)=S := by
    rw [gramSlotEndpoint_sample_class]
    have hs := congrArg Prod.fst (W.property (gramEndpointSlot a u))
    change Quotient.mk p.sample (gramFactorSample y.1)=
      Quotient.mk p.sample (gramFactorSample (gramEndpointSlot a u).1) at hs
    rw [gramEndpointSlot_sample_class] at hs
    exact hs.trans hS
  have hy : gramSlotEndpoint y=b := by
    rcases hcover (gramSlotEndpoint y) hdy hsy with hh|hh
    · exact False.elim (gram_same_endpoint_mate_impossible p W a u hh)
    · exact hh
  have hh := gramEndpointSlot_eta y
  rw [hy] at hh
  exact hh.symm

theorem gramDirtyEndpointPortMap_injective {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (a b : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicDirtyOriginalEdges p) (hS : gramSampleEndpointClass p a=S)
    (hcover : ∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
      gramSampleEndpointClass p c=S → c=a ∨ c=b) :
    Function.Injective (gramDirtyEndpointPortMap W a) := by
  intro u v h
  have hm : W.val.val (gramEndpointSlot a u)=W.val.val (gramEndpointSlot a v) := by
    rw [gram_dirty_endpoint_mate p W S a b ha hS hcover u,
      gram_dirty_endpoint_mate p W S a b ha hS hcover v,h]
  have he := W.val.val.injective hm
  simpa only [gramEndpointSlot_port] using congrArg gramSlotPort he

noncomputable def gramDirtyEndpointPortEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (a b : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicDirtyOriginalEdges p) (hS : gramSampleEndpointClass p a=S)
    (hcover : ∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
      gramSampleEndpointClass p c=S → c=a ∨ c=b) : Equiv.Perm (Fin 2) :=
  Equiv.ofBijective (gramDirtyEndpointPortMap W a)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨gramDirtyEndpointPortMap_injective p W S a b ha hS hcover,rfl⟩)

theorem gram_dirty_endpoint_reverse_mate {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (a b : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicDirtyOriginalEdges p) (hS : gramSampleEndpointClass p a=S)
    (hcover : ∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
      gramSampleEndpointClass p c=S → c=a ∨ c=b) (v : Fin 2) :
    W.val.val (gramEndpointSlot b v)=
      gramEndpointSlot a ((gramDirtyEndpointPortEquiv p W S a b ha hS hcover).symm v) := by
  let E := gramDirtyEndpointPortEquiv p W S a b ha hS hcover
  have hh := gram_dirty_endpoint_mate p W S a b ha hS hcover (E.symm v)
  change W.val.val (gramEndpointSlot a (E.symm v))=gramEndpointSlot b (E (E.symm v)) at hh
  rw [E.apply_symm_apply] at hh
  rw [←hh]
  exact W.val.property.1 (gramEndpointSlot a (E.symm v))

theorem gram_dirty_endpoint_coordinate_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (a b : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicDirtyOriginalEdges p) (hS : gramSampleEndpointClass p a=S)
    (hcover : ∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
      gramSampleEndpointClass p c=S → c=a ∨ c=b) (u : Fin 2) :
    Quotient.mk p.coordinate (b.1,gramDirtyEndpointPortEquiv p W S a b ha hS hcover u)=
      Quotient.mk p.coordinate (a.1,u) := by
  have hc := congrArg Prod.snd (W.property (gramEndpointSlot a u))
  change Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val (gramEndpointSlot a u)).1)=
    Quotient.mk p.coordinate (gramFactorCoordinate (gramEndpointSlot a u).1) at hc
  rw [gram_dirty_endpoint_mate p W S a b ha hS hcover u,
    gramEndpointSlot_coordinate,gramEndpointSlot_coordinate] at hc
  exact hc

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `support_core` -/

section

/-! # Actual dirty sample endpoints belong to the enriched boundary core

The argument uses the original even coordinate support, the literal dirty
singleton block, and the actual retained-tree cut. At most one original
support edge can cross a boundary-free cut. The original discovery forest
kernel then excludes every support endpoint from that component. Collapsed
dirty loop blocks remain explicit decorations; their sample endpoints are
included without assigning those simple leaf blocks false even degree.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance dirtyCoreQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance dirtyCoreEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end
