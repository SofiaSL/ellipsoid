import graph.offdiag.gram.clean.block_restriction
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import graph.offdiag.gram.singleton_sample_mates

/-!
# Endpoint slots

This module collects the following parts, each in its own section:

- `damaged_incidence`: The actual positive-deficit Gram incidence network has few cycles
- `damaged_spanning_tree`: Actual incidence pruning with bounded original attachment ports
- `endpoint_slots`: Literal endpoint and coordinate-port coordinates for Gaussian slots
-/

/-! ## `damaged_incidence` -/

section

/-! # The actual positive-deficit Gram incidence network has few cycles

Keep every genuine clean twin-support block. Every remaining original edge
is a separate dirty block. This literal edge partition still follows the
original cyclic sample chronology. Its connected incidence graph has edge
excess at most the number of dirty non-tree anchors, hence at most 2 delta.
The possibly long dirty supports are not asserted to have small cardinal.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance damagedQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `damaged_spanning_tree` -/

section

/-! # Actual incidence pruning with bounded original attachment ports

Choose a spanning tree of the genuine damaged incidence network. At most
2 delta original incidences are removed. Each incidence has at most two
literal sample-endpoint ports in its original block, so the entire cut is
located by at most 4 delta original endpoint ports. Clean twin-support
blocks and their actual coordinate identities remain explicit throughout.
This is graph pruning; no repaired cyclic trace or noncrossing partition
is asserted without a later original-position surgery.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance damagedTreeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance damagedTreeEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

abbrev GramSampleEndpoint (k : ℕ) := Fin k×Fin 2

noncomputable def gramSampleEndpointClass {k : ℕ} (p : GramWickPattern k)
    (a : GramSampleEndpoint k) : Quotient p.sample :=
  if a.2=0 then Quotient.mk p.sample a.1 else Quotient.mk p.sample (nextIndex a.1)

/-- An incidence fiber counts the original source and target endpoints,
including the two distinct endpoints of an original loop. -/
theorem gramSampleEndpointFiber_card {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (S : Quotient p.sample) :
    (Finset.univ.filter (fun a : GramSampleEndpoint k =>
      a.1∈F ∧ gramSampleEndpointClass p a=S)).card=gramSampleDegree p F S := by
  classical
  rw [Finset.card_filter,Fintype.sum_prod_type]
  unfold gramSampleDegree
  apply Finset.sum_congr rfl
  intro e _
  conv_lhs => simp only [Fin.sum_univ_two]
  by_cases he : e∈F
  · simp [gramSampleEndpointClass,he]
  · simp [he]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `endpoint_slots` -/

section

/-! # Literal endpoint and coordinate-port coordinates for Gaussian slots -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

def gramEndpointSlot {k : ℕ} (a : GramSampleEndpoint k) (u : Fin 2) : GramWickSlot k :=
  if a.2=0 then gramOutgoingSlot a.1 u else gramIncomingSlot a.1 u

def gramSlotEndpoint {k : ℕ} (x : GramWickSlot k) : GramSampleEndpoint k :=
  (x.1.1,if x.1.2.val<2 then 0 else 1)

def gramSlotPort {k : ℕ} (x : GramWickSlot k) : Fin 2 := (gramFactorCoordinate x.1).2

@[simp] theorem gramEndpointSlot_endpoint {k : ℕ} (a : GramSampleEndpoint k) (u : Fin 2) :
    gramSlotEndpoint (gramEndpointSlot a u)=a := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

@[simp] theorem gramEndpointSlot_port {k : ℕ} (a : GramSampleEndpoint k) (u : Fin 2) :
    gramSlotPort (gramEndpointSlot a u)=u := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

@[simp] theorem gramEndpointSlot_coordinate {k : ℕ} (a : GramSampleEndpoint k) (u : Fin 2) :
    gramFactorCoordinate (gramEndpointSlot a u).1=(a.1,u) := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

@[simp] theorem gramEndpointSlot_edge {k : ℕ} (a : GramSampleEndpoint k) (u : Fin 2) :
    (gramEndpointSlot a u).1.1=a.1 := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

@[simp] theorem gramEndpointSlot_sample_class {k : ℕ} (p : GramWickPattern k)
    (a : GramSampleEndpoint k) (u : Fin 2) :
    Quotient.mk p.sample (gramFactorSample (gramEndpointSlot a u).1)=
      gramSampleEndpointClass p a := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

@[simp] theorem gramEndpointSlot_eta {k : ℕ} (x : GramWickSlot k) :
    gramEndpointSlot (gramSlotEndpoint x) (gramSlotPort x)=x := by
  rcases x with ⟨⟨e,u⟩,r⟩
  have hr : r=0 := Subsingleton.elim _ _
  subst r
  fin_cases u <;> rfl

def gramEndpointSlotEquiv (k : ℕ) : GramSampleEndpoint k × Fin 2 ≃ GramWickSlot k where
  toFun x := gramEndpointSlot x.1 x.2
  invFun x := (gramSlotEndpoint x,gramSlotPort x)
  left_inv x := Prod.ext (gramEndpointSlot_endpoint x.1 x.2) (gramEndpointSlot_port x.1 x.2)
  right_inv x := gramEndpointSlot_eta x

@[simp] theorem gramSlotEndpoint_sample_class {k : ℕ} (p : GramWickPattern k)
    (x : GramWickSlot k) :
    gramSampleEndpointClass p (gramSlotEndpoint x)=Quotient.mk p.sample (gramFactorSample x.1) := by
  rw [←gramEndpointSlot_sample_class p (gramSlotEndpoint x) (gramSlotPort x),gramEndpointSlot_eta]

end EllipsoidFitting.Graph.CompressedLiftGram

end
