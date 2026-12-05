import graph.offdiag.gram.intrinsic.zero_deficit_tree
import graph.coefficient_contraction
import graph.offdiag.gram.mate.endpoint_pair_kernel
import graph.offdiag.gram.core.path_finite_weight
import graph.offdiag.gram.finite.leading

/-!
# Endpoint pair weight

This module collects the following parts, each in its own section:

- `closed_edge_support`: Actual mate-closed edge sets retain whole generated coordinate blocks
- `closed_incidence`: The literal incidence subgraph of a mate-closed original edge set. Whole generated blocks remain on one side. Chronological edges give actual paths in that side, and the two sides of a leading word ca
-/

/-! ## `closed_edge_support` -/

section

/-! # Actual mate-closed edge sets retain whole generated coordinate blocks

A whole-edge original-slot closure test propagates along every literal
coordinate mate generator. Consequently a true generated coordinate class
and any intrinsic twin block cannot be cut by such an edge set. This is
one exact geometry ingredient for canonical leading interval parsing.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite

def GramEdgeMateClosed {t : ℕ} (P : GramRawPairing t) (F : Finset (Fin t)) : Prop :=
  ∀z : GramWickSlot t,z.1.1 ∈ F → (P.val z).1.1 ∈ F

theorem gramEdgeMateClosed_complement {t : ℕ} (P : GramRawPairing t) (F : Finset (Fin t))
    (hF : GramEdgeMateClosed P F) : GramEdgeMateClosed P (Finset.univ \ F) := by
  intro z hz
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and] at hz ⊢
  intro hm
  have h:=hF (P.val z) hm
  rw [P.property.1] at h
  exact hz h

theorem gramCoordinateSetoid_le_edgeMembership {t : ℕ} (P : GramRawPairing t) (F : Finset (Fin t))
    (hF : GramEdgeMateClosed P F) : gramCoordinateSetoid P ≤ Setoid.ker (fun a : GramCoordinateOccurrence t=>a.1 ∈ F) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z =>
    change ((P.val z).1.1 ∈ F)=(z.1.1 ∈ F)
    apply propext
    constructor
    · intro hm
      have hh:=hF (P.val z) hm
      rw [P.property.1] at hh
      exact hh
    · exact hF z

theorem gramCoordinate_edgeMembership_iff_of_generated {t : ℕ} (p : GramWickPattern t)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (F : Finset (Fin t)) (hF : GramEdgeMateClosed W.val F)
    (a b : GramCoordinateOccurrence t) (hab : p.coordinate.r a b) : a.1 ∈ F ↔ b.1 ∈ F := by
  have h : (gramCoordinateSetoid W.val).r a b:=by rw [hcoord];exact hab
  exact Iff.of_eq (gramCoordinateSetoid_le_edgeMembership W.val F hF h)

theorem gramCoordinate_support_subset_of_mateClosed {t : ℕ} (p : GramWickPattern t)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (F : Finset (Fin t)) (hF : GramEdgeMateClosed W.val F)
    (C : Quotient p.coordinate) (e : Fin t) (he : e ∈ F) (heC : e ∈ coordinateEdgeSupport p C) :
    coordinateEdgeSupport p C ⊆ F := by
  obtain ⟨u,hu⟩:=(mem_coordinateEdgeSupport_iff_exists p C e).mp heC
  intro f hf
  obtain ⟨v,hv⟩:=(mem_coordinateEdgeSupport_iff_exists p C f).mp hf
  have hrel : p.coordinate.r (f,v) (e,u):=Quotient.exact (hv.trans hu.symm)
  exact (gramCoordinate_edgeMembership_iff_of_generated p W hcoord F hF (f,v) (e,u) hrel).mpr he

theorem gramIntrinsicBlock_subset_of_mateClosed {t : ℕ} (p : GramWickPattern t)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (F : Finset (Fin t)) (hF : GramEdgeMateClosed W.val F)
    (B : GramIntrinsicCleanBlocks p) (e : Fin t) (he : e ∈ F)
    (heB : e ∈ gramIntrinsicCleanBlockEdges p B) : gramIntrinsicCleanBlockEdges p B ⊆ F :=
  gramCoordinate_support_subset_of_mateClosed p W hcoord F hF (gramIntrinsicCleanBlockClass p B) e he heB

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `closed_incidence` -/

section

/-! The literal incidence subgraph of a mate-closed original edge set.
Whole generated blocks remain on one side. Chronological edges give
actual paths in that side, and the two sides of a leading word cannot
connect two distinct sample classes. -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramMateClosedIncidenceGraph {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) : SimpleGraph (GramIntrinsicDamagedVertex p) where
  Adj u v := (gramIntrinsicDamagedGraph p).Adj u v ∧ match u,v with
    | .inl _,.inr b => gramIntrinsicDamagedBlockEdges p b ⊆ F
    | .inr b,.inl _ => gramIntrinsicDamagedBlockEdges p b ⊆ F
    | _,_ => False
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm,?_⟩
    cases u <;> cases v <;> exact h.2⟩
  loopless := ⟨by
    intro u h
    exact (gramIntrinsicDamagedGraph p).loopless.irrefl u h.1⟩

theorem gramMateClosedIncidenceGraph_le {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) : gramMateClosedIncidenceGraph p F ≤ gramIntrinsicDamagedGraph p :=
  fun _ _ h => h.1

theorem gramIntrinsicDamagedBlock_subset_of_mateClosed {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (F : Finset (Fin k)) (hF : GramEdgeMateClosed W.val F)
    (b : GramIntrinsicDamagedBlock p) (e : Fin k) (he : e ∈ F)
    (heb : e ∈ gramIntrinsicDamagedBlockEdges p b) :
    gramIntrinsicDamagedBlockEdges p b ⊆ F := by
  rcases b with B|B
  · exact gramIntrinsicBlock_subset_of_mateClosed p W hcoord F hF B e he heb
  · have heq : e=B.val := Finset.mem_singleton.mp heb
    intro f hf
    have hfq : f=B.val := Finset.mem_singleton.mp hf
    exact hfq.trans heq.symm ▸ he

theorem gramMateClosedIncidenceGraph_complement_disjoint {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (u v : GramIntrinsicDamagedVertex p)
    (h : (gramMateClosedIncidenceGraph p F).Adj u v)
    (h' : (gramMateClosedIncidenceGraph p (Finset.univ\F)).Adj u v) : False := by
  have hb : ∀ b : GramIntrinsicDamagedBlock p,
      gramIntrinsicDamagedBlockEdges p b ⊆ F →
      gramIntrinsicDamagedBlockEdges p b ⊆ Finset.univ\F → False := by
    intro b h₁ h₂
    have hn : (gramIntrinsicDamagedBlockEdges p b).Nonempty := by
      rcases b with B|B
      · exact gramIntrinsicCleanBlockEdges_nonempty p B
      · exact Finset.singleton_nonempty _
    obtain ⟨e,he⟩ := hn
    exact (Finset.mem_sdiff.mp (h₂ he)).2 (h₁ he)
  rcases u with S|b <;> rcases v with T|c
  · exact h.1
  · exact hb c h.2 h'.2
  · exact hb b h.2 h'.2
  · exact h.1

theorem gramMateClosedIncidenceGraph_edge_reachable {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (F : Finset (Fin k)) (hF : GramEdgeMateClosed W.val F)
    (e : Fin k) (he : e ∈ F) :
    (gramMateClosedIncidenceGraph p F).Reachable (.inl (Quotient.mk p.sample e))
      (.inl (Quotient.mk p.sample (nextIndex e))) := by
  let b := gramIntrinsicDamagedBlockOfEdge p e
  have heb : e ∈ gramIntrinsicDamagedBlockEdges p b := gramIntrinsicDamagedBlockOfEdge_mem p e
  have hsub := gramIntrinsicDamagedBlock_subset_of_mateClosed p W hcoord F hF b e he heb
  have hs : Quotient.mk p.sample e ∈ gramIntrinsicDamagedBlockSamples p b :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e heb)
  have ht : Quotient.mk p.sample (nextIndex e) ∈ gramIntrinsicDamagedBlockSamples p b :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ e heb)
  exact (show (gramMateClosedIncidenceGraph p F).Adj
      (.inl (Quotient.mk p.sample e)) (.inr b) from ⟨hs,hsub⟩).reachable.trans
    (show (gramMateClosedIncidenceGraph p F).Adj
      (.inr b) (.inl (Quotient.mk p.sample (nextIndex e))) from ⟨ht,hsub⟩).reachable

theorem gramMateClosedIncidenceGraph_arc_reachable {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (F : Finset (Fin k)) (hF : GramEdgeMateClosed W.val F) (a : Fin k) (n : ℕ)
    (ha : ∀ j < n,(nextIndex^[j]) a ∈ F) :
    (gramMateClosedIncidenceGraph p F).Reachable (.inl (Quotient.mk p.sample a))
      (.inl (Quotient.mk p.sample ((nextIndex^[n]) a))) := by
  suffices ∀ n : ℕ,(∀ j < n,(nextIndex^[j]) a ∈ F) →
      (gramMateClosedIncidenceGraph p F).Reachable (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample ((nextIndex^[n]) a))) by exact this n ha
  intro n
  induction n with
  | zero => intro _;exact .refl _
  | succ n ih =>
    intro h
    have hprev := ih (fun j hj => h j (by omega))
    have hlast := gramMateClosedIncidenceGraph_edge_reachable p W hcoord F hF
      ((nextIndex^[n]) a) (h n (by omega))
    simpa only [Function.iterate_succ_apply'] using hprev.trans hlast

theorem gramLeadingMateClosed_two_sided_endpoints_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hδ : gramDimensionDeficit p=0)
    (F : Finset (Fin k)) (x y : Quotient p.sample)
    (h : (gramMateClosedIncidenceGraph p F).Reachable (.inl x) (.inl y))
    (h' : (gramMateClosedIncidenceGraph p (Finset.univ\F)).Reachable (.inl x) (.inl y)) : x=y := by
  have ht := gramIntrinsicDamagedGraph_isTree_of_zero_deficit p W hk hδ
  exact Sum.inl.inj (ht.isAcyclic.eq_of_reachable_edge_disjoint
    (gramMateClosedIncidenceGraph_le p F) (gramMateClosedIncidenceGraph_le p (Finset.univ\F))
    (gramMateClosedIncidenceGraph_complement_disjoint p F) h h')

end EllipsoidFitting.Graph.CompressedLiftGram

end
