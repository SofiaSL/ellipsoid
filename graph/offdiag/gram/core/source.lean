import graph.offdiag.gram.intrinsic.segment_pivot_geometry
import graph.offdiag.gram.bare.cycle_family_weight
import graph.offdiag.gram.original.singleton_erasure
import graph.offdiag.gram.closed.interval
import graph.offdiag.gram.pure.core

/-!
# Source

This module collects the following parts, each in its own section:

- `source_normalization_code`: Literal rooted reconstruction records for core normalization
- `source_terminal_embedding`: Original terminal-source embeddings of reconstruction histories
- `source_unrooted_boundary`: A positive actual deficit supplies a genuine erasure boundary
-/

/-! ## `source_normalization_code` -/

section

/-! # Literal rooted reconstruction records for core normalization

A leaf is an actual bare-cycle orientation array. An internal record
stores a removed original interval word, or a genuine singleton chart
and its port permutation. The parent matching is never stored. Each
constructor has a strictly shorter child, so these are terminating
histories, not arbitrary cyclic rewrite sequences. No independent-family
or sharp-cardinality claim is made for the history space.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- Literal original source-edge retention after an arbitrary cyclic
singleton erasure. Its endpoint side remains outgoing. -/
def gramOriginalSingletonRetainedEdge {k : ℕ} (hk : 2≤ k) (i : Fin k) : Fin (k-1) ↪ Fin k := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      exact ⟨fun j => gramSingletonRotation i j.castSucc,
        fun a b h => Fin.castSucc_injective (n+1) ((gramSingletonRotation i).injective h)⟩

inductive GramCoreSourceNormalizationCode : ℕ → Type
  | bare (ell : ℕ) (hell : 2≤ ell) (π : Fin ell → Equiv.Perm (Fin 2))
      (root : Fin (ell+ell)) : GramCoreSourceNormalizationCode (ell+ell)
  | leading {k n : ℕ} (hk : 0< k) (start : Fin k) (bound : n≤ k)
      (positive : 0< n) (remainder : 0< k-n) (localWord : GramRawPairing n)
      (child : GramCoreSourceNormalizationCode (k-n)) : GramCoreSourceNormalizationCode k
  | unit {k n : ℕ} (hk : 0< k) (start : Fin k) (bound : n≤ k)
      (exteriorLength : 2≤ k-n) (localWord : GramRawPairing n) (position : Fin (k-n))
      (π : Equiv.Perm (Fin 2)) (child : GramCoreSourceNormalizationCode (k-n-1)) :
      GramCoreSourceNormalizationCode k
  | singleton {k : ℕ} (hk : 2≤ k) (position : Fin k) (π : Equiv.Perm (Fin 2))
      (child : GramCoreSourceNormalizationCode (k-1)) : GramCoreSourceNormalizationCode k

noncomputable def GramCoreSourceNormalizationCode.decodeRaw :
    {k : ℕ} → GramCoreSourceNormalizationCode k → GramRawPairing k
  | _,.bare ell _ π _ => gramBareCycleRawPairing ell π
  | _,.leading hk a hn _ _ P child => gramClosedIntervalGlue hk a hn P child.decodeRaw
  | _,.unit hk a hn hq P i π child => gramClosedIntervalGlue hk a hn P
      (gramOriginalSingletonReinsert hq i π child.decodeRaw)
  | _,.singleton hk i π child => gramOriginalSingletonReinsert hk i π child.decodeRaw

def GramCoreSourceNormalizationCode.decodeRoot :
    {k : ℕ} → GramCoreSourceNormalizationCode k → Fin k
  | _,.bare _ _ _ i => i
  | _,@GramCoreSourceNormalizationCode.leading k n hk a _ _ _ _ child =>
      gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) child.decodeRoot
  | _,@GramCoreSourceNormalizationCode.unit k n hk a _ hq _ i _ child =>
      gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
        (gramOriginalSingletonRetainedEdge hq i child.decodeRoot)
  | _,.singleton hk i _ child => gramOriginalSingletonRetainedEdge hk i child.decodeRoot

noncomputable def GramCoreSourceNormalizationCode.decode {k : ℕ}
    (R : GramCoreSourceNormalizationCode k) : GramRawPairing k × Fin k :=
  (R.decodeRaw,R.decodeRoot)

noncomputable def gramBareCoreSourceNormalizationCode (ell : ℕ) (hell : 2≤ ell)
    (C : GramBareCycleConfiguration ell) (i : Fin (ell+ell)) :
    GramCoreSourceNormalizationCode (ell+ell) :=
  .bare ell hell (gramBareCycleOrientationCode ell hell C) i

/-- The actual bare family supplies the terminal roundtrip, including
its original colored mate and chosen outgoing root index. -/
theorem gramBareCoreSourceNormalizationCode_decode (ell : ℕ) (hell : 2≤ ell)
    (C : GramBareCycleConfiguration ell) (i : Fin (ell+ell)) :
    (gramBareCoreSourceNormalizationCode ell hell C i).decode=
      (gramMinimalConfigurationRaw C.val,i) := by
  apply Prod.ext
  · have h := congrArg (fun D : GramBareCycleConfiguration ell => gramMinimalConfigurationRaw D.val)
      (gramBareCycleConfiguration_reconstruct ell hell C)
    exact h
  · rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_terminal_embedding` -/

section

/-! # Original terminal-source embeddings of reconstruction histories

The composed embedding uses only the actual outgoing retained-edge maps
of the recorded operations. Changing the terminal root does not alter any
raw mate. This is independent of a global normalization algorithm or a
claim that arbitrary histories give independent sharp fibers.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

def GramCoreSourceNormalizationCode.baseEll : {k : ℕ} → GramCoreSourceNormalizationCode k → ℕ
  | _,.bare ell _ _ _ => ell
  | _,.leading _ _ _ _ _ _ child => child.baseEll
  | _,.unit _ _ _ _ _ _ _ child => child.baseEll
  | _,.singleton _ _ _ child => child.baseEll

theorem GramCoreSourceNormalizationCode.baseEll_ge_two {k : ℕ}
    (R : GramCoreSourceNormalizationCode k) : 2≤ R.baseEll := by
  induction R <;> simp_all only [GramCoreSourceNormalizationCode.baseEll]

def GramCoreSourceNormalizationCode.terminalSourceEmbedding :
    {k : ℕ} → (R : GramCoreSourceNormalizationCode k) → Fin (R.baseEll+R.baseEll) ↪ Fin k
  | _,.bare _ _ _ _ => Function.Embedding.refl _
  | _,@GramCoreSourceNormalizationCode.leading k n hk a _ _ _ _ child =>
      child.terminalSourceEmbedding.trans
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))
  | _,@GramCoreSourceNormalizationCode.unit k n hk a _ hq _ i _ child =>
      (child.terminalSourceEmbedding.trans (gramOriginalSingletonRetainedEdge hq i)).trans
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))
  | _,.singleton hk i _ child =>
      child.terminalSourceEmbedding.trans (gramOriginalSingletonRetainedEdge hk i)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_unrooted_boundary` -/

section

/-! # A positive actual deficit supplies a genuine erasure boundary

The initial invariant needs no preselected outgoing source port. For a
positive original length, attachment-free positive deficit forces a core
vertex by the exact incidence ledger. A path in the original connected
network then gives one of the two actual bipartite erasure boundaries.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance unrootedBoundaryQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable local instance unrootedBoundaryEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

theorem gramIntrinsicCore_nonempty_of_positive_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0< k)
    (hA : gramIntrinsicCoreAttachments p=∅) (hδ : 0< gramDimensionDeficit p) :
    Nonempty (GramIntrinsicCoreVertex p) := by
  classical
  by_contra hn
  have hnone (v : GramIntrinsicDamagedVertex p) : ¬GramIntrinsicBridgeCore p v :=
    fun hv => hn ⟨⟨v,hv⟩⟩
  have hacyc : (gramIntrinsicDamagedGraph p).IsAcyclic := by
    apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
    intro u v huv
    by_contra hbr
    exact hnone u (gramIntrinsic_nonbridge_end_mem_core p u v huv hbr)
  have ht : (gramIntrinsicDamagedGraph p).IsTree :=
    ⟨gramIntrinsicDamagedGraph_connected p hk,hacyc⟩
  have hcard : (gramIntrinsicDamagedGraph p).edgeFinset.card+1=
      Nat.card (GramIntrinsicDamagedVertex p) := by
    simpa only [←Nat.card_eq_fintype_card] using ht.card_edgeFinset
  have hedge : (gramIntrinsicDamagedGraph p).edgeFinset.card=
      Nat.card (GramIntrinsicDamagedIncidence p) := by
    rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card]
    exact (Nat.card_congr (gramIntrinsicDamagedIncidenceEdgeEquiv p)).symm
  have hdirty := gramPureCore_dirty_original_edges_eq_empty p W hcoord hk hA
  have hloops : gramIntrinsicDirtyLoopEdges p=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e _
    have hz : (gramIntrinsicDirtyOriginalEdges p).card=0 := by
      simpa only [Finset.card_empty] using congrArg Finset.card hdirty
    have hp : 0<(gramIntrinsicDirtyOriginalEdges p).card :=
      Finset.card_pos.mpr ⟨e.val,e.property⟩
    omega
  have hcoords := gramPureCore_dirty_coordinate_classes_eq_empty p W hcoord hk hA
  have hledger := gramIntrinsicDamaged_loop_ledger p W
  rw [hloops,hcoords] at hledger
  simp only [Finset.card_empty] at hledger
  rw [hedge] at hcard
  omega

private theorem unrooted_walk_crosses_predicate {V : Type*} {G : SimpleGraph V}
    (F : V→ Prop) {u v : V} (w : G.Walk u v) (hu : F u) (hv : ¬F v) :
    ∃ x y,F x ∧ ¬F y ∧ G.Adj x y := by
  revert hu hv
  induction w with
  | nil => intro hu hv;exact False.elim (hv hu)
  | @cons x y z hxy w ih =>
    intro hu hv
    by_cases hy : F y
    · exact ih hy hv
    · exact ⟨x,y,hu,hy,hxy⟩

theorem gramIntrinsicCore_erasure_boundary_cases {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (v0 : GramIntrinsicCoreVertex p)
    (hfull : ¬∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    (∃ (a : Fin k) (b : GramIntrinsicDamagedBlock p),
      (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr b) ∧
        GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)) ∧
          ¬GramIntrinsicBridgeCore p (.inr b)) ∨
    (∃ (b : GramIntrinsicDamagedBlock p) (a : Fin k),
      (gramIntrinsicDamagedGraph p).Adj (.inr b) (.inl (Quotient.mk p.sample a)) ∧
        GramIntrinsicBridgeCore p (.inr b) ∧
          ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a))) := by
  classical
  obtain ⟨v,hv⟩ := not_forall.mp hfull
  obtain ⟨w,_⟩ := (gramIntrinsicDamagedGraph_connected p hk).exists_isPath v0.val v
  obtain ⟨u,v,hu,hv,huv⟩ :=
    unrooted_walk_crosses_predicate (GramIntrinsicBridgeCore p) w v0.property hv
  cases u with
  | inl S =>
    cases v with
    | inl T => contradiction
    | inr b =>
      obtain ⟨a,rfl⟩ := Quotient.exists_rep S
      exact Or.inl ⟨a,b,huv,hu,hv⟩
  | inr b =>
    cases v with
    | inl S =>
      obtain ⟨a,rfl⟩ := Quotient.exists_rep S
      exact Or.inr ⟨b,a,huv,hu,hv⟩
    | inr c => contradiction

end EllipsoidFitting.Graph.CompressedLiftGram

end
