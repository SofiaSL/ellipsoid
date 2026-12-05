import graph.offdiag.gram.intrinsic.far_interval_edges
import graph.offdiag.gram.intrinsic.local
import graph.offdiag.gram.intrinsic.far
import graph.offdiag.gram.intrinsic.core
import Mathlib.Order.Setoid.Basic

/-!
# Bridge

This module collects the following parts, each in its own section:

- `bridge_trace_interval`: Literal sample-side bridge excursions without a core-root assumption
- `bridge_interval_edges`: The whole-edge interval of any genuine sample-side bridge
- `bridge_closed_interval`: Genuine closed original words at clean sample-side bridges
- `bridge_far_support`: Genuine bridge branches away from the global protected core
- `bridge_far_tree`: A sample-rooted intrinsic far component is an actual finite tree
- `bridge_euler`: Exact Euler identity for an actual clean sample-side bridge branch
- `bridge_local_sample_quotient`: Exact original sample quotient of a genuine bridge-side local word
-/

/-! ## `bridge_trace_interval` -/

section

/-! # Literal sample-side bridge excursions without a core-root assumption

The same original traversal bound applies to any genuine sample-side bridge.
This permits leading branches rooted inside an already removed clean tree
component to be isolated in their true chronological interval.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof OriginalEstimatesProof.CyclicCutCount

/-- A sample-side attachment is one actual interval in the full original
cyclic word. The even and odd formulas retain ALL original sample and block
occurrences and the final range describes exactly the whole far component. -/
theorem exists_gramIntrinsicSampleBridgeFullTraceInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y)) :
    ∃ w : (gramIntrinsicDamagedGraph p).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample a)),
      w.edges=gramIntrinsicChronologicalEndpointTrace p hk a k ∧ w.length=2*k ∧
      (∀ t : ℕ,t ≤ k → w.getVert (2*t)=
        .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t))) ∧
      (∀ t : ℕ,t < k → w.getVert (2*t+1)=
        .inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t))) ∧
      ∃ lo hi : Fin (w.length+1),0 < lo ∧ hi < Fin.last w.length ∧ lo ≤ hi ∧
        ∀ j : Fin (w.length+1),
          GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y
            (w.getVert j.val) ↔ lo ≤ j ∧ j ≤ hi := by
  classical
  let x : GramIntrinsicDamagedVertex p := .inl (Quotient.mk p.sample a)
  obtain ⟨v,hv,hlen,heven,hodd⟩ := exists_gramIntrinsicOriginalTraceWalk p hk a k
  let w := v.copy rfl
    (congrArg (fun i : Fin k => Sum.inl (Quotient.mk p.sample i))
      (gramChronologicalEdgeAt_period hk a))
  have hw : w.edges=gramIntrinsicChronologicalEndpointTrace p hk a k := by
    simpa only [w,SimpleGraph.Walk.edges_copy] using hv
  have hwlen : w.length=2*k := by
    simpa only [w,SimpleGraph.Walk.length_copy] using hlen
  have hweven (t : ℕ) (ht : t ≤ k) : w.getVert (2*t)=
      .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)) := by
    simpa only [w,SimpleGraph.Walk.getVert_copy] using heven t ht
  have hwodd (t : ℕ) (ht : t < k) : w.getVert (2*t+1)=
      .inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t)) := by
    simpa only [w,SimpleGraph.Walk.getVert_copy] using hodd t ht
  have hG : s(x,y)∈(gramIntrinsicDamagedGraph p).edgeSet := hxy
  let cut := (gramIntrinsicDamagedIncidenceEdgeEquiv p).symm ⟨s(x,y),hG⟩
  have hcut := congrArg Subtype.val
    ((gramIntrinsicDamagedIncidenceEdgeEquiv p).apply_symm_apply ⟨s(x,y),hG⟩)
  change s(Sum.inl cut.2.val,Sum.inr cut.1)=s(x,y) at hcut
  have hcount := gramIntrinsicChronologicalEndpointTrace_count_le_two_rotated p W hk a k
    (Nat.le_refl k) cut
  rw [hcut,←hw] at hcount
  have hxnot : ¬((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable y x := by
    intro hu
    exact (SimpleGraph.isBridge_iff.mp hbridge) hu.symm
  have hvisit : (bridgeVisitPositions (gramIntrinsicDamagedGraph p) s(x,y) y w).Nonempty := by
    obtain ⟨b,hb⟩ : ∃ b : GramIntrinsicDamagedBlock p,y=Sum.inr b := by
      cases y with
      | inl S => contradiction
      | inr b => exact ⟨b,rfl⟩
    obtain ⟨i,hi⟩ : (gramIntrinsicDamagedBlockEdges p b).Nonempty := by
      cases b with
      | inl B => exact gramIntrinsicCleanBlockEdges_nonempty p B
      | inr d => exact Finset.singleton_nonempty d.val
    have hbi : gramIntrinsicDamagedBlockOfEdge p i=b :=
      gramIntrinsicDamagedBlock_mem_unique p W i _ b
        (gramIntrinsicDamagedBlockOfEdge_mem p i) hi
    obtain ⟨t,ht⟩ := (gramChronologicalIndexEquiv hk a).surjective i
    have ht' : gramChronologicalEdgeAt hk a t.val=i := ht
    let j : Fin (w.length+1) := ⟨2*t.val+1,by rw [hwlen];omega⟩
    refine ⟨j,(mem_truePositions _ _).mpr ?_⟩
    simp only [walkColorWord,bridgeSide,decide_eq_true_eq]
    have hj : w.getVert j.val=y := by
      change w.getVert (2*t.val+1)=_
      rw [hwodd t.val t.isLt,ht',hbi,←hb]
    rw [hj]
  obtain ⟨lo,hi,hlo,hhi,hset,hrange⟩ := bridgeVisitPositions_single_interval
    (gramIntrinsicDamagedGraph p) s(x,y) y w hxnot hxnot
      (by simpa only [List.count_eq_countP,Bool.beq_eq_decide_eq] using hcount) hvisit
  have hlohi : lo ≤ hi := by
    obtain ⟨j,hj⟩ := hvisit
    rw [hset] at hj
    exact (Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hj).2
  refine ⟨w,hw,hwlen,hweven,hwodd,lo,hi,hlo,hhi,hlohi,?_⟩
  intro j
  exact hrange j

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_interval_edges` -/

section

/-! # The whole-edge interval of any genuine sample-side bridge

This exact chronological cut does not require the sample root to be in the
canonical core. It retains every original whole-block visit on the far side.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem gramSampleBridgeFar_crossing_endpoints {k : ℕ}
    (p : GramWickPattern k) (_hk : 0 < k) (x y : GramIntrinsicDamagedVertex p)
    (_hxy : (gramIntrinsicDamagedGraph p).Adj x y)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(x,y))
    (u v : GramIntrinsicDamagedVertex p) (hu : GramIntrinsicFarComponent p x y u)
    (hv : ¬GramIntrinsicFarComponent p x y v) (huv : (gramIntrinsicDamagedGraph p).Adj u v) :
    u=y ∧ v=x := by
  classical
  have he : s(u,v)=s(x,y) := by
    by_contra hn
    have hadj : ((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Adj u v :=
      SimpleGraph.deleteEdges_adj.mpr ⟨huv,by simpa only [Set.mem_singleton_iff] using hn⟩
    exact hv (hu.trans hadj.reachable)
  rcases Sym2.eq_iff.mp he with ⟨hux,hvy⟩|⟨huy,hvx⟩
  · have hxnot : ¬((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable y x := by
      intro h
      exact (SimpleGraph.isBridge_iff.mp hbridge) h.symm
    exact False.elim (hxnot (hux ▸ hu))
  · exact ⟨huy,hvx⟩

/-- Convert the actual far-visit interval to original whole-edge indices.
All range and closure conclusions are derived from the actual walk. -/
theorem gramSampleBridgeFarInterval_edges {k : ℕ}
    (p : GramWickPattern k) (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y))
    (w : (gramIntrinsicDamagedGraph p).Walk (.inl (Quotient.mk p.sample a))
      (.inl (Quotient.mk p.sample a)))
    (hlen : w.length=2*k)
    (heven : ∀ t : ℕ,t ≤ k → w.getVert (2*t)=
      .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)))
    (hodd : ∀ t : ℕ,t < k → w.getVert (2*t+1)=
      .inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t)))
    (lo hi : Fin (w.length+1)) (hlo : 0 < lo) (hhi : hi < Fin.last w.length)
    (hlohi : lo ≤ hi)
    (hrange : ∀ j : Fin (w.length+1),
      GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y
        (w.getVert j.val) ↔ lo ≤ j ∧ j ≤ hi) :
    ∃ α β : ℕ,α < β ∧ β ≤ k ∧
      p.sample.r (gramChronologicalEdgeAt hk a α) a ∧
      p.sample.r (gramChronologicalEdgeAt hk a β) a ∧
      ∀ t : Fin k,
        GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y
          (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t.val))) ↔
          α ≤ t.val ∧ t.val < β := by
  classical
  let x : GramIntrinsicDamagedVertex p := .inl (Quotient.mk p.sample a)
  have hyblock : ∃ b : GramIntrinsicDamagedBlock p,y=Sum.inr b := by
    have hG := hxy
    cases y with
    | inl S => contradiction
    | inr b => exact ⟨b,rfl⟩
  obtain ⟨b,hyb⟩ := hyblock
  have hloNat : 0 < lo.val := hlo
  have hhiNat : hi.val < w.length := hhi
  let prev : Fin (w.length+1) := ⟨lo.val-1,by omega⟩
  let next : Fin (w.length+1) := ⟨hi.val+1,by omega⟩
  have hLo : GramIntrinsicFarComponent p x y (w.getVert lo.val) :=
    (hrange lo).mpr ⟨le_rfl,hlohi⟩
  have hHi : GramIntrinsicFarComponent p x y (w.getVert hi.val) :=
    (hrange hi).mpr ⟨hlohi,le_rfl⟩
  have hPrev : ¬GramIntrinsicFarComponent p x y (w.getVert prev.val) := by
    intro h
    have hle := (hrange prev).mp h
    change lo.val ≤ lo.val-1 ∧ lo.val-1 ≤ hi.val at hle
    omega
  have hNext : ¬GramIntrinsicFarComponent p x y (w.getVert next.val) := by
    intro h
    have hle := (hrange next).mp h
    change lo.val ≤ hi.val+1 ∧ hi.val+1 ≤ hi.val at hle
    omega
  have hAdjLo : (gramIntrinsicDamagedGraph p).Adj (w.getVert lo.val) (w.getVert prev.val) := by
    have h := w.adj_getVert_succ (i := lo.val-1) (by omega)
    have he : lo.val-1+1=lo.val := by omega
    rw [he] at h
    exact h.symm
  have hAdjHi : (gramIntrinsicDamagedGraph p).Adj (w.getVert hi.val) (w.getVert next.val) :=
    w.adj_getVert_succ hhiNat
  obtain ⟨hloY,hprevX⟩ := gramSampleBridgeFar_crossing_endpoints p hk x y hxy hbridge
    _ _ hLo hPrev hAdjLo
  obtain ⟨hhiY,hnextX⟩ := gramSampleBridgeFar_crossing_endpoints p hk x y hxy hbridge
    _ _ hHi hNext hAdjHi
  have hloOdd : lo.val%2=1 := by
    by_contra hn
    have hmod := Nat.mod_lt lo.val (by decide : 0 < 2)
    have he : lo.val=2*(lo.val/2) := by omega
    have h := heven (lo.val/2) (by omega)
    rw [←he,hloY,hyb] at h
    cases h
  have hhiOdd : hi.val%2=1 := by
    by_contra hn
    have hmod := Nat.mod_lt hi.val (by decide : 0 < 2)
    have he : hi.val=2*(hi.val/2) := by omega
    have h := heven (hi.val/2) (by omega)
    rw [←he,hhiY,hyb] at h
    cases h
  let α := lo.val/2
  let β := hi.val/2+1
  have hαβ : α < β := by dsimp [α,β];omega
  have hβk : β ≤ k := by dsimp [β];omega
  have hstart : w.getVert (2*α)=x := by
    have hp : prev.val=2*α := by dsimp [prev,α];omega
    rw [←hp]
    exact hprevX
  have hend : w.getVert (2*β)=x := by
    have hn : next.val=2*β := by dsimp [next,β];omega
    rw [←hn]
    exact hnextX
  have hstartClass : p.sample.r (gramChronologicalEdgeAt hk a α) a := by
    have h := heven α (by omega)
    rw [hstart] at h
    exact Quotient.exact (Sum.inl.inj h).symm
  have hendClass : p.sample.r (gramChronologicalEdgeAt hk a β) a := by
    have h := heven β hβk
    rw [hend] at h
    exact Quotient.exact (Sum.inl.inj h).symm
  refine ⟨α,β,hαβ,hβk,hstartClass,hendClass,?_⟩
  intro t
  let j : Fin (w.length+1) := ⟨2*t.val+1,by omega⟩
  have h := hrange j
  change GramIntrinsicFarComponent p x y (w.getVert (2*t.val+1)) ↔
    lo.val ≤ 2*t.val+1 ∧ 2*t.val+1 ≤ hi.val at h
  rw [hodd t.val t.isLt] at h
  constructor
  · intro hu
    have hj := h.mp hu
    dsimp [α,β]
    omega
  · intro ht
    apply h.mpr
    dsimp [α,β] at ht
    omega

/-- Genuine sample-containing far components therefore determine a closed
nonempty original cyclic edge interval with exact whole-block membership. -/
theorem exists_gramSampleBridgeWholeEdgeInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y)) :
    ∃ α β : ℕ,α < β ∧ β ≤ k ∧
      p.sample.r (gramChronologicalEdgeAt hk a α) a ∧
      p.sample.r (gramChronologicalEdgeAt hk a β) a ∧
      ∀ t : Fin k,
        GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y
          (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t.val))) ↔
          α ≤ t.val ∧ t.val < β := by
  obtain ⟨w,_,hlen,heven,hodd,lo,hi,hlo,hhi,hlohi,hrange⟩ :=
    exists_gramIntrinsicSampleBridgeFullTraceInterval p W hk a y hxy hbridge
  exact gramSampleBridgeFarInterval_edges p hk a y hxy hbridge w hlen heven hodd
    lo hi hlo hhi hlohi hrange

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_closed_interval` -/

section

/-! # Genuine closed original words at clean sample-side bridges

Chronology uses the genuine bridge alone. Original mate closure follows
from actual intrinsic clean blocks on its far side, without assuming the
root sample belongs to the global canonical core or a local deficit bound.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- Existence of an actual nonempty closed cyclic interval whose original
edge image is exactly the whole sample-side far component. -/
theorem exists_gramSampleBridgeClosedInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y)) :
    ∃ n : ℕ,∃ _hn0 : 0 < n,∃ hn : n ≤ k,∃ b : Fin k,
      gramLocalCyclicEdges hk b hn=
        gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) y ∧
      p.sample.r b a ∧ p.sample.r (gramChronologicalEdgeAt hk b n) b := by
  classical
  obtain ⟨α,β,hαβ,hβk,hα,hβ,hrange⟩ :=
    exists_gramSampleBridgeWholeEdgeInterval p W hk a y hxy hbridge
  let n := β-α
  have hn0 : 0 < n := by dsimp [n];omega
  have hn : n ≤ k := by dsimp [n];omega
  let b := gramChronologicalEdgeAt hk a α
  refine ⟨n,hn0,hn,b,?_,hα,?_⟩
  · apply Finset.ext
    intro e
    obtain ⟨t,ht⟩ := (gramChronologicalIndexEquiv hk a).surjective e
    have ht' : gramChronologicalEdgeAt hk a t.val=e := ht
    rw [mem_gramIntrinsicFarEdges_iff_blockOfEdge p W]
    have hr := hrange t
    rw [ht'] at hr
    rw [hr]
    constructor
    · intro he
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      have hi' : gramChronologicalEdgeAt hk a (α+i.val)=
          gramChronologicalEdgeAt hk a t.val := by
        change gramChronologicalEdgeAt hk b i.val=e at hi
        dsimp only [b] at hi
        rw [gramChronologicalEdgeAt_add] at hi
        exact hi.trans ht'.symm
      have hit : α+i.val < k := by have := i.isLt;dsimp [n] at this;omega
      have heq : (⟨α+i.val,hit⟩ : Fin k)=t :=
        gramChronologicalEdgeAt_injective hk a hi'
      have hv : α+i.val=t.val := congrArg (fun q : Fin k => q.val) heq
      have hin := i.isLt
      dsimp [n] at hin
      omega
    · intro he
      let i : Fin n := ⟨t.val-α,by dsimp [n];omega⟩
      apply Finset.mem_image.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      change gramChronologicalEdgeAt hk b i.val=e
      dsimp only [b]
      rw [gramChronologicalEdgeAt_add]
      have hval : α+i.val=t.val := by dsimp [i];omega
      rw [hval,ht']
  · have he : gramChronologicalEdgeAt hk b n=gramChronologicalEdgeAt hk a β := by
      dsimp only [b]
      rw [gramChronologicalEdgeAt_add]
      have hsum : α+n=β := by dsimp [n];omega
      rw [hsum]
    rw [he]
    exact p.sample.trans hβ (p.sample.symm hα)

noncomputable def gramSampleBridgeClosedInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y)) :
    GramIntrinsicSampleAttachmentClosedInterval p hk a y := by
  let h := exists_gramSampleBridgeClosedInterval p W hk a y hxy hbridge
  let n := Classical.choose h
  let hn0 := Classical.choose (Classical.choose_spec h)
  let hn := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let b := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec h)))
  have hb := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec h)))
  exact ⟨n,hn0,hn,b,hb.1,hb.2.1,hb.2.2⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_far_support` -/

section

/-! # Genuine bridge branches away from the global protected core -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramSampleBridgeFar_root_not_mem {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(x,y)) :
    ¬GramIntrinsicFarComponent p x y x := by
  intro h
  exact (SimpleGraph.isBridge_iff.mp hbridge) h.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_far_tree` -/

section

/-! # A sample-rooted intrinsic far component is an actual finite tree

The vertex set is the actual deleted-bridge component together with its
single core-side sample. The graph is induced from the FULL intrinsic
graph, so every whole intrinsic clean block keeps all original incidences.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance sampleBridgeFarTreeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_euler` -/

section

/-! # Exact Euler identity for an actual clean sample-side bridge branch

Every full incidence of every far block is retained. The actual graph is
a tree by actual absence of global-core vertices on its far side, and each whole intrinsic clean block has as many active samples as
original edges. This includes a single clean loop leaf; no sample-containing
far-component premise or supplied vertex/edge count is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance sampleBridgeEulerQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance sampleBridgeEulerEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_local_sample_quotient` -/

section

/-! # Exact original sample quotient of a genuine bridge-side local word

The whole local original sample image is exactly the far sample classes
and one retained bridge root, which need not lie in the global core. No independent local labels are introduced.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance sampleBridgeLocalSampleQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end
