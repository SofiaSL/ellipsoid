import graph.offdiag.graph_terminal_decay
import graph.offdiag.gram.trace.wick
import graph.offdiag.gram.actual.local_strip_detector
import Mathlib.Data.Fintype.Vector
import Mathlib.RingTheory.PowerSeries.PiTopology
import graph.offdiag.gram.source.gap_corner_rebuild
import graph.offdiag.gram.whole.sample_unit_weight

/-!
# Target aligned sample unit

This module collects the following parts, each in its own section:

- `orientation_stream_resummation`: Signed resummation of the genuine two-orientation words
- `target_aligned_sample_unit`: The literal leading word of an incoming core-block unit
-/

/-! ## `orientation_stream_resummation` -/

section

/-! # Signed resummation of the genuine two-orientation words

There are exactly two original orientation symbols per inserted unit.
The whole unbounded stream is summed in coefficient topology before any
absolute value is taken. A single orientation has half the physical unit
weight, so the genuine word sum gives the clean/dirty resolvent exactly.
-/

open scoped BigOperators Classical PowerSeries.WithPiTopology
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramOrientationWord (r : ℕ):=List.Vector (Equiv.Perm (Fin 2)) r

theorem gramOrientationWord_card (r : ℕ) :
    Fintype.card (GramOrientationWord r)=2^r:=by
  rw [Fintype.card_congr (Equiv.vectorEquivFin (Equiv.Perm (Fin 2)) r),
    Fintype.card_fun,Fintype.card_perm,Fintype.card_fin]
  norm_num

theorem gramOrientationWord_weight_sum (r : ℕ) (w : ℝ) (T : PowerSeries ℝ) :
    (∑_u : GramOrientationWord r,(PowerSeries.C (w/2)*T)^r)=
      (PowerSeries.C w*T)^r:=by
  rw [Finset.sum_const,Finset.card_univ,gramOrientationWord_card,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,←mul_pow]
  congr 1
  have h : (2 : PowerSeries ℝ)*PowerSeries.C (w/2)=PowerSeries.C w:=by
    change PowerSeries.C (2 : ℝ)*PowerSeries.C (w/2)=PowerSeries.C w
    rw [←map_mul]
    congr 1
    ring
  rw [←mul_assoc,h]

theorem gramOrientationStream_hasSum (w : ℝ) (T : PowerSeries ℝ)
    (hT : PowerSeries.constantCoeff T=0) :
    HasSum (fun r : ℕ=>∑_u : GramOrientationWord r,(PowerSeries.C (w/2)*T)^r)
      ((1-PowerSeries.C w*T)⁻¹):=by
  have h0 : PowerSeries.constantCoeff (PowerSeries.C w*T)=0:=by
    rw [map_mul,hT,mul_zero]
  have h1 : PowerSeries.constantCoeff (1-PowerSeries.C w*T)≠0:=by
    rw [map_sub,map_one,h0,sub_zero]
    exact one_ne_zero
  have hsum:=PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero h0
  have hv : (∑'r : ℕ,(PowerSeries.C w*T)^r)=(1-PowerSeries.C w*T)⁻¹:=
    (PowerSeries.eq_inv_iff_mul_eq_one h1).mpr
      (PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0)
  simpa only [gramOrientationWord_weight_sum,hv] using hsum.hasSum

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `target_aligned_sample_unit` -/

section

/-! # The literal leading word of an incoming core-block unit

The last original edge, seen from its offcore target sample, lies on the
core side of the bridge. Hence that whole bridge interval ends at k, and
its complement begins at the supplied original sample position. Its
first outgoing nonremoved edge is the same actual core block. The empty
leading word is included.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- An actual incoming B edge aligns the whole offcore-sample M word at
its literal original start. No positive M length is assumed. -/
theorem exists_gramTargetAlignedWholeSampleInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (B : GramIntrinsicDamagedBlock p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr B))
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge
      s(Sum.inl (Quotient.mk p.sample a),Sum.inr B))
    (hin : gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (k-1))=B) :
    ∃ I : GramWholeOffcoreSampleInterval p hk a B,I.start=a := by
  classical
  obtain ⟨α,β,hαβ,hβk,hα,_,hrange⟩ :=
    exists_gramSampleBridgeWholeEdgeInterval p W hk a (.inr B) hSB hbridge
  have hlast : GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) (.inr B)
      (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (k-1)))) := by
    rw [hin]
    exact SimpleGraph.Reachable.refl _
  have hlastRange := (hrange ⟨k-1,by omega⟩).mp hlast
  change α≤ k-1 ∧ k-1<β at hlastRange
  have hβ : β=k := by omega
  subst β
  have hαk : α< k := by omega
  have hswap : (gramIntrinsicDamagedGraph p).IsBridge
      s(Sum.inr B,Sum.inl (Quotient.mk p.sample a)) := by
    simpa only [Sym2.eq_swap] using hbridge
  refine ⟨⟨α,hαk,a,?_,p.sample.refl a,hα⟩,rfl⟩
  apply Finset.ext
  intro e
  obtain ⟨t,ht⟩ := (gramChronologicalIndexEquiv hk a).surjective e
  have ht' : gramChronologicalEdgeAt hk a t.val=e := ht
  rw [mem_gramIntrinsicFarEdges_iff_blockOfEdge p W,
    gramIntrinsicFar_swap_iff_not p hk (.inr B) (.inl (Quotient.mk p.sample a)) hswap]
  have hr := hrange t
  rw [ht'] at hr
  rw [hr]
  constructor
  · intro he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    have hi0 : gramChronologicalEdgeAt hk a i.val=e := hi
    have hit : i.val< k := by have := i.isLt;omega
    have heq : (⟨i.val,hit⟩ : Fin k)=t :=
      gramChronologicalEdgeAt_injective hk a (hi0.trans ht'.symm)
    have hv : i.val=t.val := congrArg (fun q : Fin k => q.val) heq
    have hiLt := i.isLt
    omega
  · intro he
    have htα : t.val<α := by have := t.isLt;omega
    exact Finset.mem_image.mpr ⟨⟨t.val,htα⟩,Finset.mem_univ _,ht'⟩

noncomputable def gramTargetAlignedWholeSampleInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (B : GramIntrinsicDamagedBlock p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr B))
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge
      s(Sum.inl (Quotient.mk p.sample a),Sum.inr B))
    (hin : gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (k-1))=B) :
    GramWholeOffcoreSampleInterval p hk a B :=
  Classical.choose (exists_gramTargetAlignedWholeSampleInterval p W hk a B hSB hbridge hin)

@[simp] theorem gramTargetAlignedWholeSampleInterval_start {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (B : GramIntrinsicDamagedBlock p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr B))
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge
      s(Sum.inl (Quotient.mk p.sample a),Sum.inr B))
    (hin : gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (k-1))=B) :
    (gramTargetAlignedWholeSampleInterval p W hk a B hSB hbridge hin).start=a :=
  Classical.choose_spec (exists_gramTargetAlignedWholeSampleInterval p W hk a B hSB hbridge hin)

/-- The first original edge after all branches is the actual retained B
edge, including a unit with no branches. -/
theorem GramWholeOffcoreSampleInterval.outgoing_block_of_aligned {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (B : GramIntrinsicDamagedBlock p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr B))
    (hB : GramIntrinsicBridgeCore p (.inr B))
    (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (I : GramWholeOffcoreSampleInterval p hk a B) (hstart : I.start=a) :
    gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a I.length)=B := by
  let e := gramChronologicalEdgeAt hk a I.length
  have hnot : e∉gramIntrinsicFarEdges p (.inr B) (.inl (Quotient.mk p.sample a)) := by
    intro he
    rw [←I.edges_eq] at he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    have hi0 : gramChronologicalEdgeAt hk a i.val=e := by
      change gramChronologicalEdgeAt hk I.start i.val=e at hi
      simpa only [hstart] using hi
    have heq : (⟨i.val,by have := i.isLt;have := I.length_lt;omega⟩ : Fin k)=
        ⟨I.length,I.length_lt⟩ := gramChronologicalEdgeAt_injective hk a hi0
    have hv : i.val=I.length := congrArg (fun q : Fin k => q.val) heq
    have hiLt := i.isLt
    omega
  have hclose : Quotient.mk p.sample e=Quotient.mk p.sample a := by
    apply Quotient.sound
    simpa only [hstart] using I.closes
  have hadj : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a))
      (.inr (gramIntrinsicDamagedBlockOfEdge p e)) := by
    have h := gramSourceAlignedAttachment_source_adj p e
    rw [hclose] at h
    exact h
  rcases gramIntrinsicFar_full_neighbor p hk (.inr B) (.inl (Quotient.mk p.sample a))
    hSB.symm hB hS _ _ (SimpleGraph.Reachable.refl _) hadj with hf|he
  · exact False.elim (hnot ((mem_gramIntrinsicFarEdges_iff_blockOfEdge p W _ _ e).mpr hf))
  · exact Sum.inr.inj he

end EllipsoidFitting.Graph.CompressedLiftGram

end
