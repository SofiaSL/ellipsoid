import graph.root.pair_coordinate_sum
import graph.offdiag.gram.intrinsic.segment_tagged_ports
import graph.offdiag.gram.intrinsic.zero_deficit_tree
import Mathlib.Data.Finset.Max

/-! # Computed least-tag representatives of the actual physical segments

All tags receive distinct labels, including coincident sample/block tags.
A whole physical segment is scheduled at its least original tag label.
Coverage follows from actual boundary coverage and actual endpoint fibers.
No segment enumeration or contraction address is supplied as metadata.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance labeledSegmentCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p):=Fintype.ofFinite _
noncomputable local instance labeledSegmentQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r):=Fintype.ofFinite _

section FiniteLabels
variable {T U C D : Type*} {N : ℕ}

noncomputable def finiteLabelFiber (e : Fin N≃T) (seg : T→ C) (c : C) : Finset (Fin N):=
  Finset.univ.filter (fun i=>seg (e i)=c)

theorem finiteLabelFiber_nonempty (e : Fin N≃T) (seg : T→ C)
    (hs : Function.Surjective seg) (c : C) : (finiteLabelFiber e seg c).Nonempty := by
  obtain ⟨z,rfl⟩:=hs c
  exact ⟨e.symm z,by simp [finiteLabelFiber]⟩

noncomputable def finiteLabelSegmentFirst (e : Fin N≃T) (seg : T→ C)
    (hs : Function.Surjective seg) (c : C) : Fin N:=
  (finiteLabelFiber e seg c).min' (finiteLabelFiber_nonempty e seg hs c)

theorem finiteLabelSegmentFirst_segment (e : Fin N≃T) (seg : T→ C)
    (hs : Function.Surjective seg) (c : C) :
    seg (e (finiteLabelSegmentFirst e seg hs c))=c :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (finiteLabelFiber_nonempty e seg hs c))).2

theorem finiteLabelSegmentFirst_le (e : Fin N≃T) (seg : T→ C)
    (hs : Function.Surjective seg) {c : C} (i : Fin N) (hi : seg (e i)=c) :
    finiteLabelSegmentFirst e seg hs c ≤ i :=
  Finset.min'_le _ i (by simp only [finiteLabelFiber,Finset.mem_filter,Finset.mem_univ,true_and];exact hi)

theorem finiteLabelSegmentFirst_injective (e : Fin N≃T) (seg : T→ C)
    (hs : Function.Surjective seg) : Function.Injective (finiteLabelSegmentFirst e seg hs) := by
  intro c d he
  exact (finiteLabelSegmentFirst_segment e seg hs c).symm.trans
    ((congrArg (seg∘e) he).trans (finiteLabelSegmentFirst_segment e seg hs d))

/-- The computed schedule commutes with genuine tag and segment equivalences. -/
theorem finiteLabelSegmentFirst_transport (e : Fin N≃T) (et : T≃U) (ec : C≃D)
    (s : T→ C) (t : U→ D) (hs : Function.Surjective s)
    (hnat : ∀ z,t (et z)=ec (s z)) (c : C) :
    finiteLabelSegmentFirst (e.trans et) t
      (fun d=>by obtain ⟨z,hz⟩:=hs (ec.symm d);exact ⟨et z,by rw [hnat,hz,ec.apply_symm_apply]⟩)
      (ec c)=finiteLabelSegmentFirst e s hs c := by
  apply le_antisymm
  · apply finiteLabelSegmentFirst_le
    change t (et (e (finiteLabelSegmentFirst e s hs c)))=ec c
    rw [hnat,finiteLabelSegmentFirst_segment e s hs c]
  · apply finiteLabelSegmentFirst_le
    apply ec.injective
    rw [←hnat]
    exact finiteLabelSegmentFirst_segment (e.trans et) t _ (ec c)

end FiniteLabels

noncomputable def gramIntrinsicTaggedCorePortSegment {k : ℕ} (p : GramWickPattern k) :
    GramIntrinsicTaggedCorePort p→ GramIntrinsicCoreSegmentClass p:=
  fun z=>gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z)

theorem gramIntrinsicTaggedCorePortBoundary_surjective {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) : Function.Surjective (gramIntrinsicTaggedCorePortBoundary p) := by
  intro d
  obtain ⟨a,ha⟩:=gramIntrinsicCorePortFiber_nonempty p W d.val.fst d.val.snd d.val.adj
  exact ⟨gramIntrinsicBoundaryOriginalPortTag p d ⟨a,ha⟩,
    gramIntrinsicBoundaryOriginalPortTag_boundary p d ⟨a,ha⟩⟩

/-- Every true whole segment contains an original tagged endpoint. -/
theorem gramIntrinsicTaggedCorePortSegment_surjective {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k)
    (hA : (gramIntrinsicCoreAttachments p).Nonempty) :
    Function.Surjective (gramIntrinsicTaggedCorePortSegment p) :=
  (gramIntrinsicCoreBoundarySegmentProjection_surjective p hk hA).comp
    (gramIntrinsicTaggedCorePortBoundary_surjective p W)

end EllipsoidFitting.Graph.CompressedLiftGram
