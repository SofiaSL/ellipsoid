import graph.offdiag.gram.intrinsic.segment_coordinates
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-! # Original attachment tags over exact intrinsic segment boundaries

An attachment tag and its literal original endpoint determine a UNIQUE
boundary dart. Thus the neighbor is not independent metadata. The exact
port transport retains two tags even if their original endpoints coincide.
Each actual whole segment carries at most four such literal tagged ports.
No internal path reconstruction or signed scheme-fiber count is asserted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance segmentPortQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance segmentPortCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _
noncomputable local instance segmentPortBoundaryFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreBoundaryDart p) := Fintype.ofFinite _

/-- The actual original retained incidence determines its outgoing boundary
at the given attachment. The auxiliary neighbor is uniquely recoverable. -/
noncomputable def gramIntrinsicTaggedCorePortBoundary {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) : GramIntrinsicCoreBoundaryDart p :=
  ⟨⟨(gramIntrinsicTaggedCorePort_attachment z,
      Classical.choose (gramIntrinsicTaggedCorePort_incidence z)),
    (Classical.choose_spec (gramIntrinsicTaggedCorePort_incidence z)).1⟩,z.1.property⟩

@[simp] theorem gramIntrinsicTaggedCorePortBoundary_fst {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) :
    (gramIntrinsicTaggedCorePortBoundary p z).val.fst=
      gramIntrinsicTaggedCorePort_attachment z := rfl

theorem gramIntrinsicTaggedCorePortBoundary_edge {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicEndpointEdge p (gramIntrinsicTaggedCorePort_original z)=
      s((gramIntrinsicTaggedCorePortBoundary p z).val.fst.val,
        (gramIntrinsicTaggedCorePortBoundary p z).val.snd.val) :=
  (Classical.choose_spec (gramIntrinsicTaggedCorePort_incidence z)).2

/-- Both the attachment and original endpoint are retained in this
uniqueness statement; two equal projected endpoints need not be one tag. -/
theorem gramIntrinsicTaggedCorePortBoundary_unique {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) (d : GramIntrinsicCoreBoundaryDart p)
    (hf : d.val.fst=gramIntrinsicTaggedCorePort_attachment z)
    (he : gramIntrinsicEndpointEdge p (gramIntrinsicTaggedCorePort_original z)=
      s(d.val.fst.val,d.val.snd.val)) :
    gramIntrinsicTaggedCorePortBoundary p z=d := by
  apply Subtype.ext
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · exact (gramIntrinsicTaggedCorePortBoundary_fst p z).trans hf.symm
  · apply Subtype.ext
    have hh := (gramIntrinsicTaggedCorePortBoundary_edge p z).symm.trans he
    rw [gramIntrinsicTaggedCorePortBoundary_fst,hf] at hh
    exact Sym2.congr_right.mp hh

abbrev GramIntrinsicBoundaryOriginalPort {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreBoundaryDart p) :=
  {a : GramSampleEndpoint k // a∈gramIntrinsicCorePortFiber p d.val.fst d.val.snd}

noncomputable def gramIntrinsicBoundaryOriginalPortTag {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreBoundaryDart p) (a : GramIntrinsicBoundaryOriginalPort p d) :
    GramIntrinsicTaggedCorePort p :=
  ⟨⟨d.val.fst,d.property⟩,⟨a.val,Finset.mem_biUnion.mpr
    ⟨d.val.snd,(SimpleGraph.mem_neighborFinset (G := gramIntrinsicCoreGraph p) _ _).mpr d.val.adj,
      a.property⟩⟩⟩

theorem gramIntrinsicBoundaryOriginalPortTag_boundary {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreBoundaryDart p) (a : GramIntrinsicBoundaryOriginalPort p d) :
    gramIntrinsicTaggedCorePortBoundary p (gramIntrinsicBoundaryOriginalPortTag p d a)=d := by
  apply gramIntrinsicTaggedCorePortBoundary_unique p _ d rfl
  exact (Finset.mem_filter.mp a.property).2

end EllipsoidFitting.Graph.CompressedLiftGram
