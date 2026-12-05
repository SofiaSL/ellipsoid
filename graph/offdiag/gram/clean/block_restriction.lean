import graph.offdiag.gram.pairing_defect_bound
import graph.offdiag.gram.pairing_fiber_uniqueness
import graph.wick.copy_partition

/-!
# Block restriction

Genuine clean cycle blocks at positive Gram deficit
-/

/-! ## `supports` -/

section

/-! # Genuine clean cycle blocks at positive Gram deficit

A non-tree edge is clean when each of its two coordinate classes has only
one non-tree port. Actual even-support uniqueness makes these two classes
twins on every original edge in their support. The resulting supports are
disjoint and two-regular, while at most two delta non-tree anchors are dirty.
No near-noncrossing or repaired trace partition is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanSupportQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramCleanAnchorEdges {k : ℕ} (p : GramWickPattern k) : Finset (Fin k) :=
  Finset.univ.filter (fun e => e∉gramDiscoveryTreeEdges p ∧
    gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,0))=1 ∧
    gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,1))=1)

noncomputable def gramDirtyAnchorEdges {k : ℕ} (p : GramWickPattern k) : Finset (Fin k) :=
  (Finset.univ\gramDiscoveryTreeEdges p)\gramCleanAnchorEdges p

noncomputable def gramCleanSupport {k : ℕ} (p : GramWickPattern k) (e : Fin k) : Finset (Fin k) :=
  coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))

theorem mem_gramCleanAnchorEdges {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    e∈gramCleanAnchorEdges p ↔ e∉gramDiscoveryTreeEdges p ∧
      gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,0))=1 ∧
      gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,1))=1 := by
  simp only [gramCleanAnchorEdges,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_gramDirtyAnchorEdges {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    e∈gramDirtyAnchorEdges p ↔ e∉gramDiscoveryTreeEdges p ∧ e∉gramCleanAnchorEdges p := by
  simp only [gramDirtyAnchorEdges,Finset.mem_sdiff,Finset.mem_univ,true_and]

theorem gramCleanAnchor_portCount {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (he : e∈gramCleanAnchorEdges p) (u : Fin 2) :
    gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,u))=1 := by
  have hh := (mem_gramCleanAnchorEdges p e).mp he
  fin_cases u
  · exact hh.2.1
  · exact hh.2.2

/-- A one-port class has its exact literal non-tree edge singleton. -/
theorem gramCoordinateSupport_singleton_of_portCount_one {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (he : e∉gramDiscoveryTreeEdges p) (u : Fin 2)
    (hcount : gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,u))=1) :
    coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u))\gramDiscoveryTreeEdges p={e} := by
  change (coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u))\gramDiscoveryTreeEdges p).card=1 at hcount
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp hcount
  have hm : e∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u))\gramDiscoveryTreeEdges p :=
    Finset.mem_sdiff.mpr ⟨(mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨u,rfl⟩,he⟩
  rw [hf] at hm
  have hfe : f=e := (Finset.mem_singleton.mp hm).symm
  simpa only [hfe] using hf

/-- This is actual support reconstruction from the forest parity theorem,
not a supplied simple-cycle shape for the clean coordinate classes. -/
theorem gramCleanSupport_twins {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p) :
    coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))=
      coordinateEdgeSupport p (Quotient.mk p.coordinate (e,1)) := by
  apply gramCoordinateSupport_eq_of_nonTree_eq p W
  rw [gramCoordinateSupport_singleton_of_portCount_one p e
    ((mem_gramCleanAnchorEdges p e).mp he).1 0 (gramCleanAnchor_portCount p e he 0),
    gramCoordinateSupport_singleton_of_portCount_one p e
    ((mem_gramCleanAnchorEdges p e).mp he).1 1 (gramCleanAnchor_portCount p e he 1)]

/-- Both original coordinate ports at every member edge are occupied by
the two clean anchor classes. -/
theorem gramCleanSupport_twin_capacity {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p)
    (b : Fin k) (hb : b∈gramCleanSupport p e) :
    ({Quotient.mk p.coordinate (b,0),Quotient.mk p.coordinate (b,1)} :
      Finset (Quotient p.coordinate))=
      {Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} := by
  have hb' : b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,1)) := by
    rw [←gramCleanSupport_twins p W e he]
    exact hb
  obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p _ b).mp hb
  obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists p _ b).mp hb'
  have hne : Quotient.mk p.coordinate (e,0)≠Quotient.mk p.coordinate (e,1) :=
    fun h => p.coordinate_distinct e (Quotient.exact h)
  fin_cases u <;> fin_cases v
  · exact False.elim (hne (hu.symm.trans hv))
  · change Quotient.mk p.coordinate (b,0)=Quotient.mk p.coordinate (e,0) at hu
    change Quotient.mk p.coordinate (b,1)=Quotient.mk p.coordinate (e,1) at hv
    rw [hu,hv]
  · change Quotient.mk p.coordinate (b,1)=Quotient.mk p.coordinate (e,0) at hu
    change Quotient.mk p.coordinate (b,0)=Quotient.mk p.coordinate (e,1) at hv
    rw [hu,hv]
    exact Finset.pair_comm _ _
  · exact False.elim (hne (hu.symm.trans hv))

/-- Every clean block is genuinely two-regular on its active sample
classes, even when the full pattern has positive deficit. -/
theorem gramCleanSupport_degree_zero_or_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p)
    (S : Quotient p.sample) :
    gramSampleDegree p (gramCleanSupport p e) S=0 ∨ gramSampleDegree p (gramCleanSupport p e) S=2 := by
  let C := Quotient.mk p.coordinate (e,0)
  have hcap := gramCoordinate_branching_le_nonTree_sub_one p W C
  have hc : (coordinateEdgeSupport p C\gramDiscoveryTreeEdges p).card=1 := gramCleanAnchor_portCount p e he 0
  rw [hc] at hcap
  have hsingle := Finset.single_le_sum
    (f := fun T : Quotient p.sample => gramSampleDegree p (coordinateEdgeSupport p C) T/2-1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ S)
  obtain ⟨n,hn⟩ := gramCoordinateSupport_degree_even p W C S
  change gramSampleDegree p (gramCleanSupport p e) S=n+n at hn
  change gramSampleDegree p (gramCleanSupport p e) S/2-1≤_ at hsingle
  omega

/-- Dirty anchors are exactly the edge projection of the literal
exceptional non-tree coordinate ports; no extra anchor selector is stored. -/
theorem gramDirtyAnchorEdges_eq_badPort_image {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) :
    gramDirtyAnchorEdges p=(gramBadNonTreePorts p).image (fun a => a.val.1) := by
  classical
  apply Finset.ext
  intro e
  constructor
  · intro he
    obtain ⟨hn,hc⟩ := (mem_gramDirtyAnchorEdges p e).mp he
    have hp0 := gramCoordinateSupport_nonTree_card_pos p W (Quotient.mk p.coordinate (e,0))
    have hp1 := gramCoordinateSupport_nonTree_card_pos p W (Quotient.mk p.coordinate (e,1))
    change 0 < gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,0)) at hp0
    change 0 < gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,1)) at hp1
    by_cases h0 : gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,0))=1
    · have h1 : 2≤ gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,1)) := by
        by_contra h
        have hh : gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,1))=1 := by omega
        exact hc ((mem_gramCleanAnchorEdges p e).mpr ⟨hn,h0,hh⟩)
      refine Finset.mem_image.mpr ⟨⟨(e,1),hn⟩,?_,rfl⟩
      exact (mem_gramBadNonTreePorts p _).mpr ((mem_gramBadCoordinateClasses p _).mpr h1)
    · have hh : 2≤ gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,0)) := by omega
      refine Finset.mem_image.mpr ⟨⟨(e,0),hn⟩,?_,rfl⟩
      exact (mem_gramBadNonTreePorts p _).mpr ((mem_gramBadCoordinateClasses p _).mpr hh)
  · intro he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    refine (mem_gramDirtyAnchorEdges p _).mpr ⟨a.property,?_⟩
    intro hc
    have hbad := (mem_gramBadCoordinateClasses p _).mp ((mem_gramBadNonTreePorts p a).mp ha)
    have hone := gramCleanAnchor_portCount p a.val.1 hc a.val.2
    change gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate a.val)=1 at hone
    omega

theorem gramDirtyAnchorEdges_card_le_two_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramDirtyAnchorEdges p).card≤2*(gramDimensionDeficit p).toNat := by
  rw [gramDirtyAnchorEdges_eq_badPort_image p W]
  exact (Finset.card_image_le).trans (gramBadNonTreePorts_card_le_two_deficit p W hk)

end EllipsoidFitting.Graph.CompressedLiftGram

end
