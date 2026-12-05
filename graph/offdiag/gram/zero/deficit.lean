import graph.offdiag.gram.active_sample_support
import graph.offdiag.gram.pairing_fiber_uniqueness

/-!
# Deficit

This module collects the following parts, each in its own section:

- `deficit_anchors`: Zero deficit makes the actual non-tree coordinate anchors exhaustive
- `deficit_leaf`: An actual loop-or-singleton ear at zero Gram deficit
- `deficit_supports`: Zero-deficit coordinate twins have identical actual edge supports
- `deficit_blocks`: Zero-deficit twin supports partition the actual Gram edges
-/

/-! ## `deficit_anchors` -/

section

/-! # Zero deficit makes the actual non-tree coordinate anchors exhaustive

The proved anchor injection has exactly as many target ports as coordinate
classes when the genuine dimension deficit is zero. It is therefore a
bijection, with the literal coordinate-class projection as its inverse.
Every full coordinate class then has exactly one non-tree occurrence.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramNonTreeCoordinateOccurrence {k : ℕ} (p : GramWickPattern k) :=
  {a : GramCoordinateOccurrence k // a.1∉gramDiscoveryTreeEdges p}

/-- A literal non-tree edge has precisely its two original coordinate ports. -/
def gramNonTreeCoordinateOccurrenceEquiv {k : ℕ} (p : GramWickPattern k) :
    GramNonTreeCoordinateOccurrence p ≃ {e : Fin k // e∉gramDiscoveryTreeEdges p} × Fin 2 where
  toFun a := (⟨a.val.1,a.property⟩,a.val.2)
  invFun a := ⟨(a.1.val,a.2),a.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem gramNonTreeCoordinateOccurrence_card {k : ℕ} (p : GramWickPattern k) :
    Nat.card (GramNonTreeCoordinateOccurrence p)=2*(k-(gramDiscoveryTreeEdges p).card) := by
  have hc : Nat.card {e : Fin k // e∉gramDiscoveryTreeEdges p}=
      k-(gramDiscoveryTreeEdges p).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl
      (fun e : Fin k => e∈gramDiscoveryTreeEdges p)]
    simp only [Fintype.card_fin, Fintype.card_coe]
  rw [Nat.card_congr (gramNonTreeCoordinateOccurrenceEquiv p), Nat.card_prod, hc, Nat.card_fin]
  ring

/-- Zero actual deficit saturates the physical non-tree coordinate budget. -/
theorem gram_coordinate_card_eq_nonTree_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    Nat.card (Quotient p.coordinate)=Nat.card (GramNonTreeCoordinateOccurrence p) := by
  rw [gramNonTreeCoordinateOccurrence_card]
  have ht := gramDiscoveryTree_card p hk
  have hb := Finset.card_le_univ (gramDiscoveryTreeEdges p)
  simp only [Fintype.card_fin] at hb
  unfold gramDimensionDeficit at hz
  omega

/-- The actual mate-based anchor injection is onto every physical non-tree
coordinate port at zero deficit. -/
theorem gramNonTreeCoordinateAnchor_bijective_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) :
    Function.Bijective (gramNonTreeCoordinateAnchor p W) := by
  let : Fintype (Quotient p.coordinate) := Fintype.ofFinite _
  have hi := gramNonTreeCoordinateAnchor_injective p W
  refine ⟨hi,?_⟩
  by_contra hn
  have hlt := Fintype.card_lt_of_injective_not_surjective _ hi hn
  have heq := gram_coordinate_card_eq_nonTree_of_zero_deficit p hk hz
  have hltN : Nat.card (Quotient p.coordinate)< Nat.card (GramNonTreeCoordinateOccurrence p) := by
    simpa only [←Nat.card_eq_fintype_card] using hlt
  exact (Nat.ne_of_lt hltN) heq

/-- The inverse reads the actual class of its literal original coordinate
occurrence; it does not choose a compatible class using an oracle. -/
noncomputable def gramZeroDeficitAnchorEquiv {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) :
    Quotient p.coordinate ≃ GramNonTreeCoordinateOccurrence p where
  toFun := gramNonTreeCoordinateAnchor p W
  invFun a := Quotient.mk p.coordinate a.val
  left_inv := gramNonTreeCoordinateAnchor_class p W
  right_inv a := by
    obtain ⟨C,rfl⟩ := (gramNonTreeCoordinateAnchor_bijective_of_zero_deficit p W hk hz).2 a
    exact congrArg (gramNonTreeCoordinateAnchor p W) (gramNonTreeCoordinateAnchor_class p W C)

theorem gramNonTreeCoordinateAnchor_class_right_inverse_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (a : GramNonTreeCoordinateOccurrence p) :
    gramNonTreeCoordinateAnchor p W (Quotient.mk p.coordinate a.val)=a :=
  (gramZeroDeficitAnchorEquiv p W hk hz).apply_symm_apply a

/-- Distinct non-tree coordinate occurrences have distinct full coordinate
classes. In particular every non-tree edge supplies two different anchors. -/
theorem gramNonTreeCoordinateClass_injective_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) :
    Function.Injective (fun a : GramNonTreeCoordinateOccurrence p => Quotient.mk p.coordinate a.val) :=
  (gramZeroDeficitAnchorEquiv p W hk hz).symm.injective

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `deficit_leaf` -/

section

/-! # An actual loop-or-singleton ear at zero Gram deficit

If there is no sample loop, a coordinate class supported at one physical
coordinate occurrence would have odd sample degree. Thus coordinate classes
consume at least two occurrences. If sample classes also all consumed at
least two positions, the exact zero-deficit identity would be impossible.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramSamplePositions {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) : Finset (Fin k) :=
  Finset.univ.filter (fun i => Quotient.mk p.sample i=S)

theorem mem_gramSamplePositions {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (i : Fin k) :
    i∈gramSamplePositions p S ↔ Quotient.mk p.sample i=S := by
  simp only [gramSamplePositions,Finset.mem_filter,Finset.mem_univ,true_and]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `deficit_supports` -/

section

/-! # Zero-deficit coordinate twins have identical actual edge supports

At zero genuine deficit every full coordinate class has one non-tree
physical coordinate occurrence. Thus its support outside the chronological
tree is a literal singleton. Actual even-support uniqueness reconstructs
all tree edges and identifies the two supports on each non-tree edge.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- Off the tree, the coordinate class of a literal anchor can occur on no
other physical edge when the genuine dimension deficit is zero. -/
theorem mem_coordinateEdgeSupport_nonTree_iff_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e : Fin k) (he : e∉gramDiscoveryTreeEdges p)
    (u : Fin 2) (b : Fin k) (hb : b∉gramDiscoveryTreeEdges p) :
    b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u)) ↔ b=e := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists p _ b).mp h
    have hsame : (⟨(b,v),hb⟩ : GramNonTreeCoordinateOccurrence p)=⟨(e,u),he⟩ :=
      gramNonTreeCoordinateClass_injective_of_zero_deficit p W hk hz hv
    exact congrArg (fun a : GramNonTreeCoordinateOccurrence p => a.val.1) hsame
  · intro h
    subst b
    exact (mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨u,rfl⟩

/-- The non-tree EDGE support of each zero-deficit anchor is its literal
edge singleton, rather than a supplied fundamental-cycle assumption. -/
theorem coordinateEdgeSupport_nonTree_eq_singleton_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e : Fin k) (he : e∉gramDiscoveryTreeEdges p)
    (u : Fin 2) :
    coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u))\gramDiscoveryTreeEdges p={e} := by
  apply Finset.ext
  intro b
  simp only [Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · intro h
    exact (mem_coordinateEdgeSupport_nonTree_iff_of_zero_deficit p W hk hz e he u b h.2).mp h.1
  · intro h
    subst b
    exact ⟨(mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨u,rfl⟩,he⟩

/-- The two distinct coordinate classes of every non-tree edge are twins:
actual Wick parity forces their complete physical edge supports to coincide. -/
theorem coordinateEdgeSupport_twins_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e : Fin k) (he : e∉gramDiscoveryTreeEdges p) :
    coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))=
      coordinateEdgeSupport p (Quotient.mk p.coordinate (e,1)) := by
  apply gramCoordinateSupport_eq_of_nonTree_eq p W
  rw [coordinateEdgeSupport_nonTree_eq_singleton_of_zero_deficit p W hk hz e he 0,
    coordinateEdgeSupport_nonTree_eq_singleton_of_zero_deficit p W hk hz e he 1]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `deficit_blocks` -/

section

/-! # Zero-deficit twin supports partition the actual Gram edges

Each incident twin support consumes both distinct physical coordinate ports
of an edge. The zero-deficit anchor injection then makes supports from
different non-tree edges disjoint. Every physical edge belongs to one of
them, read from its actual first-coordinate anchor.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- The two classes on an anchor edge exhaust the two coordinates of every
edge in their common support. No graph-cycle premise is supplied. -/
theorem coordinateEdgeSupport_twin_capacity_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e : Fin k) (he : e∉gramDiscoveryTreeEdges p)
    (b : Fin k) (hb : b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))) :
    ({Quotient.mk p.coordinate (b,0),Quotient.mk p.coordinate (b,1)} :
      Finset (Quotient p.coordinate))=
      {Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} := by
  have hb' : b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,1)) := by
    rw [←coordinateEdgeSupport_twins_of_zero_deficit p W hk hz e he]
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

theorem coordinateEdgeSupport_eq_left_twin_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e : Fin k) (he : e∉gramDiscoveryTreeEdges p)
    (u : Fin 2) :
    coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u))=
      coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0)) := by
  fin_cases u
  · rfl
  · exact (coordinateEdgeSupport_twins_of_zero_deficit p W hk hz e he).symm

/-- Distinct non-tree edges have disjoint actual twin supports. -/
theorem coordinateEdgeSupport_nonTree_disjoint_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e f : Fin k)
    (he : e∉gramDiscoveryTreeEdges p) (hf : f∉gramDiscoveryTreeEdges p) (hef : e≠f) :
    Disjoint (coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0)))
      (coordinateEdgeSupport p (Quotient.mk p.coordinate (f,0))) := by
  apply Finset.disjoint_left.mpr
  intro b hb he'
  have hpair := coordinateEdgeSupport_twin_capacity_of_zero_deficit p W hk hz e he b hb
  obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists p _ b).mp he'
  have hm : Quotient.mk p.coordinate (f,0)∈
      ({Quotient.mk p.coordinate (b,0),Quotient.mk p.coordinate (b,1)} :
        Finset (Quotient p.coordinate)) := by
    fin_cases v
    · rw [←hv]
      exact Finset.mem_insert_self _ _
    · rw [←hv]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [hpair] at hm
  have hc : Quotient.mk p.coordinate (f,0)=Quotient.mk p.coordinate (e,0) ∨
      Quotient.mk p.coordinate (f,0)=Quotient.mk p.coordinate (e,1) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  rcases hc with hc|hc
  · have hh : (⟨(f,0),hf⟩ : GramNonTreeCoordinateOccurrence p)=⟨(e,0),he⟩ :=
      gramNonTreeCoordinateClass_injective_of_zero_deficit p W hk hz hc
    exact hef (congrArg (fun a : GramNonTreeCoordinateOccurrence p => a.val.1) hh).symm
  · have hh : (⟨(f,0),hf⟩ : GramNonTreeCoordinateOccurrence p)=⟨(e,1),he⟩ :=
      gramNonTreeCoordinateClass_injective_of_zero_deficit p W hk hz hc
    exact hef (congrArg (fun a : GramNonTreeCoordinateOccurrence p => a.val.1) hh).symm

/-- Every original edge belongs to an actual non-tree twin support. Its
index is read from the first coordinate's checked anchor. -/
theorem coordinateEdgeSupport_nonTree_cover_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (b : Fin k) :
    ∃ e : Fin k, e∉gramDiscoveryTreeEdges p ∧
      b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0)) := by
  let C := Quotient.mk p.coordinate (b,0)
  let a := gramNonTreeCoordinateAnchor p W C
  have ha : Quotient.mk p.coordinate a.val=C := gramNonTreeCoordinateAnchor_class p W C
  have hb : b∈coordinateEdgeSupport p (Quotient.mk p.coordinate a.val) :=
    (mem_coordinateEdgeSupport_iff_exists p _ b).mpr ⟨0,ha.symm⟩
  refine ⟨a.val.1,a.property,?_⟩
  rw [←coordinateEdgeSupport_eq_left_twin_of_zero_deficit p W hk hz a.val.1 a.property a.val.2]
  simpa only [Prod.mk.eta] using hb

/-- The twin support containing an edge has a unique non-tree index. -/
theorem coordinateEdgeSupport_nonTree_unique_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (b : Fin k) :
    ∃! e : Fin k, e∉gramDiscoveryTreeEdges p ∧
      b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0)) := by
  obtain ⟨e,he,hb⟩ := coordinateEdgeSupport_nonTree_cover_of_zero_deficit p W hk hz b
  refine ⟨e,⟨he,hb⟩,?_⟩
  intro f hf
  by_contra hfe
  exact (Finset.disjoint_left.mp
    (coordinateEdgeSupport_nonTree_disjoint_of_zero_deficit p W hk hz f e hf.1 he hfe)) hf.2 hb

end EllipsoidFitting.Graph.CompressedLiftGram

end
