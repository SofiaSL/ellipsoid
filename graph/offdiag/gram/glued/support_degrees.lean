import graph.offdiag.gram.glued.sample
import graph.offdiag.gram.glued.coordinate_supports
import graph.offdiag.gram.active_sample_support

/-!
# Support degrees

This module collects the following parts, each in its own section:

- `deficit`: A genuine leading attachment preserves the exterior deficit
- `deficit_add`: Exact additivity of the genuine generated deficit whenever the literal two interval boundaries are related by the global generated sample kernel. The relation is not a local zero-deficit assumption.
- `exact_weight`: Exact finite numerical weight of a leading sample attachment
- `support_degrees`: Exact per-piece sample degrees after original interval gluing
-/

/-! ## `deficit` -/

section

/-! # A genuine leading attachment preserves the exterior deficit

The sample root is counted once and the coordinate quotients are disjoint.
The exterior is replaced by its actual generated minimum when its supplied
pattern has additional numerical class coalescences.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramClosedIntervalGluedPattern_deficit_of_zero_deficit {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hδ : gramDimensionDeficit p=0) :
    gramDimensionDeficit (gramClosedIntervalGluedPattern hk a hn p q W V)=
      gramDimensionDeficit (gramMinimalPattern V) := by
  have hs := gramClosedIntervalSampleClasses_card_of_zero_deficit hk a hn hn0 hq0 p W hδ V.val
  have hc := gramClosedIntervalCoordinateClasses_card hk a hn W.val V.val
  have hlocal := gramMinimalPattern_eq_of_zero_deficit p W hn0 hδ
  have hδmin : gramDimensionDeficit (gramMinimalPattern W)=0 := by rw [hlocal,hδ]
  have hpos : 0 < Nat.card (Quotient (gramSampleSetoid W.val)) := by
    let : Nonempty (Quotient (gramSampleSetoid W.val)) :=
      ⟨Quotient.mk _ (⟨0,hn0⟩ : Fin n)⟩
    exact Nat.card_pos
  unfold gramDimensionDeficit at hδmin ⊢
  change 2*(k : ℤ)+2-
    (2*(Nat.card (Quotient (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val))) : ℤ)+
      (Nat.card (Quotient (gramCoordinateSetoid (gramClosedIntervalGlue hk a hn W.val V.val))) : ℤ))=_
  rw [hs,hc]
  have hb : 1 ≤ Nat.card (Quotient (gramSampleSetoid W.val))+
      Nat.card (Quotient (gramSampleSetoid V.val)) := by omega
  rw [Nat.cast_sub hb]
  push_cast
  change 2*(n : ℤ)+2-
    (2*(Nat.card (Quotient (gramSampleSetoid W.val)) : ℤ)+
      (Nat.card (Quotient (gramCoordinateSetoid W.val)) : ℤ))=0 at hδmin
  have hk' : (k : ℤ)=(n : ℤ)+(k-n : ℕ) := by omega
  change _=2*((k-n : ℕ) : ℤ)+2-
    (2*(Nat.card (Quotient (gramSampleSetoid V.val)) : ℤ)+
      (Nat.card (Quotient (gramCoordinateSetoid V.val)) : ℤ))
  omega

theorem gramClosedIntervalGluedPattern_deficit_of_minimal_exterior {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hδ : gramDimensionDeficit p=0) (hmin : gramMinimalPattern V=q) :
    gramDimensionDeficit (gramClosedIntervalGluedPattern hk a hn p q W V)=
      gramDimensionDeficit q := by
  rw [gramClosedIntervalGluedPattern_deficit_of_zero_deficit hk a hn hn0 hq0 p q W V hδ,hmin]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `deficit_add` -/

section

/-! Exact additivity of the genuine generated deficit whenever the
literal two interval boundaries are related by the global generated
sample kernel. The relation is not a local zero-deficit assumption. -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramClosedIntervalGluedPattern_deficit_add {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
      (gramChronologicalEdgeAt hk a n) a) :
    gramDimensionDeficit (gramClosedIntervalGluedPattern hk a hn p q W V)=
      gramDimensionDeficit (gramMinimalPattern W)+gramDimensionDeficit (gramMinimalPattern V) := by
  have hs : Nat.card (Quotient (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)))=
      Nat.card (Quotient (gramSampleSetoid W.val))+Nat.card (Quotient (gramSampleSetoid V.val))-1 := by
    rw [Nat.card_congr (gramClosedIntervalSampleQuotientEquiv hk a hn hn0 hq0 W.val V.val hclose)]
    exact sharedRootDomain_card _ _
  have hc := gramClosedIntervalCoordinateClasses_card hk a hn W.val V.val
  have hpos : 0 < Nat.card (Quotient (gramSampleSetoid W.val)) := by
    let : Nonempty (Quotient (gramSampleSetoid W.val)) :=
      ⟨Quotient.mk _ (⟨0,hn0⟩ : Fin n)⟩
    exact Nat.card_pos
  have hb : 1 ≤ Nat.card (Quotient (gramSampleSetoid W.val))+
      Nat.card (Quotient (gramSampleSetoid V.val)) := by omega
  unfold gramDimensionDeficit
  change 2*(k : ℤ)+2-
    (2*(Nat.card (Quotient (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val))) : ℤ)+
      (Nat.card (Quotient (gramCoordinateSetoid (gramClosedIntervalGlue hk a hn W.val V.val))) : ℤ))=
    (2*(n : ℤ)+2-(2*(Nat.card (Quotient (gramSampleSetoid W.val)) : ℤ)+
      (Nat.card (Quotient (gramCoordinateSetoid W.val)) : ℤ)))+
    (2*((k-n : ℕ) : ℤ)+2-(2*(Nat.card (Quotient (gramSampleSetoid V.val)) : ℤ)+
      (Nat.card (Quotient (gramCoordinateSetoid V.val)) : ℤ)))
  rw [hs,hc,Nat.cast_sub hb]
  push_cast
  have hkn : (k : ℤ)=(n : ℤ)+((k-n : ℕ) : ℤ) := by omega
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `exact_weight` -/

section

/-! # Exact finite numerical weight of a leading sample attachment

The root sample label belongs to the exterior. Every other local sample
class has an arbitrary label, and the two proper coordinate colorings are
independent. No numerical cross-piece distinctness is imposed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramGeneratedClassLabels {n : ℕ} (P : GramRawPairing n) (d m : ℕ) :=
  (Quotient (gramSampleSetoid P) → Fin m) × GramGeneratedCoordinateClassLabels P d

abbrev GramRootedGeneratedClassLabels {n : ℕ} (P : GramRawPairing n)
    (hn : 0 < n) (d m : ℕ) :=
  ({C : Quotient (gramSampleSetoid P) //
      C ≠ Quotient.mk (gramSampleSetoid P) (⟨0,hn⟩ : Fin n)} → Fin m) ×
    GramGeneratedCoordinateClassLabels P d

noncomputable def gramClosedIntervalGeneratedLabelsEquiv_of_zero_deficit {k n d m : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (W : GramPatternPairing p)
    (hδ : gramDimensionDeficit p=0) (Q : GramRawPairing (k-n)) :
    GramGeneratedClassLabels (gramClosedIntervalGlue hk a hn W.val Q) d m ≃
      GramRootedGeneratedClassLabels W.val hn0 d m × GramGeneratedClassLabels Q d m :=
  (Equiv.prodCongr
    ((gramClosedIntervalSampleLabelsEquiv_of_zero_deficit (m := m)
      hk a hn hn0 hq0 p W hδ Q).trans (sharedRootLabelsEquiv _ _))
    (gramClosedIntervalCoordinateColorsEquiv (d := d) hk a hn W.val Q)).trans
      (Equiv.prodProdProdComm _ _ _ _)

theorem gramGeneratedClassLabels_card {n d m : ℕ} (P : GramRawPairing n) :
    Nat.card (GramGeneratedClassLabels P d m)=
      m^Nat.card (Quotient (gramSampleSetoid P))*
        Nat.card (GramGeneratedCoordinateClassLabels P d) := by
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin]

theorem gramRootedGeneratedClassLabels_card {n d m : ℕ} (P : GramRawPairing n)
    (hn : 0 < n) :
    Nat.card (GramRootedGeneratedClassLabels P hn d m)=
      m^(Nat.card (Quotient (gramSampleSetoid P))-1)*
        Nat.card (GramGeneratedCoordinateClassLabels P d) := by
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,natCard_ne_point]

theorem gramClosedIntervalGeneratedLabels_card_of_zero_deficit {k n d m : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (W : GramPatternPairing p)
    (hδ : gramDimensionDeficit p=0) (Q : GramRawPairing (k-n)) :
    Nat.card (GramGeneratedClassLabels (gramClosedIntervalGlue hk a hn W.val Q) d m)=
      Nat.card (GramRootedGeneratedClassLabels W.val hn0 d m)*
        Nat.card (GramGeneratedClassLabels Q d m) := by
  rw [Nat.card_congr (gramClosedIntervalGeneratedLabelsEquiv_of_zero_deficit
    (d := d) (m := m) hk a hn hn0 hq0 p W hδ Q),Nat.card_prod]

noncomputable def gramGeneratedColorWeight {n : ℕ} (P : GramRawPairing n) (d m : ℕ) : ℝ :=
  (Nat.card (GramGeneratedClassLabels P d m) : ℝ)*(d : ℝ)⁻¹^(2*n)

noncomputable def gramRootedGeneratedColorWeight {n : ℕ} (P : GramRawPairing n)
    (hn : 0 < n) (d m : ℕ) : ℝ :=
  (Nat.card (GramRootedGeneratedClassLabels P hn d m) : ℝ)*(d : ℝ)⁻¹^(2*n)

/-- Exact multiplication of the original d^(-2k) weight after the shared
sample root has been counted once. This also covers d=0 and m=0. -/
theorem gramClosedIntervalGeneratedColorWeight_of_zero_deficit {k n d m : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (W : GramPatternPairing p)
    (hδ : gramDimensionDeficit p=0) (Q : GramRawPairing (k-n)) :
    gramGeneratedColorWeight (gramClosedIntervalGlue hk a hn W.val Q) d m=
      gramRootedGeneratedColorWeight W.val hn0 d m*gramGeneratedColorWeight Q d m := by
  unfold gramGeneratedColorWeight gramRootedGeneratedColorWeight
  rw [gramClosedIntervalGeneratedLabels_card_of_zero_deficit hk a hn hn0 hq0 p W hδ Q,
    Nat.cast_mul]
  have he : 2*k=2*n+2*(k-n) := by omega
  rw [he,pow_add]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `support_degrees` -/

section

/-! # Exact per-piece sample degrees after original interval gluing

Literal edge images and proved injective sample maps retain both endpoint
incidences, including loops. Samples outside a piece's image have degree
zero in that piece. Final statements concern actual generated patterns.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramSampleDegree_eq_sum_edges {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (S : Quotient p.sample) :
    gramSampleDegree p F S=∑i∈F,
      ((if Quotient.mk p.sample i=S then 1 else 0)+
        (if Quotient.mk p.sample (nextIndex i)=S then 1 else 0)) := by
  unfold gramSampleDegree
  rw [←Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem gramSampleDegree_embedding_image {k n : ℕ} (p : GramWickPattern n)
    (r : GramWickPattern k) (f : Fin n ↪ Fin k)
    (s : Quotient p.sample→ Quotient r.sample) (hs : Function.Injective s)
    (hsource : ∀i,Quotient.mk r.sample (f i)=s (Quotient.mk p.sample i))
    (htarget : ∀i,Quotient.mk r.sample (nextIndex (f i))=s (Quotient.mk p.sample (nextIndex i)))
    (F : Finset (Fin n)) (S : Quotient p.sample) :
    gramSampleDegree r (F.image f) (s S)=gramSampleDegree p F S := by
  rw [gramSampleDegree_eq_sum_edges,gramSampleDegree_eq_sum_edges,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [hsource,htarget,hs.eq_iff]
  · exact fun _ _ _ _ h => f.injective h

theorem gramSampleDegree_embedding_image_eq_zero_of_not_mem_range {k n : ℕ}
    (p : GramWickPattern n) (r : GramWickPattern k) (f : Fin n ↪ Fin k)
    (s : Quotient p.sample→ Quotient r.sample)
    (hsource : ∀i,Quotient.mk r.sample (f i)=s (Quotient.mk p.sample i))
    (htarget : ∀i,Quotient.mk r.sample (nextIndex (f i))=s (Quotient.mk p.sample (nextIndex i)))
    (F : Finset (Fin n)) (T : Quotient r.sample) (hT : T∉Set.range s) :
    gramSampleDegree r (F.image f) T=0 := by
  rw [gramSampleDegree_eq_sum_edges,Finset.sum_image]
  · apply Finset.sum_eq_zero
    intro i _
    have h1 : Quotient.mk r.sample (f i)≠T := by
      rw [hsource]
      exact fun h => hT ⟨Quotient.mk p.sample i,h⟩
    have h2 : Quotient.mk r.sample (nextIndex (f i))≠T := by
      rw [htarget]
      exact fun h => hT ⟨Quotient.mk p.sample (nextIndex i),h⟩
    simp only [h1,h2,ite_false,zero_add]
  · exact fun _ _ _ _ h => f.injective h

theorem gramGluedLocalSupport_degree {k n : ℕ} (hk : 0 < k) (a : Fin k)
    (hn : n≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
      (gramChronologicalEdgeAt hk a n) a)
    (F : Finset (Fin n)) (S : Quotient (gramMinimalPattern W).sample) :
    gramSampleDegree (gramClosedIntervalGluedPattern hk a hn p q W V)
      (F.image (gramLocalCyclicEdge hk a hn))
      (gramGluedSampleLocalClass hk a hn W.val V.val hclose S)=
      gramSampleDegree (gramMinimalPattern W) F S := by
  apply gramSampleDegree_embedding_image (gramMinimalPattern W)
    (gramClosedIntervalGluedPattern hk a hn p q W V) (gramLocalCyclicEdge hk a hn)
    (gramGluedSampleLocalClass hk a hn W.val V.val hclose)
    (gramGluedSampleLocalClass_injective hk a hn hn0 hq0 W.val V.val hclose)
  · intro i
    rfl
  · intro i
    exact Quotient.sound (gramLocalCyclicEdge_next_setoid _ hk a hn hclose i)

theorem gramGluedLocalSupport_degree_eq_zero_of_not_mem_range {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n≤ k)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
      (gramChronologicalEdgeAt hk a n) a)
    (F : Finset (Fin n))
    (T : Quotient (gramClosedIntervalGluedPattern hk a hn p q W V).sample)
    (hT : T∉Set.range (gramGluedSampleLocalClass hk a hn W.val V.val hclose)) :
    gramSampleDegree (gramClosedIntervalGluedPattern hk a hn p q W V)
      (F.image (gramLocalCyclicEdge hk a hn)) T=0 := by
  apply gramSampleDegree_embedding_image_eq_zero_of_not_mem_range (gramMinimalPattern W)
    (gramClosedIntervalGluedPattern hk a hn p q W V) (gramLocalCyclicEdge hk a hn)
    (gramGluedSampleLocalClass hk a hn W.val V.val hclose) _ _ F T hT
  · intro i
    rfl
  · intro i
    exact Quotient.sound (gramLocalCyclicEdge_next_setoid _ hk a hn hclose i)

theorem gramGluedExteriorSupport_degree {k n : ℕ} (hk : 0 < k) (a : Fin k)
    (hn : n≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
      (gramChronologicalEdgeAt hk a n) a)
    (F : Finset (Fin (k-n))) (S : Quotient (gramMinimalPattern V).sample) :
    gramSampleDegree (gramClosedIntervalGluedPattern hk a hn p q W V)
      (F.image (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)))
      (gramGluedSampleExteriorClass hk a hn W.val V.val hclose S)=
      gramSampleDegree (gramMinimalPattern V) F S := by
  apply gramSampleDegree_embedding_image (gramMinimalPattern V)
    (gramClosedIntervalGluedPattern hk a hn p q W V)
    (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))
    (gramGluedSampleExteriorClass hk a hn W.val V.val hclose)
    (gramGluedSampleExteriorClass_injective hk a hn hn0 hq0 W.val V.val hclose)
  · intro i
    rfl
  · intro i
    exact Quotient.sound (gramLocalCyclicEdge_next_setoid _ hk
      (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
      (gramLocalInterval_closing_complement (gramClosedIntervalGluedPattern hk a hn p q W V)
        hk a hn hclose) i)

theorem gramGluedExteriorSupport_degree_eq_zero_of_not_mem_range {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n≤ k)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
      (gramChronologicalEdgeAt hk a n) a)
    (F : Finset (Fin (k-n)))
    (T : Quotient (gramClosedIntervalGluedPattern hk a hn p q W V).sample)
    (hT : T∉Set.range (gramGluedSampleExteriorClass hk a hn W.val V.val hclose)) :
    gramSampleDegree (gramClosedIntervalGluedPattern hk a hn p q W V)
      (F.image (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))) T=0 := by
  apply gramSampleDegree_embedding_image_eq_zero_of_not_mem_range (gramMinimalPattern V)
    (gramClosedIntervalGluedPattern hk a hn p q W V)
    (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))
    (gramGluedSampleExteriorClass hk a hn W.val V.val hclose) _ _ F T hT
  · intro i
    rfl
  · intro i
    exact Quotient.sound (gramLocalCyclicEdge_next_setoid _ hk
      (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
      (gramLocalInterval_closing_complement (gramClosedIntervalGluedPattern hk a hn p q W V)
        hk a hn hclose) i)

section
variable {k l : ℕ} (G : GramWickPattern k) (P0 : GramWickPattern l)
variable (ι : Quotient P0.coordinate → Quotient G.coordinate) (φ : Fin l → Fin k)
variable (σ : Quotient P0.sample → Quotient G.sample)
variable (hsupp : ∀ C, coordinateEdgeSupport G (ι C)=(coordinateEdgeSupport P0 C).image φ)
include hsupp

/-- One glued side: a class map `ι` whose supports are the images of the side supports under the
edge map `φ`, with sample map `σ`, carries the sample degrees of each side support. -/
theorem gramSideCoordinateSupport_degree
    (hdeg : ∀ (F : Finset (Fin l)) S, gramSampleDegree G (F.image φ) (σ S)=gramSampleDegree P0 F S)
    (C : Quotient P0.coordinate) (S : Quotient P0.sample) :
    gramSampleDegree G (coordinateEdgeSupport G (ι C)) (σ S)=
      gramSampleDegree P0 (coordinateEdgeSupport P0 C) S := by
  rw [hsupp]
  exact hdeg _ S

/-- Off the image of `σ`, a transported support has degree zero. -/
theorem gramSideCoordinateSupport_degree_eq_zero
    (hzero : ∀ (F : Finset (Fin l)) T, T∉Set.range σ → gramSampleDegree G (F.image φ) T=0)
    (C : Quotient P0.coordinate) (T : Quotient G.sample) (hT : T∉Set.range σ) :
    gramSampleDegree G (coordinateEdgeSupport G (ι C)) T=0 := by
  rw [hsupp]
  exact hzero _ T hT

/-- A transported support has all sample degrees in `{0,2}` exactly when the side support does. -/
theorem gramSideCoordinateSupport_degree_zero_or_two_iff
    (hdeg : ∀ (F : Finset (Fin l)) S, gramSampleDegree G (F.image φ) (σ S)=gramSampleDegree P0 F S)
    (hzero : ∀ (F : Finset (Fin l)) T, T∉Set.range σ → gramSampleDegree G (F.image φ) T=0)
    (C : Quotient P0.coordinate) :
    (∀ T : Quotient G.sample, gramSampleDegree G (coordinateEdgeSupport G (ι C)) T=0 ∨
      gramSampleDegree G (coordinateEdgeSupport G (ι C)) T=2) ↔
    ∀ S : Quotient P0.sample, gramSampleDegree P0 (coordinateEdgeSupport P0 C) S=0 ∨
      gramSampleDegree P0 (coordinateEdgeSupport P0 C) S=2 := by
  constructor
  · intro h S
    simpa only [gramSideCoordinateSupport_degree G P0 ι φ σ hsupp hdeg C S] using h (σ S)
  · intro h T
    by_cases hT : T∈Set.range σ
    · obtain ⟨S,rfl⟩ := hT
      simpa only [gramSideCoordinateSupport_degree G P0 ι φ σ hsupp hdeg C S] using h S
    · exact Or.inl (gramSideCoordinateSupport_degree_eq_zero G P0 ι φ σ hsupp hzero C T hT)

end

end EllipsoidFitting.Graph.CompressedLiftGram

end
