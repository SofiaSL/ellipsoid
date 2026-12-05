import graph.offdiag.gram.active_sample_support

/-!
# Pairing fiber uniqueness

This module collects the following parts, each in its own section:

- `forest_support`: Even support is determined by its non-discovery edges
- `even_support_cut`: Exact even-support cut localization in the original sample multigraph
-/

/-! ## `forest_support` -/

section

/-! # Even support is determined by its non-discovery edges

The actual chronological tree has a leaf of maximal first rank in every
nonempty selected edge set. Hence its incidence kernel is trivial. Applying
this to the difference of two even support indicators reconstructs all tree
edges from the non-tree edges, with no graph decoder hypothesis.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- A circulation supported on actual discovery edges is identically zero.
The proof uses literal cyclic endpoints and their proved strict first ranks. -/
theorem gramDiscoveryTree_weight_kernel {k : ℕ} (p : GramWickPattern k)
    (w : Fin k → ZMod 2)
    (htree : ∀ e,w e≠0 → e∈gramDiscoveryTreeEdges p)
    (hboundary : ∀ S : Quotient p.sample,∑ e : Fin k,w e*gramEdgeIncidence p e S=0) :
    ∀ e,w e=0 := by
  intro a
  by_contra hwa
  let F : Finset (Fin k) := Finset.univ.filter (fun e => w e≠0)
  let rank : Fin k → ℕ := fun e =>
    (gramSampleFirst p (Quotient.mk p.sample (nextIndex e))).val
  have hF : F.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwa⟩⟩
  obtain ⟨e,he,hmax⟩ := F.exists_max_image rank hF
  have hwe : w e≠0 := (Finset.mem_filter.mp he).2
  have heT := htree e hwe
  let S := Quotient.mk p.sample (nextIndex e)
  have hsource : Quotient.mk p.sample e≠S := by
    intro h
    have hr := gramDiscoveryTree_rank_lt p e heT
    exact (ne_of_lt hr) (congrArg (fun C => (gramSampleFirst p C).val) h)
  have hother (f : Fin k) (hfe : f≠e) : w f*gramEdgeIncidence p f S=0 := by
    by_cases hw : w f=0
    · simp only [hw,zero_mul]
    have hfT := htree f hw
    have hfF : f∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
    have hs : Quotient.mk p.sample f≠S := by
      intro h
      have hr := gramDiscoveryTree_rank_lt p f hfT
      rw [h] at hr
      have hm : (gramSampleFirst p (Quotient.mk p.sample (nextIndex f))).val≤
          (gramSampleFirst p S).val := hmax f hfF
      exact (not_lt_of_ge hm) hr
    have ht : Quotient.mk p.sample (nextIndex f)≠S := by
      intro h
      exact hfe (gramDiscoveryTree_target_injective p hfT heT h)
    simp only [gramEdgeIncidence,hs,ht,ite_false,zero_add,mul_zero]
  have hsum : (∑ f : Fin k,w f*gramEdgeIncidence p f S)=w e := by
    calc
      _=w e*gramEdgeIncidence p e S :=
        Finset.sum_eq_single e (fun f _ hfe => hother f hfe) (by simp)
      _=w e := by
        have ht : Quotient.mk p.sample (nextIndex e)=S := rfl
        simp only [gramEdgeIncidence,hsource,ht,ite_false,ite_true,zero_add,mul_one]
  have hz := hboundary S
  rw [hsum] at hz
  exact hwe hz

/-- Two even supports agree everywhere if they agree off the actual
chronological discovery tree. Loops and repeated sample labels are allowed. -/
theorem gram_even_support_eq_of_nonTree_agreement {k : ℕ} (p : GramWickPattern k)
    (F G : Finset (Fin k))
    (hF : ∀ S : Quotient p.sample,gramSupportBoundary p F S=0)
    (hG : ∀ S : Quotient p.sample,gramSupportBoundary p G S=0)
    (houtside : ∀ e,e∉gramDiscoveryTreeEdges p → (e∈F ↔ e∈G)) : F=G := by
  let w : Fin k → ZMod 2 := fun e =>
    (if e∈F then 1 else 0)-(if e∈G then 1 else 0)
  have htree : ∀ e,w e≠0 → e∈gramDiscoveryTreeEdges p := by
    intro e hw
    by_contra he
    have hi := houtside e he
    by_cases hf : e∈F
    · have hg := hi.mp hf
      simp only [w,hf,hg,ite_true,sub_self,ne_eq,not_true_eq_false] at hw
    · have hg : e∉G := fun hg => hf (hi.mpr hg)
      simp only [w,hf,hg,ite_false,sub_self,ne_eq,not_true_eq_false] at hw
  have hboundary : ∀ S : Quotient p.sample,∑ e : Fin k,w e*gramEdgeIncidence p e S=0 := by
    intro S
    change (∑ e : Fin k,((if e∈F then 1 else 0)-(if e∈G then 1 else 0))*
      gramEdgeIncidence p e S)=0
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    change gramSupportBoundary p F S-gramSupportBoundary p G S=0
    rw [hF S,hG S,sub_self]
  have hw := gramDiscoveryTree_weight_kernel p w htree hboundary
  apply Finset.ext
  intro e
  by_cases hf : e∈F
  · by_cases hg : e∈G
    · simp only [hf,hg]
    · have hh := hw e
      norm_num [w,hf,hg] at hh
  · by_cases hg : e∈G
    · have hh := hw e
      norm_num [w,hf,hg] at hh
    · simp only [hf,hg]

theorem gram_even_support_eq_of_nonTree_eq {k : ℕ} (p : GramWickPattern k)
    (F G : Finset (Fin k))
    (hF : ∀ S : Quotient p.sample,gramSupportBoundary p F S=0)
    (hG : ∀ S : Quotient p.sample,gramSupportBoundary p G S=0)
    (heq : F\gramDiscoveryTreeEdges p=G\gramDiscoveryTreeEdges p) : F=G := by
  apply gram_even_support_eq_of_nonTree_agreement p F G hF hG
  intro e he
  have hh := Finset.ext_iff.mp heq e
  simpa only [Finset.mem_sdiff,he,not_false_eq_true,and_true] using hh

/-- Actual coordinate classes with the same non-tree EDGE support have the
same full physical edge support. No zero-deficit hypothesis is required. -/
theorem gramCoordinateSupport_eq_of_nonTree_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C D : Quotient p.coordinate)
    (heq : coordinateEdgeSupport p C\gramDiscoveryTreeEdges p=
      coordinateEdgeSupport p D\gramDiscoveryTreeEdges p) :
    coordinateEdgeSupport p C=coordinateEdgeSupport p D :=
  gram_even_support_eq_of_nonTree_eq p _ _ (gramCoordinateSupport_boundary_zero p W C)
    (gramCoordinateSupport_boundary_zero p W D) heq

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `even_support_cut` -/

section

/-! # Exact even-support cut localization in the original sample multigraph

A loop has two endpoints, hence never crosses a cut. An even support cannot
have exactly one crossing edge. If all non-discovery endpoints are outside
a cut component and at most one support edge crosses, that component is
empty of support. These are literal original edges and sample classes.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance supportCutQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end
