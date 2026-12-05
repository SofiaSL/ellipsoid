import graph.polynomial.spectral_escape
import graph.reference.marked_strata_count
import graph.native_mirrored_literal_mark
import graph.actual.wick_finite_label_realization
import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.block.peak_existence
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.coefficient_contraction
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.core.prefix_supported_streams
import graph.cycle_ownership
import graph.square.endpoint_balance
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.unrestricted_wick_pairing_count
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.cut.partition
import graph.finite.exceptional_count
import graph.partial_matching_contraction
import graph.regular.wick_partition
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import graph.core.square
import graph.core.circle
import graph.core.exceptional_encoding
import Mathlib.Data.Fintype.Vector
import graph.variance.seminorm
import Mathlib.Data.Finset.Sort
import graph.counting
import Mathlib.Algebra.Order.Chebyshev
import graph.proper.correction
import graph.sparse
import graph.critical.repeated_circle_completion
import graph.critical.zero_circle_root
import graph.parent_pairs
import Mathlib.Algebra.CharP.Two
import graph.block.closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import graph.defect_port_cut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import graph.exceptional.square_excess
import graph.minimal
import graph.critical.boundary
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Complex.ExponentialBounds
import graph.reference.global_weighted_mass
import graph.walk_bridge_single_excursion
import graph.low
import quantitative.polynomial
import graph.polynomial.collision.critical_fourth
import graph.overlap.reflection_steps
import graph.gaussian.fourier
import graph.rectangular_collision_intervals
import graph.positive.rank_one_inverse_error
import graph.polynomial.horizontal.chain

/-!
# Chain pairs

This module collects the following parts, each in its own section:

- `chain_deficit`: Dimension deficit after gluing consecutive factors into horizontal chains
- `chain_layout`: Exceptional quotient incidences in the native four-copy horizontal layout
- `chain_pairs`: Exact matching of regular Fourier components of the eight horizontal graphs
-/

/-! ## `chain_deficit` -/

section

/-! # Dimension deficit after gluing consecutive factors into horizontal chains

Each group owns one occurrence of each square or circle label it uses.
At a trace boundary inside a group the right circle has an existing
representative at the following left circle. Thus the number of distinct
circle incidences loses the entire interior trace-length term. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative CorePhysical

variable {O Q G : Type} [Fintype O] [Fintype Q] [Fintype G]

/-- Groups that contain the given quotient vertex. -/
noncomputable def vertexGroups (q : O → Q) (g : O → G) (z : Q) : Finset G :=
  (Finset.univ.filter (fun x => q x = z)).image g

omit [Fintype Q] [Fintype G] in
theorem mem_vertexGroups (q : O → Q) (g : O → G) (z : Q) (a : G) :
    a ∈ vertexGroups q g z ↔ ∃ x, q x = z ∧ g x = a := by simp [vertexGroups]

omit [Fintype G] in
private theorem groupCount_le_cover (q : O → Q) (g : O → G) (s : Finset O)
    (hc : ∀ x, ∃ y ∈ s, q y = q x ∧ g y = g x) :
    ∑ z, (vertexGroups q g z).card ≤ s.card := by
  let V := Σ z, vertexGroups q g z
  let f : s → V := fun x => ⟨q x, g x, (mem_vertexGroups ..).mpr ⟨x,rfl,rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨z,a,ha⟩
    obtain ⟨x,rfl,rfl⟩ := (mem_vertexGroups ..).mp ha
    obtain ⟨y,hy,hq,hg⟩ := hc x
    exact ⟨⟨y,hy⟩,Sigma.ext hq (by
      exact Subtype.heq_iff_coe_eq (by
        change ∀ t, t ∈ vertexGroups q g (q y) ↔ t ∈ vertexGroups q g (q x)
        simp only [hq,iff_self,implies_true]) |>.2 hg)⟩
  simpa only [V,Fintype.card_sigma,Fintype.card_coe] using Fintype.card_le_of_surjective f hf

/-- Count incidences with vertices present in at least three distinct groups. -/
noncomputable def exceptionalGroupCount (q : O → Q) (g : O → G) : ℕ :=
  ∑ z, if 3 ≤ (vertexGroups q g z).card then (vertexGroups q g z).card else 0

omit [Fintype G] in
private theorem exceptionalGroupCount_budget (q : O → Q) (g : O → G)
    (hr : ∀ z, 2 ≤ (vertexGroups q g z).card) :
    exceptionalGroupCount q g + 6*Fintype.card Q ≤ 3*(∑ z, (vertexGroups q g z).card) := by
  unfold exceptionalGroupCount
  rw [←show (∑ _z : Q, 6) = 6*Fintype.card Q by simp [Nat.mul_comm],
    ←Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => by split_ifs <;> have := hr z <;> omega

variable {k : ℕ} {ts : Fin k → DerivationTree}

noncomputable def groupChanges {A : Type} (g : Fin k → A) : Finset (Fin k) :=
  Finset.univ.filter (fun i => g i ≠ g (nextIndex i))

private theorem circleCount_le_groupChanges {A : Type} [Fintype A] (g : Fin k → A)
    (p : TraceOverlapPattern (Shapes ts)) :
    ∑ z, (vertexGroups (Quotient.mk p.circle) (fun x => g x.1) z).card ≤
      2*(∑ i, (ts i).cost) + (groupChanges g).card := by
  let keep := Finset.univ.filter (fun x : CircleOccurrence (Shapes ts) =>
    x.2 ≠ (Shapes ts x.1).right ∨ x.1 ∈ groupChanges g)
  have h := groupCount_le_cover (Quotient.mk p.circle) (fun x => g x.1) keep (by
    rintro ⟨i,c⟩
    by_cases h : c ≠ (Shapes ts i).right ∨ i ∈ groupChanges g
    · exact ⟨⟨i,c⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl,rfl⟩
    · obtain ⟨hR,hg⟩ := not_or.mp h
      have he := of_not_not hR
      subst c
      refine ⟨⟨nextIndex i,(Shapes ts (nextIndex i)).left⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Or.inl ?_⟩,(Quotient.sound (p.trace_boundary i)).symm,?_⟩
      · intro hbad
        have he : (0:ℕ) = 1 := congrArg Fin.val hbad
        omega
      · by_contra hne
        exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hne⟩))
  apply h.trans
  have hcard : keep.card =
      ∑ i, ((Finset.univ : Finset (Fin (Shapes ts i).circles)).filter
        (fun v => v ≠ (Shapes ts i).right ∨ i ∈ groupChanges g)).card := by
    simp only [keep,Finset.card_filter,Fintype.sum_sigma]
  rw [hcard]
  have point (i : Fin k) : ((Finset.univ : Finset (Fin (Shapes ts i).circles)).filter
        (fun v => v ≠ (Shapes ts i).right ∨ i ∈ groupChanges g)).card =
      2*(ts i).cost + (if i ∈ groupChanges g then 1 else 0) := by
    by_cases hi : i ∈ groupChanges g
    · simp only [hi,or_true,Finset.filter_true,Finset.card_univ,Fintype.card_fin,ite_true]
      exact Cactus.encode_circles (ts i)
    · simp only [hi,or_false,ite_false,Nat.add_zero]
      rw [Finset.filter_ne',Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [Finset.card_univ,Fintype.card_fin]
      change (Cactus.encode (ts i)).toShape.circles-1 = _
      rw [Cactus.encode_circles]
      omega
  simp_rw [point]
  simp [Finset.sum_add_distrib,Finset.mul_sum]

/-- A nonzero Wick coordinate must leave any group that is injective on rows. -/
theorem two_group_appearances {A : Type} [Fintype A] (g : Fin k → A)
    (p : TraceOverlapPattern (Shapes ts)) (d : ℕ) (hm : overlapMoment d p ≠ 0)
    (hrow : ∀ (x y : SquareOccurrence (Shapes ts)), g x.1 = g y.1 → p.square.r x y → x=y) :
    (∀ z, 2 ≤ (vertexGroups (Quotient.mk p.square) (fun x => g x.1) z).card) ∧
    (∀ z, 2 ≤ (vertexGroups (Quotient.mk p.circle) (fun x => g x.1) z).card) := by
  have hg (i : Fin k) (a : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
      (ha : 0 < (Shapes ts i).index a c) :
      ∃ j, g j ≠ g i ∧ (g j ∈ vertexGroups (Quotient.mk p.square) (fun x => g x.1) (Quotient.mk _ ⟨i,a⟩)) ∧
        g j ∈ vertexGroups (Quotient.mk p.circle) (fun x => g x.1) (Quotient.mk _ ⟨i,c⟩) := by
    obtain ⟨j,hj,b,v,_,hs,hc⟩ := active_coordinate_repeats d p (fun t => Cactus.encode_index_le_two (ts t)) hm i a c ha
    exact ⟨j,fun he => hj (congrArg Sigma.fst (hrow _ _ he (Quotient.exact hs))),
      (mem_vertexGroups ..).mpr ⟨⟨j,b⟩,hs,rfl⟩,(mem_vertexGroups ..).mpr ⟨⟨j,v⟩,hc,rfl⟩⟩
  constructor
  · intro z
    induction z using Quotient.inductionOn with
    | _ x =>
      obtain ⟨i,a⟩ := x
      have hb : (∑ c, (Shapes ts i).index a c) = 4 := Cactus.encode_row_sum (ts i) a
      obtain ⟨c,_,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ c, (Shapes ts i).index a c) ≠ 0 by omega)
      obtain ⟨j,hj,hs,_⟩ := hg i a c (Nat.pos_of_ne_zero hc)
      exact two_le_card_of_mem_ne hs ((mem_vertexGroups ..).mpr ⟨⟨i,a⟩,rfl,rfl⟩) hj
  · intro z
    induction z using Quotient.inductionOn with
    | _ x =>
      obtain ⟨i,c⟩ := x
      have hb := encoded_circle_column_sum ts i c
      have hn : (∑ a, (Shapes ts i).index a c) ≠ 0 := by rw [hb]; split_ifs <;> decide
      obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      obtain ⟨j,hj,_,hc⟩ := hg i a c (Nat.pos_of_ne_zero ha)
      exact two_le_card_of_mem_ne hc ((mem_vertexGroups ..).mpr ⟨⟨i,c⟩,rfl,rfl⟩) hj

/-- Every occurrence in a triple-or-larger group class is paid at once.
Only boundaries between different groups enter the cost. -/
theorem chain_group_deficit {A : Type} [Fintype A] (g : Fin k → A)
    (p : TraceOverlapPattern (Shapes ts)) (d : ℕ) (hm : overlapMoment d p ≠ 0)
    (hrow : ∀ (x y : SquareOccurrence (Shapes ts)), g x.1 = g y.1 → p.square.r x y → x=y) :
    (2*(exceptionalGroupCount (Quotient.mk p.square) (fun x => g x.1) : ℤ) +
      exceptionalGroupCount (Quotient.mk p.circle) (fun x => g x.1)) ≤
      3*(2*dimensionDeficit ts p + (groupChanges g).card - 2) := by
  obtain ⟨hs,hc⟩ := two_group_appearances g p d hm hrow
  have h₁ := exceptionalGroupCount_budget _ _ hs
  have h₂ := exceptionalGroupCount_budget _ _ hc
  have hR := groupCount_le_cover (Quotient.mk p.square) (fun x => g x.1) Finset.univ
    (fun x => ⟨x,Finset.mem_univ _,rfl,rfl⟩)
  rw [Finset.card_univ,←Nat.card_eq_fintype_card,square_occurrence_card_eq_total_cost] at hR
  have hC := circleCount_le_groupChanges g p
  simp only [←Nat.card_eq_fintype_card] at h₁ h₂
  unfold dimensionDeficit
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `chain_layout` -/

section

/-! # Exceptional quotient incidences in the native four-copy horizontal layout

The chronological word changes between a source and its full tail at most
twice per copy. Row injectivity and the dimension deficit therefore bound all
exceptional incidences independently of the number and sizes of the trees. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
theorem successor_in_copy {c n : ℕ} (i : Fin c) (j : Fin (n+2)) (hj : j.val+1< n+2) :
    nextIndex (finProdFinEquiv (i,j)) = finProdFinEquiv (i,(⟨j.val+1,hj⟩ : Fin (n+2))) := by
  apply Fin.ext
  change (j.val+(n+2)*i.val+1)%(c*(n+2)) = j.val+1+(n+2)*i.val
  rw [Nat.mod_eq_of_lt]
  · omega
  · have hi := Nat.mul_le_mul_right (n+2) i.isLt
    rw [Nat.succ_mul] at hi
    rw [Nat.mul_comm (n+2) i.val]
    omega

/-- At most two chronological transitions occur in each copy, including
its boundary with the next copy and the unique interior source-tail interface. -/
theorem horizontalChainGroup_changes {c n : ℕ} (flip : Fin c → Bool) :
    (groupChanges (horizontalChainGroup (n:=n) flip)).card ≤ 2*c := by
  let edge (x : Fin c × Bool) : Fin (c*(n+2)) :=
    finProdFinEquiv (x.1,
      if x.2 then Fin.last (n+1) else if flip x.1 then ⟨n,by omega⟩ else 0)
  have hsub : groupChanges (horizontalChainGroup (n:=n) flip) ⊆ Finset.univ.image edge := by
    intro a ha
    have hh : horizontalChainGroup flip a ≠ horizontalChainGroup flip (nextIndex a) := by
      simpa only [groupChanges,Finset.mem_filter,Finset.mem_univ,true_and] using ha
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
    by_cases hlast : j.val = n+1
    · refine Finset.mem_image.mpr ⟨(i,true),Finset.mem_univ _,?_⟩
      have he : j=Fin.last (n+1) := Fin.ext hlast
      simp [edge,he]
    have hj : j.val+1 < n+2 := by have := j.isLt; omega
    let z : Fin (n+2) := ⟨j.val+1,hj⟩
    rw [successor_in_copy i j hj] at hh
    unfold horizontalChainGroup at hh
    simp only [Equiv.symm_apply_apply] at hh
    refine Finset.mem_image.mpr ⟨(i,false),Finset.mem_univ _,?_⟩
    change finProdFinEquiv (i, if flip i then ⟨n,by omega⟩ else 0) = finProdFinEquiv (i,j)
    congr 2
    cases hflip : flip i
    · simp only [hflip,Bool.false_eq_true,ite_false] at hh ⊢
      by_contra he
      have hz : z ≠ 0 := fun h => by have := congrArg Fin.val h; change j.val+1=0 at this; omega
      exact hh (by simp [Ne.symm he, show (⟨j.val+1,hj⟩ : Fin (n+2)) ≠ 0 from hz])
    · simp only [hflip,ite_true] at hh ⊢
      apply Fin.ext
      by_contra he
      change n ≠ j.val at he
      have hkeep : j.rev ≠ 0 := fun h => by
        have hh := congrArg Fin.val h; change n+2-(j.val+1)=0 at hh; omega
      have hnext : z.rev ≠ 0 := fun h => by
        have hh := congrArg Fin.val h; change n+2-(j.val+1+1)=0 at hh; omega
      exact hh (by simp [hkeep,show (⟨j.val+1,hj⟩ : Fin (n+2)).rev ≠ 0 from hnext])
  calc
    _ ≤ (Finset.univ.image edge).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin c × Bool)).card := Finset.card_image_le
    _ = 2*c := by simp [Nat.mul_comm]

namespace CorePhysical
open Quantitative ActualMixedCollision _root_.EllipsoidFitting.Graph.HorizontalJoin HorizontalChainMoments

/-- In a nonzero native horizontal fourth-moment summand, all square and
circle incidences shared by three or more source/tail groups consume at
most six times the dimension deficit plus eighteen. -/
theorem collisionFourthTerm_exceptional_group_bound {n d m : ℕ} (hd : 0< d) {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (h : collisionFourthTerm d m C X ≠ 0) :
    let g := horizontalChainGroup (n:=n) (alternatingFlip 2)
    (2*(exceptionalGroupCount (Quotient.mk X.pattern.square) (fun x => g x.1) : ℤ) +
      exceptionalGroupCount (Quotient.mk X.pattern.circle) (fun x => g x.1)) ≤
      6*dimensionDeficit X.trees X.pattern + 18 := by
  intro g
  dsimp only [collisionFourthTerm] at h
  split_ifs at h with hs
  · have he := chain_group_deficit (ts:=X.trees) g X.pattern d (overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness)
      (fun x y hg hr => recoveredPatternSector_chain_row hs.1 x y hg (Quotient.sound hr))
    have hchanges : (groupChanges g).card ≤ 8 := horizontalChainGroup_changes (alternatingFlip 2)
    apply he.trans
    omega
  · exact False.elim (h rfl)

end CorePhysical
end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `chain_pairs` -/

section

/-! # Exact matching of regular Fourier components of the eight horizontal graphs

In any surviving sector, a Wick mate has a different source-or-tail group.
The two appearances of a regular row or column therefore determine the other
group along every incident slot. After the exceptional vertices are cut, all
vertices of a connected component have the same pair of groups. Their
Fourier multiplicities agree at every coordinate in the two groups. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision

variable {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree} {flip centered : Fin c → Bool}
variable {p : TraceOverlapPattern (CorePhysical.Shapes ts)}

abbrev ChainVertex (p : TraceOverlapPattern (CorePhysical.Shapes ts)) :=
  Quotient p.square ⊕ Quotient p.circle

abbrev chainRow (a : FourierSlotOccurrence (CorePhysical.Shapes ts)) :=
  Quotient.mk p.square ⟨a.1.1,a.1.2.1⟩
abbrev chainColumn (a : FourierSlotOccurrence (CorePhysical.Shapes ts)) :=
  Quotient.mk p.circle ⟨a.1.1,a.1.2.2⟩

noncomputable def chainVertexGroups (flip : Fin c → Bool) :
    ChainVertex p → Finset (Fin c × Bool)
  | .inl s => vertexGroups (Quotient.mk p.square) (fun a => horizontalChainGroup flip a.1) s
  | .inr t => vertexGroups (Quotient.mk p.circle) (fun a => horizontalChainGroup flip a.1) t

abbrev chainSlotGroup (flip : Fin c → Bool) (a : FourierSlotOccurrence (CorePhysical.Shapes ts)) :=
  horizontalChainGroup flip a.1.1

private theorem slot_groups (a : FourierSlotOccurrence (CorePhysical.Shapes ts)) :
    chainSlotGroup flip a ∈ chainVertexGroups flip (.inl (chainRow (p:=p) a)) ∧
      chainSlotGroup flip a ∈ chainVertexGroups flip (.inr (chainColumn (p:=p) a)) :=
  ⟨(mem_vertexGroups ..).mpr ⟨_,rfl,rfl⟩,(mem_vertexGroups ..).mpr ⟨_,rfl,rfl⟩⟩

/-- Either regular endpoint determines the partner of the entire slot. -/
theorem chainSlot_regular_groups (h : recoveredPatternSector ts centered flip p)
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (CorePhysical.Shapes ts))
    (v : ChainVertex p) (hv : v = .inl (chainRow a) ∨ v = .inr (chainColumn a))
    (hreg : (chainVertexGroups flip v).card ≤ 2) :
    chainVertexGroups flip v = {chainSlotGroup flip a, chainSlotGroup flip (W.mate a)} := by
  have hm := recoveredPatternSector_mate_group_ne h W a
  have hp := slot_groups (p:=p) (flip:=flip) a
  have hp' := slot_groups (p:=p) (flip:=flip) (W.mate a)
  have hs : chainRow (p:=p) (W.mate a) = chainRow a := W.mate_square_class a
  have hc : chainColumn (p:=p) (W.mate a) = chainColumn a := W.mate_circle_class a
  rw [hs,hc] at hp'
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · rcases hv with rfl | rfl
    · exact Finset.insert_subset hp.1 (Finset.singleton_subset_iff.mpr hp'.1)
    · exact Finset.insert_subset hp.2 (Finset.singleton_subset_iff.mpr hp'.2)
  · simpa only [Finset.card_pair (Ne.symm hm)] using hreg

/-- An active edge of the quotient graph away from exceptional vertices. -/
def ChainRegularStep (flip : Fin c → Bool) (x y : ChainVertex p) : Prop :=
  (chainVertexGroups flip x).card ≤ 2 ∧ (chainVertexGroups flip y).card ≤ 2 ∧
    ∃ a : FourierSlotOccurrence (CorePhysical.Shapes ts),
      (x = .inl (chainRow a) ∧ y = .inr (chainColumn a)) ∨
      (y = .inl (chainRow a) ∧ x = .inr (chainColumn a))

/-- Every vertex of a regular connected component belongs to the same groups.
This includes paths through the internal trace joins of an entire tail. -/
theorem chain_component_same_groups (h : recoveredPatternSector ts centered flip p)
    (W : OverlapWickWitness p) {x y : ChainVertex p}
    (hxy : Relation.ReflTransGen (ChainRegularStep flip) x y) :
    chainVertexGroups flip x = chainVertexGroups flip y := by
  induction hxy with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨hx,hy,a, h | h⟩ := hstep
    · exact ih.trans ((chainSlot_regular_groups ‹recoveredPatternSector ..› W a _ (Or.inl h.1) hx).trans
        (chainSlot_regular_groups ‹recoveredPatternSector ..› W a _ (Or.inr h.2) hy).symm)
    · exact ih.trans ((chainSlot_regular_groups ‹recoveredPatternSector ..› W a _ (Or.inr h.2) hx).trans
        (chainSlot_regular_groups ‹recoveredPatternSector ..› W a _ (Or.inl h.1) hy).symm)

/-- Actual Hermite slots over a fixed coordinate in a single source or complete tail. -/
abbrev ChainCoordinateSlots (flip : Fin c → Bool) (u : Fin c × Bool)
    (s : Quotient p.square) (t : Quotient p.circle) :=
  {a : FourierSlotOccurrence (CorePhysical.Shapes ts) //
    chainSlotGroup flip a = u ∧ chainRow (p:=p) a = s ∧ chainColumn (p:=p) a = t}

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
