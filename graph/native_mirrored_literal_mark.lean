import graph.positive.rank_one_inverse_error
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import graph.coefficient_contraction
import graph.block.peak_existence
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.adjacent.deletion
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.gaussian.fourier
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.minimal
import graph.actual.centered_collision_survivors

/-!
# Native mirrored literal mark

A reflected collision is a literal native source-right generator
-/

/-! ## `native_mirrored_literal_mark` -/

section

/-! # A reflected collision is a literal native source-right generator -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection
open HorizontalInterval MinimalMarkedWick

noncomputable def literalMarkEquiv {K : ℕ} (ts : Fin K → Quantitative.DerivationTree) :
    LiteralCollisionMark (CorePhysical.Shapes (reverseTrees ts)) ≃ LiteralCollisionMark (CorePhysical.Shapes ts) :=
  Equiv.sumCongr (Equiv.prodCongr (squareEquiv ts) (squareEquiv ts))
    (Equiv.prodCongr (circleEquiv ts) (circleEquiv ts))

/-- Native source-right mark geometry, excluding its prescribed incoming
boundary glue. The first endpoint remains the actual source endpoint. -/
def LiteralCollisionMark.RealizedAtRight {K : ℕ} {τ : Fin K → BipartiteShape}
    (a : LiteralCollisionMark τ) (p : TraceOverlapPattern τ) (lo near source : Fin K) : Prop :=
  match a with
  | .inl (u,v) => u.1=source ∧ lo ≤ v.1 ∧ v.1 < source ∧ p.square.r u v
  | .inr (u,v) => u.1=source ∧ lo ≤ v.1 ∧ v.1 < source ∧ p.circle.r u v ∧
      (u.2≠(τ u.1).left ∨ v.1≠near ∨ v.2≠(τ v.1).right)

theorem literalMarkEquiv_realizedAtRight {K : ℕ}
    (ts : Fin K → Quantitative.DerivationTree) (p : TraceOverlapPattern (CorePhysical.Shapes ts))
    (i n j : Fin K) (a : LiteralCollisionMark (CorePhysical.Shapes (reverseTrees ts)))
    (ha : a.RealizedIn (reflected ts p) i n j) :
    LiteralCollisionMark.RealizedAtRight (literalMarkEquiv ts a) p j.rev n.rev i.rev := by
  cases a with
  | inl z =>
    rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change u=i ∧ i < v ∧ v ≤ j ∧ _ at ha
    change u.rev=i.rev ∧ j.rev ≤ v.rev ∧ v.rev < i.rev ∧ _
    exact ⟨congrArg Fin.rev ha.1,Fin.rev_le_rev.mpr ha.2.2.1,
      Fin.rev_lt_rev.mpr ha.2.1,ha.2.2.2⟩
  | inr z =>
    rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change u=i ∧ i < v ∧ v ≤ j ∧ _ ∧ _ at ha
    change u.rev=i.rev ∧ j.rev ≤ v.rev ∧ v.rev < i.rev ∧ _ ∧ _
    refine ⟨congrArg Fin.rev ha.1,Fin.rev_le_rev.mpr ha.2.2.1,
      Fin.rev_lt_rev.mpr ha.2.1,ha.2.2.2.1,?_⟩
    rcases ha.2.2.2.2 with hbad | hbad | hbad
    · left
      intro he
      apply hbad
      apply (mirrorIso ts u).circle.injective
      exact he.trans (mirrorIso ts u).right.symm
    · right; left
      intro he
      change v.rev=n.rev at he
      apply hbad
      simpa only [Fin.rev_rev] using congrArg Fin.rev he
    · right; right
      intro he
      apply hbad
      apply (mirrorIso ts v).circle.injective
      exact he.trans (mirrorIso ts v).left.symm

/-- Membership is expressed in actual native original occurrence order,
which is exactly what the finite oriented mark decoder records. -/
def NativeMarkMem {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    {C : Type*} {copy : Fin K → C} (M : WithinCopyCollisionMarks (CorePhysical.Shapes ts) copy)
    (a : LiteralCollisionMark (CorePhysical.Shapes (reverseTrees ts))) : Prop :=
  match a with
  | .inl (u,v) => (squareEquiv ts u,squareEquiv ts v) ∈ M.square
  | .inr (u,v) => (circleEquiv ts u,circleEquiv ts v) ∈ M.circle

/-- Realization of the stored native pair makes the same actual reflected
collision nonfresh on any refined quotient in which the generators hold. -/
theorem reflected_nonfresh_of_native_mark {K : ℕ}
    (ts : Fin K → Quantitative.DerivationTree) (p p0 : TraceOverlapPattern (CorePhysical.Shapes ts))
    {C : Type*} {copy : Fin K → C} (M : WithinCopyCollisionMarks (CorePhysical.Shapes ts) copy)
    (hM : M.Realized p0) (i n j : Fin K)
    (a : LiteralCollisionMark (CorePhysical.Shapes (reverseTrees ts)))
    (ha : a.RealizedIn (reflected ts p) i n j) (hmem : NativeMarkMem ts M a) :
    IntervalNonfresh (reflected ts p0) i n j := by
  cases a with
  | inl z =>
    rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change u=i ∧ i < v ∧ v ≤ j ∧ _ at ha
    obtain ⟨rfl,hi,hj,_⟩ := ha
    exact ⟨v,hi,hj,Or.inl ⟨a,b,hM.1 _ hmem⟩⟩
  | inr z =>
    rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change u=i ∧ i < v ∧ v ≤ j ∧ _ ∧ _ at ha
    obtain ⟨rfl,hi,hj,_,hbad⟩ := ha
    exact ⟨v,hi,hj,Or.inr ⟨a,b,hM.2 _ hmem,hbad⟩⟩

/-- The genuine generated minimal quotient has an actual S step in the
native source-right interval. The finite mark family only needs to store
the one chosen native literal pair from the reflected actual labels. -/
theorem minimal_marked_mirrored_interval_has_S {K d m : ℕ}
    (ts : Fin K → Quantitative.DerivationTree) (hd : 0 < d)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) (W : OverlapWickWitness l.pattern)
    {C : Type*} {copy : Fin K → C} (M : WithinCopyCollisionMarks (CorePhysical.Shapes ts) copy)
    (hM : M.Realized l.pattern) (start n : ℕ) (hend : start+n+1 < K)
    (L : IntervalLabeling (reverseTrees ts) (labeling ts l) start n hend)
    (a : LiteralCollisionMark (CorePhysical.Shapes (reverseTrees ts)))
    (ha : a.RealizedIn (reflected ts l.pattern) (sourceBlock start n hend)
      (firstBlock start n hend) (lastBlock start n hend))
    (hmem : NativeMarkMem ts M a)
    (hsupported : ¬L.labels.BacktracksHead ∨
      ∃ x : FourierSlotOccurrence (CorePhysical.Shapes ts),
        (x.1.1=(sourceBlock start n hend).rev ∨ x.1.1=(firstBlock start n hend).rev) ∧
          (W.mate x).1.1≠(sourceBlock start n hend).rev ∧
          (W.mate x).1.1≠(firstBlock start n hend).rev) :
    ∃ s : Fin K, (lastBlock start n hend).rev ≤ s ∧
      s ≤ (sourceBlock start n hend).rev ∧ MiddleBlockStep (pattern W M hM) s := by
  have href := pattern_le_original W M hM
  exact refined_mirrored_interval_has_S ts hd l W (pattern W M hM) (MinimalMarkedWick.witness W M hM)
    href.1 href.2 (MinimalMarkedWick.witness_mate W M hM) start n hend L
    (reflected_nonfresh_of_native_mark ts l.pattern (pattern W M hM) M
      (marks_realized_pattern W M hM) _ _ _ a ha hmem) hsupported

end EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection

end
