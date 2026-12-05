import graph.cycle_ownership
import graph.square.endpoint_balance
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.overlap.dimension_bound
import graph.overlap.rough_count
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.unrestricted_wick_pairing_count
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.cut.partition
import graph.finite.exceptional_count
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.regular.wick_partition
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import graph.labeling_isomorphism
import graph.horizontal.scaling
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Seminorm

- `seminorm`
-/

/-! ## `seminorm` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VarianceSeminorm
open Quantitative ProperRecursion IsomorphismReduction

noncomputable def weightedVector {α : Type*} (s : Finset α) (w : α → ℝ)
    (f : α →₀ ℝ) : EuclideanSpace ℝ s :=
  WithLp.toLp 2 (fun a=>Real.sqrt (w a.val)*f a.val)

theorem weightedVector_norm_sq {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀a,0≤ w a) (f : α →₀ ℝ) (hf : f.support⊆s) :
    ‖weightedVector s w f‖^2=f.sum (fun a x=>w a*x^2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [weightedVector,WithLp.ofLp_toLp,mul_pow,Real.sq_sqrt (hw _)]
  exact (Finset.sum_coe_sort s (fun a=>w a*f a^2)).trans
    (Finsupp.sum_of_support_subset f hf (fun a x=>w a*x^2) (by simp)).symm

theorem weightedVector_add {α : Type*} (s : Finset α) (w : α → ℝ)
    (f g : α →₀ ℝ) :
    weightedVector s w (f+g)=weightedVector s w f+weightedVector s w g := by
  ext a
  simp only [weightedVector,WithLp.ofLp_toLp,Finsupp.add_apply]
  exact mul_add _ _ _

theorem leadingVariance_sqrt_add_le {γ : ℝ} (hγ : 0≤γ)
    (f g : DerivationTree →₀ ℝ) :
    Real.sqrt (leadingVariance γ (f+g))≤
      Real.sqrt (leadingVariance γ f)+Real.sqrt (leadingVariance γ g) := by
  let F:=Finsupp.mapDomain Cactus.graphClass f
  let G:=Finsupp.mapDomain Cactus.graphClass g
  let S:=F.support∪G.support
  let w:=Cactus.classWeight γ
  have hw : ∀a,0≤ w a := Cactus.classWeight_nonneg hγ
  have hF : F.support⊆S := Finset.subset_union_left
  have hG : G.support⊆S := Finset.subset_union_right
  have hFG : (F+G).support⊆S := Finsupp.support_add
  have hv (u : Cactus.GraphClass →₀ ℝ) (hu : u.support⊆S) :
      Real.sqrt (u.sum (fun a x=>w a*x^2))=‖weightedVector S w u‖ := by
    rw [←weightedVector_norm_sq S w hw u hu,Real.sqrt_sq (norm_nonneg _)]
  rw [leadingVariance_eq_classSum,leadingVariance_eq_classSum,leadingVariance_eq_classSum,
    Finsupp.mapDomain_add]
  change Real.sqrt ((F+G).sum (fun a x=>w a*x^2))≤
    Real.sqrt (F.sum (fun a x=>w a*x^2))+Real.sqrt (G.sum (fun a x=>w a*x^2))
  rw [hv (F+G) hFG,hv F hF,hv G hG,weightedVector_add]
  exact norm_add_le _ _

theorem leadingVariance_sqrt_smul (γ c : ℝ) (f : DerivationTree →₀ ℝ) :
    Real.sqrt (leadingVariance γ (c • f))=|c| * Real.sqrt (leadingVariance γ f) := by
  rw [leadingVariance_smul,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq_eq_abs]

theorem leadingVariance_sqrt_sum_le {ι : Type*} (s : Finset ι) {γ : ℝ} (hγ : 0≤γ)
    (f : ι → DerivationTree →₀ ℝ) :
    Real.sqrt (leadingVariance γ (∑i∈s,f i))≤∑i∈s,Real.sqrt (leadingVariance γ (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [leadingVariance]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (leadingVariance_sqrt_add_le hγ _ _).trans (add_le_add le_rfl ih)

theorem leadingVariance_sqrt_weighted_sum_le {ι : Type*} (s : Finset ι) {γ : ℝ} (hγ : 0≤γ)
    (c : ι → ℝ) (f : ι → DerivationTree →₀ ℝ) :
    Real.sqrt (leadingVariance γ (∑i∈s,c i • f i))≤
      ∑i∈s,|c i| * Real.sqrt (leadingVariance γ (f i)) := by
  simpa only [leadingVariance_sqrt_smul] using leadingVariance_sqrt_sum_le s hγ (fun i=>c i • f i)

end EllipsoidFitting.Graph.VarianceSeminorm

end
