import graph.horizontal.varying_chain_moment_domination
import graph.horizontal.space_support
import graph.overlap.reflection_steps
import graph.core.prefix_supported_streams
import graph.core.circle
import graph.sparse
import graph.core.exceptional_encoding
import graph.core.square
import graph.cycle_ownership
import graph.cut.partition
import graph.regular.wick_partition
import graph.square.endpoint_balance
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import Mathlib.Data.Fintype.Vector
import graph.unrestricted_wick_pairing_count
import graph.proper.correction
import graph.coefficient_contraction
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.gaussian.fourier
import graph.rectangular_collision_intervals
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.finite.exceptional_count
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import graph.variance.seminorm
import Mathlib.Data.Finset.Sort
import graph.counting
import Mathlib.Algebra.Order.Chebyshev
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
import graph.positive.rank_one_inverse_error
import graph.norm.weighted_tail
import graph.vertical.mp_collision_recurrence
import graph.backtrack_leading_covariance
import graph.norm.correction
import graph.horizontal.mp_signed_graph_telescope
import graph.vertical.initial.entry_count

/-!
# Initial collision decomposition

This module collects the following parts, each in its own section:

- `weighted_source_moment`: Weighted horizontal inputs and the genuine used-row correction
- `initial_collision_decomposition`: The actual initial forcing split before collision counting
-/

/-! ## `weighted_source_moment` -/

section

/-! # Weighted horizontal inputs and the genuine used-row correction

A scalar weight invariant under source-transpose isomorphism preserves
symmetry of the evaluated horizontal span. Membership of the reweighted
formal combination in horizontalSpace is neither asserted nor needed.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalSourceMoments
open Quantitative ProperRecursion HorizontalSpaceSupport HorizontalJoin OriginalEstimatesProof
open OriginalEstimatesProof.CorePhysical

noncomputable def weightedSourceCombination (w : FramedShape → ℝ) (H : FramedCombination) :
    FramedCombination := ∑ τ∈H.support,Finsupp.single τ (w τ*H τ)

noncomputable def weightedHorizontalEvaluation {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (w : FramedShape → ℝ) : FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun τ => w τ • τ.toShape.matrix v)

theorem evaluate_weightedSourceCombination {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (w : FramedShape → ℝ) (H : FramedCombination) :
    evaluateFramed v (weightedSourceCombination w H)=weightedHorizontalEvaluation v w H := by
  unfold weightedSourceCombination
  rw [map_sum]
  simp only [evaluateFramed,Finsupp.linearCombination_single]
  simp only [weightedHorizontalEvaluation,Finsupp.linearCombination_apply,Finsupp.sum,smul_smul,mul_comm]

theorem weightedSourceCombination_support (w : FramedShape → ℝ) (H : FramedCombination) :
    (weightedSourceCombination w H).support⊆H.support := by
  intro τ hτ
  by_contra h
  apply Finsupp.mem_support_iff.mp hτ
  simp only [weightedSourceCombination,Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro σ hσ
  simp only [Finsupp.single_apply,ite_eq_right (show σ≠τ by intro he;subst σ;exact h hσ)]

/-- The symmetry is proved directly on the original horizontal span by
reversing each generator, without a weighted-span membership assumption. -/
theorem weightedHorizontalEvaluation_isSymm {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (w : FramedShape → ℝ)
    (hw : ∀ ν μ : FramedShape,BipartiteShape.Iso ν.toShape.transpose μ.toShape → w ν=w μ)
    (H : FramedCombination) (hH : H∈horizontalSpace) :
    (weightedHorizontalEvaluation v w H).IsSymm := by
  apply Submodule.span_induction
    (p := fun H _ => (weightedHorizontalEvaluation v w H).IsSymm) ?_ ?_ ?_ ?_ hH
  · rintro H ⟨f,j,_,_,rfl⟩
    have he : weightedHorizontalEvaluation v w (properHorizontalChain f j)=
        weightedHorizontalWord f w j v := by
      simp only [properHorizontalChain,map_sum,weightedHorizontalEvaluation,
        Finsupp.linearCombination_single,weightedHorizontalWord_eq_sum,smul_smul]
    rw [he]
    exact weightedHorizontalWord_isSymm_of_transposeIso f w hw j v
  · simpa only [map_zero] using (Matrix.isSymm_zero : (0 : Mat d).IsSymm)
  · intro H G _ _ hH hG
    rw [map_add]
    exact hH.add hG
  · intro c H _ hH
    rw [map_smul]
    exact hH.smul c

/-- The literal number of occupied source rows is a transpose-invariant
weight, so its actual weighted evaluation is symmetric. -/
theorem squareWeightedHorizontal_isSymm {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) (hH : H∈horizontalSpace) :
    (weightedHorizontalEvaluation v (fun τ => (τ.squares : ℝ)) H).IsSymm := by
  apply weightedHorizontalEvaluation_isSymm v _ ?_ H hH
  intro ν μ e
  have hs := Fintype.card_congr e.square
  simp only [Fintype.card_fin] at hs
  change ν.squares=μ.squares at hs
  exact_mod_cast hs

/-- Genuine used-row compensation, with the two original boundary orientations. -/
noncomputable def usedRowCorrection {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) : Mat d :=
  ((d : ℝ)^2)⁻¹ • (weightedHorizontalEvaluation v (fun τ => (τ.squares : ℝ)) H+
    (weightedHorizontalEvaluation v (fun τ => (τ.squares : ℝ)) H).transpose)

theorem usedRowCorrection_eq_sum {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) : usedRowCorrection v H=
      ∑ τ∈H.support,H τ • (((τ.squares : ℝ)/(d : ℝ)^2) •
        (τ.toShape.matrix v+(τ.toShape.matrix v).transpose)) := by
  simp only [usedRowCorrection,weightedHorizontalEvaluation,Finsupp.linearCombination_apply,
    Finsupp.sum,Matrix.transpose_sum,Matrix.transpose_smul,Finset.smul_sum,
    smul_add,smul_smul,Finset.sum_add_distrib,div_eq_mul_inv]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro τ hτ <;> congr 1 <;> ring

end EllipsoidFitting.Graph.HorizontalSourceMoments

end

/-! ## `initial_collision_decomposition` -/

section

/-! # The actual initial forcing split before collision counting

The deterministic occupied-row correction is identified with the dimension-
small matrix whose moments are proved separately. The remaining positive
sum retains the literal five marked Hermite sectors and original H weights.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open InitialWrapHermite HorizontalSourceMoments VerticalMPCollision ProperRecursion

noncomputable def horizontalPositiveInitialCollision {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ τ∈H.support,H τ • positiveInitialSum τ v

/-- No source decomposition or reweighted-horizontal membership is required:
the equality holds for the original arbitrary finite combination. -/
theorem horizontalInitialLiftError_eq_usedRow_sub_positive {d m : ℕ}
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    horizontalInitialLiftError H v = usedRowCorrection v H-
      horizontalPositiveInitialCollision H v := by
  rw [usedRowCorrection_eq_sum]
  simp only [horizontalInitialLiftError,horizontalPositiveInitialCollision,
    compensatedWrapCollision_eq_marked_terms,smul_sub,Finset.sum_sub_distrib,neg_sub]

end EllipsoidFitting.Graph.HorizontalMPEvolution

end
