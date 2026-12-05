import graph.vertical.actual.mp_recurrence
import graph.horizontal.stem_proper_expansion
import graph.horizontal.initial_collision_decomposition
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
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.semicircle.recurrence
import graph.backtrack_leading_covariance
import graph.norm.weighted_tail
import graph.native_mirrored_literal_mark
import graph.actual.wick_finite_label_realization
import graph.horizontal.source
import graph.product_gaussian_polynomial_ibp
import graph.offdiag.graph_terminal_decay
import graph.vertical.initial.mp_defect

/-!
# Coefficient initial

This module collects the following parts, each in its own section:

- `exclusion_bounds`: Explicit finite-exclusion coefficients in the vertical recurrence
- `coefficient_later`
- `coefficient_initial`
-/

/-! ## `exclusion_bounds` -/

section

/-! # Explicit finite-exclusion coefficients in the vertical recurrence -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalRepeatedRowSplit

/-- The falling factorial is the literal two-label exclusion coefficient. -/
theorem rootPairCoefficient_eq (τ : FramedShape) {d : ℕ}
    (hd : τ.interior + 3 ≤ d) :
    rootPairCoefficient τ d =
      ((d : ℝ) - (τ.interior + 2 : ℕ)) *
        ((d : ℝ) - (τ.interior + 3 : ℕ)) / (d : ℝ) ^ 2 := by
  have h0 : τ.interior + 2 ≤ d := by omega
  have hsub : ((d - (τ.interior + 2) : ℕ) : ℝ) =
      (d : ℝ) - (τ.interior + 2 : ℕ) := Nat.cast_sub h0
  have hsub' : ((d - (τ.interior + 3) : ℕ) : ℝ) =
      (d : ℝ) - (τ.interior + 3 : ℕ) := Nat.cast_sub hd
  unfold rootPairCoefficient
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one,
    Nat.sub_zero, Nat.sub_sub, Nat.cast_mul, hsub, hsub']
  ring

theorem rootPairCoefficient_nonneg (τ : FramedShape) (d : ℕ) :
    0 ≤ rootPairCoefficient τ d :=
  div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Each of the two available coordinate counts is at most the dimension. -/
theorem rootPairCoefficient_le_one (τ : FramedShape) {d : ℕ}
    (hd : τ.interior + 3 ≤ d) : rootPairCoefficient τ d ≤ 1 := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn : (0 : ℝ) ≤ (τ.interior + 2 : ℕ) := Nat.cast_nonneg _
  have hn' : (0 : ℝ) ≤ (τ.interior + 3 : ℕ) := Nat.cast_nonneg _
  have hsmall : (τ.interior + 3 : ℕ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [rootPairCoefficient_eq τ hd]
  apply (div_le_one (sq_pos_of_pos hd0)).2
  simpa only [pow_two] using
    mul_le_mul (sub_le_self (d : ℝ) hn) (sub_le_self (d : ℝ) hn')
      (sub_nonneg.mpr hsmall) hd0.le

/-- The loss is linear in the old circle count, divided by dimension. -/
theorem one_sub_rootPairCoefficient_le (τ : FramedShape) {d : ℕ}
    (hd : τ.interior + 3 ≤ d) :
    1 - rootPairCoefficient τ d ≤ (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [rootPairCoefficient_eq τ hd]
  have hsucc : ((τ.interior + 3 : ℕ) : ℝ) = (τ.interior + 2 : ℕ) + 1 := by
    push_cast
    ring
  rw [hsucc]
  apply (le_div_iff₀ hd0).2
  have hid :
      (1 - ((d : ℝ) - (τ.interior + 2 : ℕ)) *
        ((d : ℝ) - ((τ.interior + 2 : ℕ) + 1)) / (d : ℝ) ^ 2) * d =
      2 * (τ.interior + 2 : ℕ) + 1 -
        ((τ.interior + 2 : ℕ) * ((τ.interior + 2 : ℕ) + 1) : ℝ) / d := by
    field_simp [ne_of_gt hd0]
    ring
  rw [hid]
  have hn : (0 : ℝ) ≤ (τ.interior + 2 : ℕ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤
      ((τ.interior + 2 : ℕ) * ((τ.interior + 2 : ℕ) + 1) : ℝ) / d :=
    div_nonneg (mul_nonneg hn (by positivity)) hd0.le
  linarith

/-- Both finite corrections to the current MP coefficient have fixed sign. -/
theorem current_mp_coefficient_correction (τ : FramedShape) {d : ℕ} (γ : ℝ)
    (hd : τ.interior + 3 ≤ d) :
    0 ≤ 1 + γ - (rootPairCoefficient τ d + boundaryPairCoefficient τ.wrap d γ) ∧
      1 + γ - (rootPairCoefficient τ d + boundaryPairCoefficient τ.wrap d γ) ≤
        (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d +
          (2 * (τ.squares + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
  have hα := rootPairCoefficient_le_one τ hd
  have hα' := one_sub_rootPairCoefficient_le τ hd
  have hq : (0 : ℝ) ≤ (2 * (τ.squares + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2 :=
    div_nonneg (by positivity) (sq_nonneg _)
  have hs : τ.wrap.squares = τ.squares + 1 := rfl
  simp only [boundaryPairCoefficient, hs]
  constructor <;> linarith

/-- The preceding MP coefficient loses at most the same circle exclusion
and the exact used-sample exclusion. -/
theorem previous_mp_coefficient_correction (τ : FramedShape) {d : ℕ} {γ : ℝ}
    (hd : τ.interior + 3 ≤ d) (hγ : 0 ≤ γ) :
    0 ≤ γ - rootPairCoefficient τ d * boundaryPairCoefficient τ d γ ∧
      γ - rootPairCoefficient τ d * boundaryPairCoefficient τ d γ ≤
        γ * ((2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d) +
          (2 * τ.squares : ℝ) / (d : ℝ) ^ 2 := by
  have hα := rootPairCoefficient_le_one τ hd
  have hα0 := rootPairCoefficient_nonneg τ d
  have hα' := one_sub_rootPairCoefficient_le τ hd
  have hq : (0 : ℝ) ≤ (2 * τ.squares : ℝ) / (d : ℝ) ^ 2 :=
    div_nonneg (by positivity) (sq_nonneg _)
  have hmain := mul_le_mul_of_nonneg_left hα' hγ
  have hsmall := mul_le_mul_of_nonneg_right hα hq
  have hγloss := mul_nonneg hγ (sub_nonneg.mpr hα)
  have hαq := mul_nonneg hα0 hq
  simp only [boundaryPairCoefficient]
  constructor <;> nlinarith

end EllipsoidFitting.Graph.VerticalRepeatedRowSplit

end

/-! ## `coefficient_later` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
open Quantitative ProperRecursion HorizontalMPEvolution HorizontalStemExpansion
  HorizontalSpaceSupport HorizontalSourceMoments VerticalRepeatedRowSplit
  OriginalEstimatesProof OriginalEstimatesProof.CorePhysical

noncomputable def currentCoefficient (τ : FramedShape) (d : ℕ) (γ : ℝ) : ℝ :=
  1 + γ - (rootPairCoefficient τ d + boundaryPairCoefficient τ.wrap d γ)

noncomputable def previousCoefficient (τ : FramedShape) (d : ℕ) (γ : ℝ) : ℝ :=
  γ - rootPairCoefficient τ d * boundaryPairCoefficient τ d γ

theorem finiteCoefficients_abs_le {d W : ℕ} (hW : 1 ≤ W) (hd : W + 1 ≤ d)
    (τ : FramedShape) (hsize : τ.toShape.vertexCount ≤ W)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    |currentCoefficient τ d γ| ≤ 8 * (W : ℝ) / d ∧
      |previousCoefficient τ d γ| ≤ 8 * (W : ℝ) / d := by
  have hc : τ.interior + 2 ≤ W := by
    simp only [BipartiteShape.vertexCount, FramedShape.toShape_squares,
      FramedShape.toShape_circles] at hsize
    omega
  have hs : τ.squares ≤ W := by
    simp only [BipartiteShape.vertexCount, FramedShape.toShape_squares,
      FramedShape.toShape_circles] at hsize
    omega
  have hroot : τ.interior + 3 ≤ d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hWR : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hcR : (τ.interior + 2 : ℕ) ≤ (W : ℝ) := by exact_mod_cast hc
  have hsR : (τ.squares : ℝ) ≤ W := by exact_mod_cast hs
  have hcur := current_mp_coefficient_correction τ γ hroot
  have hprev := previous_mp_coefficient_correction (γ := γ) τ hroot hγ
  have hmain : 0 ≤ (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d := by positivity
  have hmainPrev : γ * ((2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d) ≤
      (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ1 hmain
  have hfinite : (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d +
      (2 * (τ.squares + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2 ≤ 8 * (W : ℝ) / d := by
    have hC : (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) ≤ 3 * W := by linarith
    have hS : (2 * (τ.squares + 1 : ℕ) : ℝ) ≤ 4 * W := by
      push_cast
      linarith
    have hCd := mul_le_mul_of_nonneg_right hC hdR.le
    have hWd := mul_le_mul_of_nonneg_left hd1 (show (0 : ℝ) ≤ 4 * W by positivity)
    apply (le_div_iff₀ hdR).mpr
    have he : ((2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d +
        (2 * (τ.squares + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2) * d =
        (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) +
          (2 * (τ.squares + 1 : ℕ) : ℝ) / d := by field_simp
    rw [he]
    have hSd : (2 * (τ.squares + 1 : ℕ) : ℝ) / d ≤ 4 * W := by
      apply (div_le_iff₀ hdR).mpr
      exact hS.trans (by simpa only [mul_one] using hWd)
    linarith
  have hprevFinite : (2 * τ.squares : ℝ) / (d : ℝ) ^ 2 ≤
      (2 * (τ.squares + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    push_cast
    linarith
  constructor
  · rw [currentCoefficient, abs_of_nonneg hcur.1]
    exact hcur.2.trans hfinite
  · rw [previousCoefficient, abs_of_nonneg hprev.1]
    exact hprev.2.trans ((add_le_add hmainPrev hprevFinite).trans hfinite)

noncomputable def weightedStem (H : FramedCombination) (n : ℕ)
    (w : FramedShape → ℝ) : DerivationTree →₀ ℝ :=
  horizontalStemExpansion (weightedSourceCombination w H) n

theorem weightedStem_evaluate {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (n : ℕ)
    (w : FramedShape → ℝ) :
    evaluate v (weightedStem H n w) =
      ∑ τ ∈ H.support, H τ • (w τ • actualStemMatrix τ v n) := by
  simp only [weightedStem, horizontalStemExpansion, weightedSourceCombination,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, map_sum, evaluate_derivation_single]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [horizontalStemTree_encode n (horizontalSpace_support hH τ hτ)]
  change (w τ * H τ) • actualStemMatrix τ v n = _
  rw [smul_smul, mul_comm]

/-- The complete finite-exclusion part of the actual later MP error,
aggregated at the original signed source coefficients. -/
noncomputable def laterFiniteCoefficientSector {d m : ℕ} (H : FramedCombination)
    (r : ℕ) (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat d :=
  ∑ τ ∈ H.support, H τ •
    (currentCoefficient (FramedShape.stem r τ.wrap) d γ • actualStemMatrix τ v (r + 1) +
      previousCoefficient (FramedShape.stem r τ.wrap) d γ • actualStemMatrix τ v r)

noncomputable def laterFiniteCombination (H : FramedCombination) (r d : ℕ) (γ : ℝ) :
    DerivationTree →₀ ℝ :=
  weightedStem H (r + 1) (fun τ => currentCoefficient (FramedShape.stem r τ.wrap) d γ) +
    weightedStem H r (fun τ => previousCoefficient (FramedShape.stem r τ.wrap) d γ)

theorem laterFiniteCombination_evaluate {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (r : ℕ) (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    evaluate v (laterFiniteCombination H r d γ) = laterFiniteCoefficientSector H r v γ := by
  rw [laterFiniteCombination, map_add, weightedStem_evaluate H hH,
    weightedStem_evaluate H hH]
  simp only [laterFiniteCoefficientSector, smul_add, Finset.sum_add_distrib]

theorem laterFiniteCoefficientSector_isSymm {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (r : ℕ) (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    (laterFiniteCoefficientSector H r v γ).IsSymm := by
  rw [← laterFiniteCombination_evaluate H hH r v γ]
  exact evaluate_isSymm _ v

theorem actual_laterMPError_eq_finite_sub_remainder {d m : ℕ} (H : FramedCombination)
    (r : ℕ) (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    (∑ τ ∈ H.support, H τ • verticalMPError (FramedShape.stem r τ.wrap) v γ) =
      laterFiniteCoefficientSector H r v γ -
        ∑ τ ∈ H.support, H τ • verticalContractionRemainder (FramedShape.stem r τ.wrap) v := by
  simp only [verticalMPError, laterFiniteCoefficientSector, currentCoefficient,
    previousCoefficient, actualStemMatrix, FramedShape.stem, smul_sub, smul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

end EllipsoidFitting.Graph.VerticalLongFiniteCoefficients

end

/-! ## `coefficient_initial` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
open Quantitative ProperRecursion HorizontalMPEvolution HorizontalStemExpansion
  HorizontalSpaceSupport HorizontalSourceMoments VerticalRepeatedRowSplit
  OriginalEstimatesProof OriginalEstimatesProof.CorePhysical

theorem previousCoefficient_transposeIso (ν μ : FramedShape)
    (e : BipartiteShape.Iso ν.toShape.transpose μ.toShape) (d : ℕ) (γ : ℝ) :
    previousCoefficient ν d γ = previousCoefficient μ d γ := by
  have hs : ν.squares = μ.squares := by
    have hh := Fintype.card_congr e.square
    change Fintype.card (Fin ν.squares) = Fintype.card (Fin μ.squares) at hh
    simpa only [Fintype.card_fin] using hh
  have hc0 := Fintype.card_congr e.circle
  simp only [Fintype.card_fin] at hc0
  change ν.interior + 2 = μ.interior + 2 at hc0
  have hc : ν.interior = μ.interior := by omega
  simp only [previousCoefficient, rootPairCoefficient, boundaryPairCoefficient, hs, hc]

noncomputable def initialFiniteCoefficientSector {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat d :=
  evaluate v (weightedStem H 0 (fun τ => currentCoefficient τ d γ)) +
    weightedHorizontalEvaluation v (fun τ => previousCoefficient τ d γ) H

theorem initialFiniteCoefficientSector_eq_literal {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    initialFiniteCoefficientSector H v γ =
      ∑ τ ∈ H.support, H τ •
        (currentCoefficient τ d γ • τ.wrap.toShape.matrix v +
          (previousCoefficient τ d γ / 2) •
            (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ)) := by
  let Y := weightedHorizontalEvaluation v (fun τ => previousCoefficient τ d γ) H
  have hY := weightedHorizontalEvaluation_isSymm v (fun τ => previousCoefficient τ d γ)
    (fun ν μ e => previousCoefficient_transposeIso ν μ e d γ) H hH
  have hcur := weightedStem_evaluate H hH v 0 (fun τ => currentCoefficient τ d γ)
  have hy : Y = ∑ τ ∈ H.support, H τ • (previousCoefficient τ d γ • τ.toShape.matrix v) := by
    simp only [Y, weightedHorizontalEvaluation, Finsupp.linearCombination_apply, Finsupp.sum,
      smul_smul, mul_comm]
  have hh : (1 / 2 : ℝ) • (Y + Yᵀ) = Y := by
    have hYs : Yᵀ = Y := hY.eq
    rw [hYs]
    module
  unfold initialFiniteCoefficientSector
  rw [hcur]
  change (∑ τ ∈ H.support, H τ • (currentCoefficient τ d γ • actualStemMatrix τ v 0)) + Y = _
  rw [← hh, hy]
  simp only [actualStemMatrix, FramedShape.stem, smul_add, Matrix.transpose_sum,
    Matrix.transpose_smul, Finset.smul_sum, Finset.sum_add_distrib, smul_smul]
  have hc (τ : FramedShape) : (1 / 2 : ℝ) * (H τ * previousCoefficient τ d γ) =
      H τ * (previousCoefficient τ d γ / 2) := by ring
  simp only [hc]

theorem actual_initialMPError_eq_finite_sub_remainder {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    (∑ τ ∈ H.support, H τ • generalInitialMPError τ v γ) =
      initialFiniteCoefficientSector H v γ -
        ∑ τ ∈ H.support, H τ • verticalContractionRemainder τ v := by
  rw [initialFiniteCoefficientSector_eq_literal H hH v γ]
  simp only [generalInitialMPError, currentCoefficient, previousCoefficient,
    smul_sub, Finset.sum_sub_distrib]

end EllipsoidFitting.Graph.VerticalLongFiniteCoefficients

end
