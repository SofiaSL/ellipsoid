import window.near_optimal_window
import graph.polynomial.horizontal.direct_replacement
import window.critical_minimum_deficit
import graph.reference.oriented_marked_aggregation
import graph.vertical.tail_variance
import graph.counting
import graph.variance.seminorm
import Mathlib.Algebra.Order.Chebyshev
import graph.orbit_equality
import graph.variance.classes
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
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.gaussian.fourier
import graph.supported_wick_deficit_partition
import graph.polynomial.horizontal.fourier_contraction
import proof.vertical.fresh_split
import proof.vertical.long_masked_creation_moment
import graph.exceptional.square_excess
import graph.cycle_ownership
import graph.square.endpoint_balance
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.unrestricted_wick_pairing_count
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.cut.partition
import graph.finite.exceptional_count
import graph.partial_matching_contraction
import graph.regular.wick_partition
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import graph.minimal
import graph.finite.surjection_anchors
import graph.finite.partition.sparse_encoding
import window.critical_horizontal_pair
import graph.polynomial.vertical.column_quadratic_score
import graph.vertical.gaussian.pair_collision_probability
import window.critical_fresh_diagonal
import window.critical_chain_orthogonality
import window.critical_remainder_first_centering
import graph.root.pair_coordinate_sum
import window.angular_projection_gap
import graph.graph.isotropy
import graph.vertical.gaussian.gradient_smoothing
import graph.gaussian.hermite_differentiation
import Mathlib.MeasureTheory.Function.L2Space
import graph.gram_positive_rank_one_decomposition
import linalg.psd
import Mathlib
import model.invariance
import proof.bounded_product_integration
import graph.polynomial.collision.critical_fourth
import graph.polynomial.horizontal.chain_pairs
import quantitative.polynomial
import graph.defect_port_cut
import graph.critical.repeated_circle_completion
import graph.polynomial.horizontal.unpaired
import proof.polynomial.vertical
import graph.polynomial.random_collision_mean
import proof.polynomial.dual.objective
import graph.very_long_seed_tail

/-! The scalar part of the critical vertical estimate can be tested on the native signed
graph matrices. The compressed diagonal cancels exactly in the projected-identity
pairing. The finite response and inverse approximation cost any positive power of d. -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram ProjectedIdentityFeedback
  VerticalRawEvaluation HorizontalMPEvolution VerticalLongFiniteCoefficients

open private near_trial_gates near_finite_dimensions from window.near_optimal_window

variable {d m : ℕ}

/-- Coefficient, upper variance and cost bounds for native vertical sources on either
calibrated sample at every positive internal slack below one half. -/
theorem calibrated_native_inputs {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, 0 < d ∧ c d 1 = 0 ∧
      leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1 ∧
      FiniteForcing.costMoment (aspect d (m d)) (retainedWith ε c S d) ≤ 300000000 := by
  intro S
  let P := witness hε hu
  have hM := RetainedCost.calibrated_second_cost P.toWitnessGeometry
  rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · filter_upwards [eventually_gt_atTop (0:ℕ),P.eventually_primal_coefficients,
      P.eventually_primal_variance,hM] with d hd hc hv hm
    exact ⟨hd,hc.1,hv.2,hm.1⟩
  · filter_upwards [eventually_gt_atTop (0:ℕ),P.eventually_dual_coefficients,
      P.eventually_dual_variance,hM] with d hd hc hv hm
    exact ⟨hd,hc.1,hv.2,hm.2⟩

open VerticalTailVariance

open private centeredPath_poly from window.angular

open private source_energy_good_at from window.near_optimal_window

open HorizontalChainGeometry HorizontalSpaceSupport HorizontalStemExpansion HomogeneousSourceSlices
open private sum_right from window.critical_chain_orthogonality

end EllipsoidFitting.Window.VerticalPolynomial
