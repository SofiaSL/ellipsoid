import proof.polynomial.vertical.diagonal_response
import proof.polynomial.vertical.double
import proof.common
import quantitative.scalars
import proof.ridge.regularity
import proof.seed.middle
import graph.sharpened_truncation
import graph.unrestricted_wick_pairing_count
import quantitative.witness_geometry
import proof.ridge.row_moments
import proof.matrix_fourth_variance
import proof.bounded_product_integration
import graph.offdiag.schur.source.paired_root
import graph.offdiag.schur.leading
import graph.linear_interval_one_gap
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.diagonal_mixed_root_wick
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import graph.coefficient_contraction
import Mathlib.Data.Fintype.Pi
import graph.multi.walk.source_model
import graph.wick.copy_partition
import graph.vertical.initial.local.source
import graph.vertical.initial.source.row_pruning
import Mathlib.Data.ZMod.Basic
import graph.matching.fiber_uncut_row_label
import graph.finite.quotient.boundary_merge
import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.schur.projected_deficit_decomposition
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.two.slot_row_mate_recovery
import graph.finite.incidence
import graph.vertical.stem.row_depth_split
import graph.polynomial.matrix_norm_moments
import graph.projected.identity
import graph.middle.tail_envelope
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.finite.exceptional_count
import graph.offdiag.schur.singleton.forest_signed_sum
import graph.stationary.source_terminal_singleton_labels
import graph.stationary.source_singleton_circle_kernel
import graph.offdiag.schur.stationary.source
import graph.cycle_ownership
import graph.three
import graph.offdiag.schur.root.h2_angular_receiver
import graph.vertical.root.pair.generated.continuation_ledger
import graph.wick.matching_edge_chart
import graph.horizontal.source
import Mathlib.Algebra.Order.Ring.Pow
import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.finite.uniform_coordinate_restriction
import graph.vertical.initial.mp_defect
import graph.finite.partition.opened_kernel
import graph.two.matching
import graph.vertical.root.pair.free.interval_local_pattern
import graph.seeded_quartic_row_map_count
import graph.stationary.source_singleton
import graph.stationary.one_walk_clean_raw
import graph.stationary.source_singleton_no_leading
import graph.stationary.source_native_forest_family
import graph.stationary.source_maximal_forest_gap_arrays
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.native.leading_label_weights
import graph.finite.native
import graph.finite.singleton_forest_transform
import graph.offdiag.schur.singleton.row_exclusion
import graph.mp.series_coefficient_support
import graph.finite.allocation_composition_count
import graph.trace.free
import graph.centered.hermite_copy_moments
import graph.offdiag.schur.tracefree_lift_energy
import graph.horizontal.initial_collision_decomposition
import graph.offdiag.gram.finite.window_remainder
import graph.offdiag.schur.root.inverse
import graph.offdiag.schur.tensor_bessel_norm
import graph.multi.walk.clean.full_signed_family
import graph.multi.walk.clean.marked
import graph.offdiag.schur.source.clean_numeric_state
import graph.multi.walk.two.walk_clean_pendant_mate
import graph.multi.walk.open.raw_index_naturality
import graph.multi.walk.clean.distinct_raw_reassembly
import graph.finite.strip
import graph.offdiag.gram.two.trace_reduced_flat_residual_mass
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.vertical.initial.hermite_wick
import graph.finite.paired
import graph.mp.rescaled_root_coefficient_bessel
import graph.quartic.row_cycle_splice
import graph.offdiag.schur.original.root_receiver_alphabet
import graph.finite.quotient.singleton_sector_counts
import graph.multi.walk.clean.ends
import graph.offdiag.schur.clean.partner_transport
import graph.multi.walk.clean.terminal_size_bound
import graph.multi.walk.clean.open_writer_boundary
import graph.projected.identity_source_feedback_probability
import graph.offdiag.schur.original.source
import Mathlib.Data.Fintype.Perm
import graph.offdiag.gram.core.path
import graph.offdiag.schur.two.walk_clean
import graph.stationary.two_walk_clean
import model.invariance

/-!
# Feedback

Joint Gaussian gates for the polynomial diagonal feedback
-/

/-! ## `feedback_gates` -/

section

/-! # Joint Gaussian gates for the polynomial diagonal feedback -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram MPInverse
  GramRankOne PolynomialDiagonal ProjectedIdentityFeedback ProjectedIdentityRotation RemainingScaffold

def feedbackWindow {d m : ℕ} (γ : ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ))

theorem feedback_good_of_rate {m : ℕ → ℕ} {E : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Prop}
    {r : ℕ → ENNReal} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ d in atTop, gaussianSample d (m d) {v | ¬E d v} ≤ r d) : GaussianSampleGood E :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr (.of_forall fun _ => zero_le) h

theorem feedback_rate_square (a : ℝ) : Tendsto (fun d : ℕ => ENNReal.ofReal (1/(a*(d:ℝ)^2))) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul a⁻¹
  simpa only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,
    one_div,mul_inv, mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h

theorem feedback_dimensions {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    ∀ᶠ d : ℕ in atTop, (d:ℝ)^2/8 ≤ m d ∧ m d ≤ d^2 ∧ 0 < m d := by
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd
  have hp : 0<(d:ℝ) := by exact_mod_cast hd
  have hl := (le_div_iff₀ (sq_pos_of_pos hp)).mp hg.1
  have hu := (div_le_iff₀ (sq_pos_of_pos hp)).mp hg.2
  have hh : (d:ℝ)^2/8≤ m d := by linarith only [hl]
  refine ⟨hh,by exact_mod_cast (show (m d:ℝ)≤(d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)]),?_⟩
  exact_mod_cast (lt_of_lt_of_le (by positivity) hh : (0:ℝ)< m d)

theorem feedback_centered_kernel_gate {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖centeredPolynomialKernel v (aspect d (m d)) (verticalDiagonalPolynomial (d:=d) (aspect d (m d)))‖ ≤ (d:ℝ)^(-1/3:ℝ)) := by
  apply feedback_good_of_rate (feedback_rate_square 4)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 7
  filter_upwards [eventually_schurPaddedFixedCenteredInverse_failure_le 0 1280 (by norm_num),ha.aspect_range,
    feedback_dimensions ha,diagonal_kernel_rate,hlog,eventually_ge_atTop (1:ℕ)] with d h hg hdim hrate hlog hd
  apply (measure_mono (fun v hh => ?_)).trans (h (m d) 0 0 _ hdim.2.2 (by unfold aspect;ring) hg.1 hg.2
    (by simpa only [rawVertexBudget,Nat.zero_add,Nat.mul_zero,Nat.cast_ofNat,Function.comp_apply] using hlog))
  simpa only [Set.mem_ofPred_eq,centeredPolynomialKernel,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max]
    using lt_of_le_of_lt hrate (lt_of_not_ge hh)

end EllipsoidFitting.Quantitative.polynomialWitness

end
