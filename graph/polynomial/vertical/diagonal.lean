import graph.offdiag.schur.padded_fixed_center_inverse_probability
import graph.offdiag.schur.tracefree_lift_energy
import linalg.duality
import graph.offdiag.schur.inverse.polynomial
import graph.lifted_inverse_energy_event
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
import graph.graph.isotropy
import graph.vertical.physical.pair_fiber_identity
import graph.vertical.physical.feature_moments

/-!
# Diagonal

This module collects the following parts, each in its own section:

- `diagonal_schur`: Residual bounds for a finite polynomial diagonal Schur solve
- `diagonal_trial`: Two steps of the centered diagonal Schur equation
- `diagonal_pinned`: A single pinned fourth moment for both diagonal Schur terms
- `diagonal_column`: A fresh physical column in the polynomial Schur diagonal
-/

/-! ## `diagonal_schur` -/

section

/-! # Residual bounds for a finite polynomial diagonal Schur solve

A trial coordinate vector and a trial sample weight give a simultaneous
approximation to the projected diagonal. The two errors are the actual
coordinate and sample equations. A second Richardson step at the MP center
squares the centered kernel error in the coordinate equation. -/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal
open GramRankOne MPInverse NonrootSourceSurrogate
variable {d m : ℕ}

/-- The finite polynomial lift and its literal scalar projected-identity channel. -/
noncomputable def trialResponse (v : Fin m → Fin d → ℝ) (w t : Fin m → ℝ) (q : Fin d → ℝ) : Mat d :=
  Matrix.diagonal q - offdiagLift v t + (sourceScalar v w-sourceScalar v t) • projPerp v (1 : Mat d)

end EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal

end

/-! ## `diagonal_trial` -/

section

/-! # Two steps of the centered diagonal Schur equation -/

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal
open GramRankOne MPInverse
variable {d m : ℕ}

noncomputable def euclidean {n : ℕ} (x : Fin n → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

theorem euclidean_nonneg {n : ℕ} (x : Fin n → ℝ) : 0≤ euclidean x := norm_nonneg _

theorem euclidean_sq {n : ℕ} (x : Fin n → ℝ) : euclidean x ^2=x ⬝ᵥ x := by
  rw [euclidean,←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
  simp

theorem euclidean_mulVec {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (x : Fin k → ℝ) :
    euclidean (A *ᵥ x) ≤ ‖A‖*euclidean x := by
  apply (sq_le_sq₀ (euclidean_nonneg _) (mul_nonneg (norm_nonneg _) (euclidean_nonneg _))).mp
  rw [mul_pow,euclidean_sq,euclidean_sq]
  exact rectangular_mulVec_energy_le_l2_opNorm _ _

theorem euclidean_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    euclidean (a • x) = |a| * euclidean x := by
  change ‖a • (WithLp.toLp 2 x)‖ = _
  exact norm_smul _ _

theorem euclidean_sub {n : ℕ} (x y : Fin n → ℝ) :
    euclidean (x-y) ≤ euclidean x+euclidean y := norm_sub_le ..

noncomputable def centeredPolynomialKernel (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) :=
  traceFreeDiagonalSchurPolynomialKernel v p - (γ/(1-γ)) • diagonalCoordinateProjector d

noncomputable def trialCoordinates (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (w : Fin m → ℝ) :=
  let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
  (1-γ) • u - (1-γ)^2 • (centeredPolynomialKernel v γ p *ᵥ u)

noncomputable def trialWeights (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (w : Fin m → ℝ) :=
  aeval (offdiagGram v) p *ᵥ (traceFreeDiagonalCoordinates v *ᵥ trialCoordinates v γ p w)

end EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal

end

/-! ## `diagonal_pinned` -/

section

/-! # A single pinned fourth moment for both diagonal Schur terms -/

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal
open GramRankOne ProperRecursion
variable {d m : ℕ}

theorem abs_coord_le_euclidean (u : Fin d → ℝ) (i : Fin d) : |u i| ≤ euclidean u := by
  apply (sq_le_sq₀ (abs_nonneg _) (euclidean_nonneg _)).mp
  rw [sq_abs,euclidean_sq]
  change _ ≤ ∑j,u j*u j
  rw [pow_two]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)

theorem diagonal_qf_of_coords (u : Fin d → ℝ) {r : ℝ} (hr : ∀i,|u i|≤ r) :
    QFBound (Matrix.diagonal u) r := by
  refine ⟨Matrix.isSymm_diagonal _,fun x => ?_⟩
  simp only [Matrix.mulVec_diagonal,dotProduct]
  calc
    _ ≤ ∑ i,|x i*(u i*x i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i,|u i| * (x i)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show x i*(u i*x i)=u i*(x i)^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg (x i))]
    _ ≤ ∑ i,r*(x i)^2 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
    _ = _ := by simp only [Finset.mul_sum,pow_two]

end EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal

end

/-! ## `diagonal_column` -/

section

/-! # A fresh physical column in the polynomial Schur diagonal -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal
open PhysicalColumnLeverage GaussianLinearHilbertMoment GaussianProductQuadratic
variable {d m : ℕ}

/-- A centered diagonal quadratic form applied to one physical column. -/
noncomputable def columnPin (d : ℕ) (w x : Fin m → ℝ) : ℝ :=
  centeredQuadraticVariance (d:ℝ≥0)⁻¹ (diagonal w) x

theorem columnPin_eq (w x : Fin m → ℝ) :
    columnPin d w x = ∑ r, ((x r)^2-(d:ℝ)⁻¹)*w r := by
  simp only [columnPin,centeredQuadraticVariance,Matrix.mulVec_diagonal,
    Matrix.trace_diagonal,dotProduct,NNReal.coe_inv,NNReal.coe_natCast,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun r _ => by ring)

/-- Cap the energy after deleting the tested physical column. The weight map may
use all coordinates of its input and may itself depend on the Gaussian sample. -/
noncomputable def erasedColumnWeight (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (U : ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : Fin m → ℝ :=
  let y := W (erasePhysicalPair v i i)
  if y ⬝ᵥ y ≤ U^2 then y else 0

theorem erasedWeight_energy (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (U : ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) :
    erasedColumnWeight W U v i ⬝ᵥ erasedColumnWeight W U v i ≤ U^2 := by
  dsimp only [erasedColumnWeight]
  split_ifs with h
  · exact h
  · simpa using sq_nonneg U

theorem erasedWeight_measurable (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (hW : Measurable W)
    (U : ℝ) (i : Fin d) : Measurable (fun v => erasedColumnWeight W U v i) := by
  have h0 : Measurable (fun v : Fin m → Fin d → ℝ => erasePhysicalPair v i i) := by
    apply Measurable.of_eval
    intro r
    apply Measurable.of_eval
    intro j
    by_cases hj : j=i <;> simp [erasePhysicalPair,hj]
    fun_prop
  have h := hW.comp h0
  have h' : Measurable fun v => W (erasePhysicalPair v i i) ⬝ᵥ W (erasePhysicalPair v i i) := by
    unfold dotProduct;fun_prop (disch := assumption)
  exact Measurable.ite (measurableSet_le h' measurable_const) h measurable_const

end EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal

end
