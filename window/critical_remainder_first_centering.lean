import graph.polynomial.horizon
import Mathlib.NumberTheory.Harmonic.Bounds
import window.critical
import window.critical_glue_block_sampling
import window.critical_minimum_deficit
import graph.exceptional.square_excess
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
import graph.minimal
import graph.finite.surjection_anchors
import graph.finite.partition.sparse_encoding
import graph.polynomial.horizontal.chain

/-!
# Critical remainder first centering

This module collects the following parts, each in its own section:

- `critical_propagator`: The first-collision propagator on the thickened spectral edge
- `critical_collision_harmonic`: Harmonic accumulation of the signed horizontal collisions
- `critical_remainder_first_centering`: The separator cost of centering in the minimum-deficit collision
-/

/-! ## `critical_propagator` -/

section

/-! # The first-collision propagator on the thickened spectral edge

An edge kernel of order `j` costs `O(j)`. The limiting ReLU coefficients therefore contribute
a harmonic sum. Multiplying the total approximation error by the largest order costs `O(1)`.
-/

open Polynomial Filter Topology Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Window
open Quantitative EllipsoidFitting.Graph.ProperRecursion
open private relu_nonlinear_weighted_abs activation_relu_l1_error from graph.polynomial.horizon

/-- The polynomial multiplying the first collision after summing all nonlinear activation modes. -/
noncomputable def firstCollisionPropagator (K : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val),
    Polynomial.C (activationCoefficients K j.val) * varianceChebyshev 1 (j.val-2)

private theorem reciprocal_modes (D : ℕ) (J : Finset (Fin (D+1)))
    (hJ : ∀ j ∈ J, 2 ≤ j.val) :
    ∑ j ∈ J, (j.val : ℝ)⁻¹ ≤ 1 + Real.log D := by
  have hsub : J.image Fin.val ⊆ Finset.Icc 1 D := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨by have := hJ j hj; omega, Nat.le_of_lt_succ j.isLt⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun n : ℕ => (n : ℝ)⁻¹) (fun _ _ _ => by positivity)
  rw [Finset.sum_image (fun _ _ _ _ he => Fin.ext he)] at h
  apply h.trans
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log D

/-- Only the reference coefficients contribute a growing term to the first weighted mass. -/
theorem activation_first_weighted_abs (K : ℕ) :
    let D := 12*K+2
    (∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val),
      (j.val : ℝ) * |activationCoefficients K j.val|) ≤ 540000 + 8*(1+Real.log D) := by
  let D := 12*K+2
  let J := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let err (j : Fin (D+1)) := |activationCoefficients K j.val - chebCoeff outerF j.val|
  have hjJ : ∀ j ∈ J, 2 ≤ j.val := fun _ hj => (Finset.mem_filter.mp hj).2
  have hsum := activation_relu_l1_error K J hjJ
  change (∑ j ∈ J, err j)*(2*(K : ℝ)+1) ≤ 90000 at hsum
  change (∑ j ∈ J, (j.val : ℝ) * |activationCoefficients K j.val|) ≤ _
  calc
    _ ≤ ∑ j ∈ J, (6*(2*(K:ℝ)+1)*err j + 8*(j.val : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj2 := hjJ j hj
      have hj0 : 0 < (j.val : ℝ) := by exact_mod_cast (show 0 < j.val by omega)
      have hju : (j.val : ℝ) ≤ 6*(2*(K:ℝ)+1) := by
        have hle : j.val ≤ 12*K+2 := Nat.le_of_lt_succ j.isLt
        exact_mod_cast (by omega : j.val ≤ 6*(2*K+1))
      have hcoef := relu_nonlinear_weighted_abs hj2
      have hrelu : (j.val : ℝ) * |chebCoeff outerF j.val| ≤ 8*(j.val : ℝ)⁻¹ := by
        rw [←div_eq_mul_inv, le_div_iff₀ hj0]
        convert hcoef using 1; ring
      have ha : |activationCoefficients K j.val| ≤ err j + |chebCoeff outerF j.val| := by
        simpa only [err,sub_add_cancel] using abs_add_le
          (activationCoefficients K j.val - chebCoeff outerF j.val) (chebCoeff outerF j.val)
      apply (mul_le_mul_of_nonneg_left ha hj0.le).trans
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hju (abs_nonneg _)) hrelu
    _ = 6*((∑ j ∈ J, err j)*(2*(K:ℝ)+1)) + 8*(∑ j ∈ J, (j.val : ℝ)⁻¹) := by
      rw [Finset.sum_add_distrib, ←Finset.mul_sum, ←Finset.mul_sum]; ring
    _ ≤ _ := by linarith only [hsum,reciprocal_modes D J hjJ]

end EllipsoidFitting.Window

end

/-! ## `critical_collision_harmonic` -/

section

/-! # Harmonic accumulation of the signed horizontal collisions

The operator factor at collision location `s` is bounded by `4 exp(2)/(s+1)`
on the enlarged spectral interval. The sum of these weights through degree
`12K+2` is logarithmic. The first collision has a uniform constant gain.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window
open EllipsoidFitting.Graph Graph.ProperRecursion Quantitative Graph.OriginalEstimatesProof

private theorem critical_scale {K : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1) : ((12*K+2:ℕ):ℝ)*Real.sqrt τ ≤ 1 := by
  have h : (((12*K+2:ℕ):ℝ)*Real.sqrt τ)^2 ≤ 1 := by rwa [mul_pow,Real.sq_sqrt hτ]
  exact (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).mp h)

/-- The inverse-order bound for each propagator persists across a spectral
edge of inverse-square width. -/
theorem collisionPropagator_decay_edge (K s : ℕ) {τ x : ℝ} (hτ : 0 ≤ τ)
    (hu : τ ≤ 1) (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1) (hx : |x| ≤ 2+τ) :
    |(collisionPropagator K s).eval x| ≤ 4*Real.exp 2 / ((s:ℝ)+1) := by
  have h := polynomial_bound_critical_edge_of_scale (collisionPropagator K s) (12*K+2)
    (collisionPropagator_degree_le K s) (S:=1) (by norm_num) (by positivity)
    hτ hu (critical_scale hτ hscale) (fun _ hy => collisionPropagator_decay K s (abs_le.mp hy)) hx
  simpa only [mul_one,div_mul_eq_mul_div] using h

/-- The first collision uses the same signed polynomial at location one. -/
theorem firstCollisionPropagator_eq_location (K : ℕ) :
    firstCollisionPropagator K = collisionPropagator K 1 := by
  let D := 12*K+2
  let F (j : ℕ) := C (activationCoefficients K j)*varianceChebyshev 1 (j-2)
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val), F j.val) = _
  rw [Finset.sum_filter,Fin.sum_univ_eq_sum_range (fun j => if 2 ≤ j then F j else 0),← Finset.sum_filter]
  have he : (Finset.range (D+1)).filter (fun j => 2 ≤ j) = Finset.Ico 2 (D+1) := by
    ext j; simp [Finset.mem_Ico,and_comm]
  rw [he]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show j-1-1=j-2 by omega]

end EllipsoidFitting.Window

end

/-! ## `critical_remainder_first_centering` -/

section

/-! # The separator cost of centering in the minimum-deficit collision

A centered backtracking copy must send a Wick slot outside its matched
head pair. The row containing that slot appears in both heads and a third
block. Distinct centered copies use disjoint pairs of appearances.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Window.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical
  ActualMixedCollision HorizontalJoin HorizontalChainMoments

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

open private localRow mapRow mapRow_covers mapRow_block from graph.polynomial.horizontal.chain

private def atPos {c n : ℕ} (flip : Fin c → Bool) (i : Fin c) (j : Fin (n+2)) : Fin (c*(n+2)) :=
  finProdFinEquiv (i,orientedPairPosition (flip i) j)

open private circleMap_block from graph.polynomial.horizontal.chain

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

end EllipsoidFitting.Window.ShortCollision

end
