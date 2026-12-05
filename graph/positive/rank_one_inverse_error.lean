import graph.sparse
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
import graph.gaussian.fourier
import graph.rectangular_collision_intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import graph.trace.free
import graph.mp.inverse
import graph.lifted_inverse_energy_event

/-!
# Rank one inverse error

This module collects the following parts, each in its own section:

- `rank_one_inverse`: Exact positive rank-one inverse transfer to the actual Gram matrix
- `rank_one_inverse_error`: Stable deterministic polynomial inverse transfer through the actual rank-one update
-/

/-! ## `rank_one_inverse` -/

section

/-! # Exact positive rank-one inverse transfer to the actual Gram matrix

All formulas use the genuine base B=traceFreeGram and the actual sample-norm
vector. Positivity controls the Sherman denominator deterministically.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.GramRankOne

variable {d m : ℕ}

noncomputable def rankOneInverseDenominator (B : Mat m) (q : Fin m → ℝ) (α : ℝ) : ℝ :=
  1+α*(q ⬝ᵥ (B⁻¹ *ᵥ q))

noncomputable def rankOneInverseCoefficient (B : Mat m) (q : Fin m → ℝ) (α : ℝ) : ℝ :=
  α/rankOneInverseDenominator B q α

/-- The coefficient uses the actual base inverse denominator. Only its
matrix factors are replaced by S in this first deterministic approximant. -/
noncomputable def rankOneInverseApproximation (B : Mat m) (q : Fin m → ℝ) (α : ℝ)
    (S : Mat m) : Mat m :=
  S-rankOneInverseCoefficient B q α • (S*vecMulVec q q*S)

theorem rankOneInverseDenominator_ge_one {B : Mat m} (hB : B.PosSemidef)
    (q : Fin m → ℝ) {α : ℝ} (hα : 0≤α) : 1≤ rankOneInverseDenominator B q α := by
  have hq : 0≤ q ⬝ᵥ (B⁻¹ *ᵥ q) := by simpa using hB.inv.dotProduct_mulVec_nonneg q
  dsimp only [rankOneInverseDenominator]
  exact le_add_of_nonneg_right (mul_nonneg hα hq)

theorem rankOneInverseDenominator_pos {B : Mat m} (hB : B.PosSemidef)
    (q : Fin m → ℝ) {α : ℝ} (hα : 0≤α) : 0< rankOneInverseDenominator B q α :=
  zero_lt_one.trans_le (rankOneInverseDenominator_ge_one hB q hα)

private theorem outer_inverse_outer (B : Mat m) (q : Fin m → ℝ) :
    vecMulVec q q*B⁻¹*vecMulVec q q=(q ⬝ᵥ (B⁻¹ *ᵥ q)) • vecMulVec q q := by
  rw [Matrix.mul_assoc,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul]

/-- The Sherman right inverse, proved directly in the matrix ring. -/
theorem rankOne_mul_inverseApproximation {B : Mat m} (hB : B.PosSemidef)
    (hunit : IsUnit B.det) (q : Fin m → ℝ) {α : ℝ} (hα : 0≤α) :
    (B+α • vecMulVec q q)*rankOneInverseApproximation B q α B⁻¹=1 := by
  let T := B⁻¹
  let Q := vecMulVec q q
  let r := q ⬝ᵥ (B⁻¹ *ᵥ q)
  let β := rankOneInverseCoefficient B q α
  have hBT : B*T=1 := Matrix.mul_nonsing_inv B hunit
  have hBprod : B*(T*Q*T)=Q*T := by
    calc
      _ = (B*T)*Q*T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hBT,Matrix.one_mul]
  have hQprod : Q*(T*Q*T)=r • (Q*T) := by
    calc
      _ = (Q*T*Q)*T := by simp only [Matrix.mul_assoc]
      _ = (r • Q)*T := by rw [outer_inverse_outer]
      _ = _ := Matrix.smul_mul _ _ _
  have hden : 1+α*r≠0 := (rankOneInverseDenominator_pos hB q hα).ne'
  have hcoef : -β+α-α*β*r=0 := by
    change -(α/(1+α*r))+α-α*(α/(1+α*r))*r=0
    field_simp [hden]
    ring
  change (B+α • Q)*(T-β • (T*Q*T))=1
  calc
    _ = (1 : Mat m)+(-β+α-α*β*r) • (Q*T) := by
      simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,hBT,hBprod,hQprod]
      module
    _ = _ := by rw [hcoef,zero_smul,add_zero]

/-- A positive rank-one update of an invertible positive base has this
actual inverse; the denominator has no extra nonzero assumption. -/
theorem rankOne_inverse_eq {B : Mat m} (hB : B.PosSemidef) (hunit : IsUnit B.det)
    (q : Fin m → ℝ) {α : ℝ} (hα : 0≤α) :
    IsUnit (B+α • vecMulVec q q).det ∧
      (B+α • vecMulVec q q)⁻¹=rankOneInverseApproximation B q α B⁻¹ := by
  have hh := rankOne_mul_inverseApproximation hB hunit q hα
  exact ⟨Matrix.isUnit_det_of_right_inverse hh,Matrix.inv_eq_right_inv hh⟩

noncomputable def gramInverseApproximant (v : Fin m → Fin d → ℝ) (S : Mat m) : Mat m :=
  rankOneInverseApproximation (traceFreeGram v) (sampleNormVector v) (d : ℝ)⁻¹ S

/-- This is an identity for the actual original Gram matrix M, using its
actual trace-free base B. -/
theorem gramMatrix_inv_eq_rankOne (hd : d≠0) (v : Fin m → Fin d → ℝ)
    (hunit : IsUnit (traceFreeGram v).det) :
    IsUnit (gramMatrix v).det ∧ (gramMatrix v)⁻¹=gramInverseApproximant v (traceFreeGram v)⁻¹ := by
  rw [gramMatrix_eq_traceFreeGram_add_rankOne hd]
  exact rankOne_inverse_eq (traceFreeGram_posSemidef hd v) hunit _ (by positivity)

/-- The actual MP-window event on B supplies every invertibility premise
for the positive rank-one transfer to M. -/
theorem gramMatrix_inv_eq_rankOne_of_mp_window (hd : d≠0) (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB : QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    IsUnit (gramMatrix v).det ∧ (gramMatrix v)⁻¹=gramInverseApproximant v (traceFreeGram v)⁻¹ :=
  gramMatrix_inv_eq_rankOne hd v (MPInverse.isUnit_det_of_mp_window hγ hγ1 hB)

end EllipsoidFitting.Graph.GramRankOne

end

/-! ## `rank_one_inverse_error` -/

section

/-! # Stable deterministic polynomial inverse transfer through the actual rank-one update

The denominator is the genuine base-inverse denominator. Its positivity,
combined with the MP inverse lower bound, removes any sample-size loss from
the matrix approximation error. No random spectral confinement is asserted.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.GramRankOne

variable {d m : ℕ}

/-- The enlarged MP interval remains below four, hence its actual inverse
has a uniform positive lower bound one quarter. -/
theorem inverse_loewnerLB_of_mp_window {B : Mat m} {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB : QFBound (B-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    LoewnerLB B⁻¹ (1/4 : ℝ) := by
  have hs := MPInverse.isSymm_of_shifted_qfBound hB
  have hself : IsSelfAdjoint B := (Matrix.isHermitian_iff_isSymm.mpr hs).isSelfAdjoint
  have hu : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact MPInverse.isUnit_det_of_mp_window hγ hγ1 hB
  have hi : cfc (fun x : ℝ => x⁻¹) B=B⁻¹ := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using cfc_ringInverse_id (R := ℝ) B hu hself
  rw [← hi]
  apply loewnerLB_cfc hs
  intro x hx
  have hband := MPInverse.spectrum_abs_sub_le_of_shifted_qfBound hB hx
  have hl := MPInverse.mp_window_lower_bound hγ hγ1 hband
  have hxpos : 0< x := by linarith
  have hsqrt : Real.sqrt γ≤1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
  have hxh := (abs_le.mp hband).2
  have hx4 : x≤4 := by nlinarith
  have hh : (1/4 : ℝ)≤1/x := (le_div_iff₀ hxpos).mpr (by nlinarith)
  simpa only [one_div] using hh

end EllipsoidFitting.Graph.GramRankOne

end
