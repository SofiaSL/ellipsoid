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
import graph.linear_interval_one_gap
import graph.vertical.root.pair.chronological
import graph.pointed_label_gluing
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.fresh.sample_restriction
import graph.vertical.root.pair.generated.continuation_ledger
import graph.offdiag.gram.one_edge_loop
import graph.vertical.root.pair.deleted.row_paths
import graph.offdiag.gram.pure.detector_ratio
import graph.offdiag.schur.inverse.mixed_geometric_envelope

/-!
# Barecycle physical pointing

INERT74. Literal actual pure-cycle pointing and complete physical orientation weight. Periodic configurations are handled by the already checked source-root double count, not a free cyclic action.
-/

/-! ## `barecycle_physical_pointing` -/

section

/-! INERT74. Literal actual pure-cycle pointing and complete physical
orientation weight. Periodic configurations are handled by the already
checked source-root double count, not a free cyclic action. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse MPForcedRecurrence

private theorem bareCycle_rootFunctional_C_mul (p : ℝ[X]) (S : PowerSeries ℝ) (a : ℝ) :
    mpSeriesRootFunctional p (PowerSeries.C a*S)=a*mpSeriesRootFunctional p S := by
  unfold mpSeriesRootFunctional
  simp only [PowerSeries.coeff_C_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- This is the complete literal orientation sum with its genuine
finite d proper pair count d(d-1), not a numerical independent-color model. -/
theorem gramIndependentCycleWeightSeries_eq_physical_kernel
    (ell d m : ℕ) (hell : 0 < ell) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    gramIndependentCycleWeightSeries ell d m=
      PowerSeries.C ((gramFiniteFeatureScale d*γ)^ell)*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(2*ell) := by
  unfold gramIndependentCycleWeightSeries
  rw [gramBareCycleGeneratedColorWeight_sum_orientations ell hell d m hd hcal]

/-- Exact actual original pure slice, including its nonfree k/(2ell)
source-pointing normalization. The complete original polynomial stays signed. -/
theorem gramActualPureSliceFunctional_eq_physical_pointing
    (ell d m : ℕ) (hell : 2 ≤ ell) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (p : ℝ[X]) :
    gramActualPureSliceFunctional ell d m p=
      (((2*ell : ℕ) : ℝ)⁻¹)*
        ((gramFiniteFeatureScale d*γ)^ell*
          mpSeriesRootFunctional p
            ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(2*ell))) := by
  rw [gramActualPureSliceFunctional_eq_independent ell d m hell]
  change (((2*ell : ℕ) : ℝ)⁻¹)*mpSeriesRootFunctional p
    (gramIndependentCycleWeightSeries ell d m)=_
  rw [gramIndependentCycleWeightSeries_eq_physical_kernel ell d m (by omega) hd hcal,
    bareCycle_rootFunctional_C_mul]

/-- The physical bare-cycle weight cancels the full2ell response order;
the unfunded cycle length retains its geometric decay. -/
theorem gramActualPureSliceFunctional_inverse_pointed_geometric_abs_le
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (N ell : ℕ) (hell : 2 ≤ ell) :
    |gramActualPureSliceFunctional ell d m (mpInversePolynomial γ N)| ≤ 
      (((2*ell : ℕ) : ℝ)⁻¹)*((4*(31 : ℝ)^4)*(31/32 : ℝ)^(2*ell)) := by
  rw [gramActualPureSliceFunctional_eq_physical_pointing ell d m hell (by omega) hcal,
    abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    (gramActualBareCycle_inverse_root_abs_le hd hm hcal hγ hγ1 N ell (by omega))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem gramActualPureSliceFunctional_inverse_geometric_abs_le
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (N ell : ℕ) (hell : 2 ≤ ell) :
    |gramActualPureSliceFunctional ell d m (mpInversePolynomial γ N)| ≤ 
      (4*(31 : ℝ)^4)*(31/32 : ℝ)^(2*ell) := by
  have hb:=gramActualPureSliceFunctional_inverse_pointed_geometric_abs_le
    hd hm hcal hγ hγ1 N ell hell
  have hden : (1 : ℝ) ≤ ((2*ell : ℕ) : ℝ):=by exact_mod_cast (by omega : 1 ≤ 2*ell)
  have hi : (((2*ell : ℕ) : ℝ)⁻¹) ≤ 1:=by
    simpa only [inv_one] using inv_anti₀ zero_lt_one hden
  exact hb.trans ((mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (one_mul _))

/-- This controls precisely the checked actual no-attachment positive
pure sector, with all lengths and all original numerical weights retained.
It is not the complete positive-defect mean or a bound on the marked sector. -/
theorem gramActualPurePositiveInverseMoment_abs_le
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (N : ℕ) :
    |gramActualPurePositivePolynomialMoment d m (mpInversePolynomial γ N)| ≤ 
      (4*(31 : ℝ)^4)*17 := by
  have hdeg : (mpInversePolynomial γ N).natDegree ≤ 2*(N+1):=
    (mpInversePolynomial_natDegree_le γ N).trans (by omega)
  rw [gramActualPurePositivePolynomialMoment_eq_slices N d m _ hdeg]
  have hterm (r : ℕ) (hr : r∈Finset.range (N+1)) :
      |if r=0 then 0 else gramActualPureSliceFunctional (r+1) d m (mpInversePolynomial γ N)| ≤ 
      (4*(31 : ℝ)^4)*((31/32 : ℝ)^2)^r := by
    by_cases hr0 : r=0
    · rw [ite_eq_left hr0,abs_zero]
      positivity
    · rw [ite_eq_right hr0]
      have hb:=gramActualPureSliceFunctional_inverse_geometric_abs_le
        hd hm hcal hγ hγ1 N (r+1) (by omega)
      have hp : (31/32 : ℝ)^(2*(r+1)) ≤ ((31/32 : ℝ)^2)^r := by
        rw [show 2*(r+1)=2*r+2 by omega,pow_add,pow_mul]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      exact hb.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  calc
    _ ≤ ∑r∈Finset.range (N+1),
      |if r=0 then 0 else gramActualPureSliceFunctional (r+1) d m (mpInversePolynomial γ N)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑r∈Finset.range (N+1),(4*(31 : ℝ)^4)*((31/32 : ℝ)^2)^r :=
      Finset.sum_le_sum hterm
    _=(4*(31 : ℝ)^4)*(∑r∈Finset.range (N+1),((31/32 : ℝ)^2)^r) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (4*(31 : ℝ)^4)*17 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hg:=finite_geometric_mass_le (sq_nonneg (31/32 : ℝ))
        (by norm_num : (31/32 : ℝ)^2 < 1) (Finset.range (N+1))
      exact hg.trans (by norm_num)

end EllipsoidFitting.Graph.CompressedLiftGram

end
