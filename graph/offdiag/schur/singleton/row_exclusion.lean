import graph.offdiag.gram.ordered.gap_mp_series
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import graph.finite.exceptional_count
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.diagonal_mixed_root_wick
import graph.vertical.initial.local.source
import graph.vertical.initial.source.row_pruning
import graph.wick.copy_partition
import Mathlib.Data.ZMod.Basic
import graph.matching.fiber_uncut_row_label
import graph.finite.quotient.boundary_merge
import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import graph.stationary.one_walk_clean_raw
import graph.offdiag.schur.stationary.source
import graph.multi.walk.source_model
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.schur.projected_deficit_decomposition
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.polynomial.matrix_norm_moments
import graph.projected.identity
import graph.middle.tail_envelope
import graph.wick.matching_edge_chart
import graph.two.slot_row_mate_recovery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import graph.coefficient_contraction
import Mathlib.Data.Fintype.Pi
import graph.finite.incidence
import graph.vertical.stem.row_depth_split
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.linear_interval_one_gap
import graph.vertical.root.pair.generated.continuation_ledger
import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.finite.uniform_coordinate_restriction
import graph.cycle_ownership
import graph.three
import graph.horizontal.source
import Mathlib.Algebra.Order.Ring.Pow
import graph.vertical.initial.mp_defect
import graph.finite.partition.opened_kernel
import graph.offdiag.schur.root.h2_angular_receiver
import graph.seeded_quartic_row_map_count
import graph.two.matching
import graph.stationary.source_singleton
import graph.stationary.source_singleton_circle_kernel
import graph.stationary.source_terminal_singleton_labels
import graph.finite.quotient.singleton_sector_counts
import graph.multi.walk.clean.ends
import graph.offdiag.schur.clean.partner_transport

/-!
# Row exclusion

The exact signed binomial singleton transform composed with the complete leading-tree convolution is the whole MP gap series. Every length is summed before any absolute value is taken.
-/

/-! ## `forest_kernel` -/

section

/-! The exact signed binomial singleton transform composed with the
complete leading-tree convolution is the whole MP gap series. Every
length is summed before any absolute value is taken. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem singletonForest_power_coeff_zero (M : PowerSeries ℝ) (γ : ℝ)
    (k r : ℕ) (hkr : k < r) :
    PowerSeries.coeff k ((PowerSeries.C γ*PowerSeries.X*M)^r)=0 := by
  have he : (PowerSeries.C γ*PowerSeries.X*M)^r=
      PowerSeries.X^r*(PowerSeries.C γ*M)^r := by rw [←mul_pow];congr 1;ring
  rw [he,PowerSeries.coeff_X_pow_mul',ite_eq_right (by omega)]

private theorem singletonForest_subst_coeff (M F : PowerSeries ℝ) (γ : ℝ)
    (k L : ℕ) (hk : k ≤ L) :
    PowerSeries.coeff k (F.subst (PowerSeries.C γ*PowerSeries.X*M))=
      ∑ r ∈ Finset.range (L+1),PowerSeries.coeff r F*
        PowerSeries.coeff k ((PowerSeries.C γ*PowerSeries.X*M)^r) := by
  have hA : PowerSeries.constantCoeff (PowerSeries.C γ*PowerSeries.X*M)=0 := by simp
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hA)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro r hr
  by_contra hnot
  have hkr : k < r := by
    have hh : ¬r < L+1 := fun hh=>hnot (Finset.mem_range.mpr hh)
    omega
  apply hr
  change PowerSeries.coeff r F*PowerSeries.coeff k ((PowerSeries.C γ*PowerSeries.X*M)^r)=0
  rw [singletonForest_power_coeff_zero M γ k r hkr,mul_zero]

private theorem singletonForest_mul_subst_coeff (M B F : PowerSeries ℝ) (γ : ℝ) (k : ℕ) :
    PowerSeries.coeff k (B*F.subst (PowerSeries.C γ*PowerSeries.X*M))=
      ∑ r ∈ Finset.range (k+1),PowerSeries.coeff r F*
        PowerSeries.coeff k (B*(PowerSeries.C γ*PowerSeries.X*M)^r) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _=∑ j ∈ Finset.range (k+1),∑ r ∈ Finset.range (k+1),
        PowerSeries.coeff r F*(PowerSeries.coeff j B*
          PowerSeries.coeff (k-j) ((PowerSeries.C γ*PowerSeries.X*M)^r)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [singletonForest_subst_coeff M F γ (k-j) k (Nat.sub_le k j),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _=∑ r ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),
        PowerSeries.coeff r F*(PowerSeries.coeff j B*
          PowerSeries.coeff (k-j) ((PowerSeries.C γ*PowerSeries.X*M)^r)) := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]

theorem singletonForest_gap_power_identity (d m n : ℕ) :
    (gramIndependentGapWeightSeries d m)^(n+1)=
      (gramLocalTreeWeightSeries d m)^(n+1)*
        (PowerSeries.mk (fun r=>(Nat.choose (n+r) n : ℝ))).subst
          (PowerSeries.C (2*(m : ℝ)*(d : ℝ)⁻¹^2)*PowerSeries.X*gramLocalTreeWeightSeries d m) := by
  let M:=gramLocalTreeWeightSeries d m
  let L:=gramOrderedUnitWeightSeries d m
  let γ:=2*(m : ℝ)*(d : ℝ)⁻¹^2
  let A:=PowerSeries.C γ*PowerSeries.X*M
  have hA : PowerSeries.constantCoeff A=0 := by simp [A]
  let E:=PowerSeries.substAlgHom (R:=ℝ) (S:=ℝ) (PowerSeries.HasSubst.of_constantCoeff_zero' hA)
  have hEL : E (PowerSeries.mk 1)=L := by
    have he:=congrArg E (PowerSeries.mk_one_mul_one_sub_eq_one ℝ)
    rw [map_mul,map_sub,map_one,PowerSeries.substAlgHom_X] at he
    have hL : L*(1-A)=1 := gramOrderedUnitWeightSeries_inverse d m
    calc
      E (PowerSeries.mk 1)=E (PowerSeries.mk 1)*((1-A)*L) := by rw [mul_comm (1-A),hL,mul_one]
      _=L := by rw [←mul_assoc,he,one_mul]
  have hpow : E (PowerSeries.mk (fun r=>(Nat.choose (n+r) n : ℝ)))=L^(n+1) := by
    rw [←PowerSeries.mk_one_pow_eq_mk_choose_add ℝ n,map_pow,hEL]
  have hsub : (PowerSeries.mk (fun r=>(Nat.choose (n+r) n : ℝ))).subst A=L^(n+1) := by
    simpa only [E,PowerSeries.coe_substAlgHom] using hpow
  change (gramIndependentGapWeightSeries d m)^(n+1)=M^(n+1)*
    (PowerSeries.mk (fun r=>(Nat.choose (n+r) n : ℝ))).subst A
  rw [hsub,gramIndependentGapWeightSeries_eq_mul,mul_pow]
  ring

/-- Exact finite convolution: leading forests and all singleton tokens
form one complete independent gap. No lengthwise absolute sum occurs. -/
theorem singletonForest_gap_power_coeff (d m n k : ℕ) :
    PowerSeries.coeff k ((gramIndependentGapWeightSeries d m)^(n+1))=
      ∑ r ∈ Finset.range (k+1),(Nat.choose (n+r) n : ℝ)*
        (2*(m : ℝ)*(d : ℝ)⁻¹^2)^r*
          PowerSeries.coeff (k-r) ((gramLocalTreeWeightSeries d m)^(n+r+1)) := by
  rw [singletonForest_gap_power_identity,
    singletonForest_mul_subst_coeff]
  apply Finset.sum_congr rfl
  intro r hr
  rw [PowerSeries.coeff_mk]
  have hrk : r ≤ k := by have hh:=Finset.mem_range.mp hr;omega
  let M:=gramLocalTreeWeightSeries d m
  let γ:=2*(m : ℝ)*(d : ℝ)⁻¹^2
  have he : M^(n+1)*(PowerSeries.C γ*PowerSeries.X*M)^r=
      PowerSeries.C (γ^r)*(PowerSeries.X^r*M^(n+r+1)) := by
    rw [mul_pow,mul_pow,show (PowerSeries.C γ)^r=PowerSeries.C (γ^r) from (map_pow PowerSeries.C γ r).symm]
    rw [show n+r+1=(n+1)+r by omega,pow_add]
    ring
  change _*PowerSeries.coeff k (M^(n+1)*(PowerSeries.C γ*PowerSeries.X*M)^r)=_
  rw [he,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',ite_eq_left hrk]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
