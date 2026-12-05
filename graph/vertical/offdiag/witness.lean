import graph.vertical.offdiag.actual_witness
import graph.offdiag.gram.actual.mp_window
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
import graph.offdiag.schur.full_error_lift_energy
import graph.wishart.projected_identity_event

/-!
# Witness

This module collects the following parts, each in its own section:

- `witness_eventual`: The actual first vertical long-cap estimate
- `witness_h2_gate`
-/

/-! ## `witness_eventual` -/

section

/-! # The actual first vertical long-cap estimate

The concrete witness uses the actual enlarged raw cutoff minus its two
padding levels. Its diagonal term is retained jointly with corrPrimal;
only the genuine offdiagonal MP window and one sample-energy tail fail.
-/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open CompressedLiftGram MPInverse VerticalInverse OriginalEstimatesProof

theorem eventually_offdiagActualVerticalWitness_failure_le (κ : ℝ) (hκ : 640≤κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ R : ℝ)
      (H : (Fin m → Fin d → ℝ) → Mat d),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4≤γ → γ≤3/4 → 0≤ R →
      gaussianSample d m {v | QFBound (H v) R ∧ ¬QFBound
        (offdiagActualVerticalWitness v γ (mpLongInverseCap κ d N-2) (H v)+corrPrimal v γ (H v))
        (4000000*(1+R)/(d : ℝ)^2)}≤ ENNReal.ofReal (3/(8*(d : ℝ)^2)):=by
  have hlog:∀ᶠ d : ℕ in atTop,(1 : ℝ)≤ Real.log (d : ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_mp_inverse_tail_at_long_cap κ hκ,
    eventually_offdiagGram_window_failure_le,eventually_ge_atTop (1 : ℕ),hlog]
    with d hcap hwindow hd hlog m N γ R H hcal hγ0 hγ1 hR
  have hdpos:0 < d:=by omega
  have hdR:(1 : ℝ)≤ d:=by exact_mod_cast hd
  have hd0:(d : ℝ)≠0:=by exact_mod_cast hdpos.ne'
  let T:=mpLongInverseCap κ d N
  let L:=T-2
  let η:ℝ:=2/(d : ℝ)^10
  have hT:2≤ T:=by
    have hc:κ*Real.log (d : ℝ)≤(Nat.ceil (κ*Real.log (d : ℝ)) : ℝ):=Nat.le_ceil _
    have hlarge:(2 : ℝ)≤(Nat.ceil (κ*Real.log (d : ℝ)) : ℝ):=by nlinarith
    have hn:2≤ Nat.ceil (κ*Real.log (d : ℝ)):=by exact_mod_cast hlarge
    dsimp only [T,mpLongInverseCap]
    omega
  have hη:0≤η:=by positivity
  have htail:200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L≤η:=by
    have hb:=hcap N
    rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d)] at hb
    have hb':200*((T+2 : ℕ) : ℝ)*(15/16 : ℝ)^T≤1/(d : ℝ)^10:=by
      simpa only [T,mpLongInverseCap,one_div,Real.rpow_ofNat] using hb
    exact (mpInverseTail_sub_two_le T hT).trans
      (by simpa only [η,mul_one_div] using mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ)≤2))
  have hm:(m : ℝ)≤(d : ℝ)^2/2:=by
    have hd2:0 < (d : ℝ)^2:=sq_pos_of_ne_zero hd0
    have hh:2*((m : ℝ)/(d : ℝ)^2)≤1:=by linarith
    have hh':(m : ℝ)/(d : ℝ)^2≤1/2:=by linarith
    exact (div_le_iff₀ hd2).mp hh' |>.trans_eq (by ring)
  have hpoint (v : Fin m → Fin d → ℝ) (hH : QFBound (H v) R)
      (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)))
      (he : sampleSquaredNormSum v≤4*(d : ℝ)^4) :
      QFBound (offdiagActualVerticalWitness v γ L (H v)+corrPrimal v γ (H v))
        (4000000*(1+R)/(d : ℝ)^2):=by
    apply (offdiagActualVerticalWitness_qfBound v hγ0 hγ1 hH hR hη hG L htail).mono
    have hs:=pow_le_pow_left₀ (sampleSquaredNormSum_nonneg v) he 2
    have hp:(1 : ℝ)≤(d : ℝ)^8:=one_le_pow₀ hdR
    calc
      _≤η*R*(256+102408*(4*(d : ℝ)^4)^2):=
        mul_le_mul_of_nonneg_left (by nlinarith only [hs]) (mul_nonneg hη hR)
      _≤3277568*R/(d : ℝ)^2:=by
        dsimp only [η]
        field_simp [hd0]
        nlinarith
      _≤_:=div_le_div_of_nonneg_right (by nlinarith only [hR]) (sq_nonneg _)
  have hsub:{v | QFBound (H v) R ∧ ¬QFBound
      (offdiagActualVerticalWitness v γ (mpLongInverseCap κ d N-2) (H v)+corrPrimal v γ (H v))
      (4000000*(1+R)/(d : ℝ)^2)}⊆
      {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))} ∪
        {v | 4*(d : ℝ)^4 < sampleSquaredNormSum v}:=by
    intro v hv
    by_cases hG:QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))
    · by_cases he:4*(d : ℝ)^4 < sampleSquaredNormSum v
      · exact Or.inr he
      · exact False.elim (hv.2 (hpoint v hv.1 hG (le_of_not_gt he)))
    · exact Or.inl hG
  calc
    _≤_:=measure_mono hsub
    _≤_:=measure_union_le _ _
    _≤ ENNReal.ofReal (1/(4*(d : ℝ)^2))+ENNReal.ofReal (1/(8*(d : ℝ)^2)):=
      add_le_add (hwindow m γ hcal hγ0 hγ1) (sampleSquaredNormSum_tail_four_dimension_four hdpos hm)
    _=ENNReal.ofReal (3/(8*(d : ℝ)^2)):=by
      rw [←ENNReal.ofReal_add (by positivity : (0 : ℝ)≤1/(4*(d : ℝ)^2))
        (by positivity : (0 : ℝ)≤1/(8*(d : ℝ)^2))]
      congr 1
      field_simp [hd0]
      ring

end EllipsoidFitting.Graph.HorizontalMPEvolution

end
