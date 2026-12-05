import graph.horizontal.initial_collision_decomposition
import graph.coefficient_bounds
import graph.semicircle.recurrence
import graph.backtrack_leading_covariance
import graph.exceptional.zero
import quantitative.decorations
import graph.overlap.dimension_bound
import graph.overlap.rough_count
import Mathlib.Algebra.Order.Field.GeomSum
import graph.unrestricted_wick_pairing_count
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
import graph.trace.overlap
import graph.exact_covariance
import Mathlib.Data.Fintype.Vector
import graph.proper.correction
import graph.coefficient_contraction
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.gaussian.fourier
import graph.rectangular_collision_intervals
import graph.first.reuse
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
import graph.polynomial.matrix_norm_moments
import graph.vertical.root.pair.generated.continuation_ledger

/-!
# Source

Actual source and used-row high-probability bounds
-/

/-! ## `source_probability` -/

section

/-! # Actual source and used-row high-probability bounds

The true finite horizontal moments give terminal source control without an
input radius RH. Zero coefficient budgets are included by the zero-moment
argument, rather than dividing by a possibly zero source radius.
-/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalSourceMoments
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
open VerticalMPCollision

private theorem qfBound_of_symmetric_norm {n : ℕ} {M : Mat n} {B : ℝ}
    (hM : M.IsSymm) (hB : ‖M‖ ≤ B) : QFBound M B := by
  by_cases hn : n=0
  · subst n
    refine ⟨hM,?_⟩
    intro x
    simp
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have hsa : IsSelfAdjoint M := (isHermitian_iff_isSymm.mpr hM).isSelfAdjoint
  have h : QFBound (cfc (id : ℝ → ℝ) M) B := QFBound_cfc hM fun x hx => by
    simpa only [id_eq,Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hx).trans hB
  simpa only [cfc_id ℝ M hsa] using h

/-- Markov at four times the actual moment radius; no positive-radius
premise is needed, so zero horizontal inputs are included. -/
theorem norm_failure_le_quarter_moment_radius {d m n k : ℕ}
    (X : (Fin m → Fin d → ℝ) → Mat n)
    (hX : ∀ i j,IsPolyFn (fun v => X v i j)) (hk : 0< k)
    {R : ℝ} (hR : 0 ≤ R)
    (hmoment : (∫ v,‖X v‖^k ∂gaussianSample d m) ≤ (d : ℝ)*R^k) :
    gaussianSample d m {v | 4*R<‖X v‖} ≤ ENNReal.ofReal ((d : ℝ)/4^k) := by
  have hint := integrable_polynomial_matrix_norm_pow X hX k
  by_cases hRzero : R=0
  · subst R
    have hi : (∫ v,‖X v‖^k ∂gaussianSample d m)=0 := by
      apply le_antisymm
      · simpa only [zero_pow (by omega : k≠0),mul_zero] using hmoment
      · exact integral_nonneg (fun v => pow_nonneg (norm_nonneg _) _)
    have hae := (integral_eq_zero_iff_of_nonneg (fun v => pow_nonneg (norm_nonneg (X v)) k) hint).mp hi
    have hz : gaussianSample d m {v | 4*(0 : ℝ)<‖X v‖}=0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with v hv
      have hn : ‖X v‖=0 := by
        by_contra hn
        exact pow_ne_zero k hn (by simpa only [Pi.zero_apply] using hv)
      simp only [hn,mul_zero,lt_self_iff_false,not_false_eq_true]
    rw [hz]
    exact bot_le
  have hRpos : 0< R := lt_of_le_of_ne hR (Ne.symm hRzero)
  have hden : 0<(4*R)^k := pow_pos (by positivity) _
  have hsub (v : Fin m → Fin d → ℝ) (hv : 4*R<‖X v‖) :
      1 ≤ ‖X v‖^k/(4*R)^k := by
    apply (le_div_iff₀ hden).mpr
    simpa only [one_mul] using pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4*R) hv.le k
  calc
    _ ≤ ENNReal.ofReal (∫ v,‖X v‖^k/(4*R)^k ∂gaussianSample d m) :=
      (hint.div_const _).measure_le_integral
        (Eventually.of_forall (fun v => div_nonneg (pow_nonneg (norm_nonneg _) _) hden.le)) hsub
    _ ≤ ENNReal.ofReal (((d : ℝ)*R^k)/(4*R)^k) := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_div]
      exact div_le_div_of_nonneg_right hmoment hden.le
    _ = _ := by
      congr 1
      rw [mul_pow]
      field_simp [hRzero,pow_ne_zero k hRzero]

theorem qfBound_failure_le_quarter_moment_radius {d m n k : ℕ}
    (X : (Fin m → Fin d → ℝ) → Mat n)
    (hX : ∀ i j,IsPolyFn (fun v => X v i j)) (hsymm : ∀ v,(X v).IsSymm)
    (hk : 0< k) {R : ℝ} (hR : 0 ≤ R)
    (hmoment : (∫ v,‖X v‖^k ∂gaussianSample d m) ≤ (d : ℝ)*R^k) :
    gaussianSample d m {v | ¬QFBound (X v) (4*R)} ≤ ENNReal.ofReal ((d : ℝ)/4^k) := by
  apply (measure_mono (show {v | ¬QFBound (X v) (4*R)}⊆{v | 4*R<‖X v‖} from ?_)).trans
    (norm_failure_le_quarter_moment_radius X hX hk hR hmoment)
  intro v hv
  exact lt_of_not_ge (fun hn => hv (qfBound_of_symmetric_norm (hsymm v) hn))

/-- The actual prescribed trace order pays an inverse-square failure budget. -/
theorem eventually_sharpened_source_Markov_ratio (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop,(d : ℝ)/4^(2*sharpenedTraceOrder ε d) ≤ 1/(8*(d : ℝ)^2) := by
  filter_upwards [eventually_sharpenedTraceOrder ε,eventually_ge_atTop (8 : ℕ)] with d ho hd
  have hd8 : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ)< d := by linarith
  have hm := mul_le_mul_of_nonneg_left ho.2.2.2.1
    (Nat.cast_nonneg (sharpenedTraceOrder ε d))
  have hq : 3*Real.log (d : ℝ) ≤ (sharpenedTraceOrder ε d : ℝ) := by
    nlinarith [ho.2.2.2.2,Real.log_nonneg (show (1 : ℝ) ≤ d by linarith)]
  have hb := dimension_add_one_le_two_pow (by omega : 2 ≤ d) hq
  have hpow : (d : ℝ)^4 ≤ (4 : ℝ)^(2*sharpenedTraceOrder ε d) := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith : (d : ℝ) ≤ 2^sharpenedTraceOrder ε d) 4
    apply hh.trans_eq
    rw [←pow_mul,show sharpenedTraceOrder ε d*4=2*(2*sharpenedTraceOrder ε d) by omega,pow_mul]
    norm_num
  have hdim : 8*(d : ℝ)^3 ≤ (d : ℝ)^4 := by
    have hh := mul_le_mul_of_nonneg_right hd8 (pow_nonneg hd0.le 3)
    nlinarith
  apply (div_le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ)<4) _)
    (by positivity : (0 : ℝ)<8*(d : ℝ)^2)).mpr
  nlinarith

theorem usedRowCorrection_isPolyFn {d m : ℕ} (H : FramedCombination) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => usedRowCorrection v H i j) := by
  simpa only [usedRowCorrection_eq_sum,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.add_apply,Matrix.transpose_apply,smul_eq_mul] using
    IsPolyFn.sum H.support (fun τ _ =>
      ((((τ.toShape.matrix_isPolyFn i j).add (τ.toShape.matrix_isPolyFn j i)).smul
        ((τ.squares : ℝ)/(d : ℝ)^2)).smul (H τ)))

theorem usedRowCorrection_isSymm {d m : ℕ} (v : Fin m → Fin d → ℝ) (H : FramedCombination) :
    (usedRowCorrection v H).IsSymm := by
  change (usedRowCorrection v H).transpose=usedRowCorrection v H
  simp only [usedRowCorrection,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose]
  rw [add_comm]

end EllipsoidFitting.Graph.HorizontalSourceMoments

end
