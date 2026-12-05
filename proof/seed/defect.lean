import proof.seed.middle
import graph.horizontal.mp_whole_terminal_bound
import graph.vertical.finite.forcing
import graph.offdiag.gram.tight_window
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
import proof.common
import graph.horizontal.scaling
import graph.offdiag.graph_terminal_decay
import graph.vertical.mp_collision_recurrence
import graph.very_long_seed_tail
import graph.sharpened_truncation
import graph.vertical.limits
import quantitative.rounding_asymptotics

/-!
# The four parts of the seed graph defect

Whenever both Gram matrices are invertible (in particular on the off-diagonal Gram window), the
seed graph-defect matrix `rawSeedLeading T - offDiagPart (seedInverseApproximant T)` splits
exactly into four parts:

* `offdiagLift ((p_T(G) - G⁻¹) η)`, the inverse-polynomial error of the raw seed polynomial
  `p_T = seedRawInversePolynomial`; it is `O(d^(-2))` at every long cap
  (`eventually_seed_polynomial_error_le`);
* `offdiagInverseProjection (diagonalPart calR)`, the correction between the compressed and the
  full Gram inverse (`offDiagPart_calR_eq`);
* `seedCollisionResponse T`, the raw seed minus its polynomial mode, a polynomial random matrix;
* the off-diagonal part of the long-cap inverse error, bounded pointwise by S2.

The off-diagonal window costs `1/32` of the small failure
(`eventually_offdiagWindow_failure_le`). No bound on the second or third part is supplied by
this module. Nothing here is admitted.
-/

open Matrix Polynomial MeasureTheory Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation
open HorizontalMPEvolution WrapTelescope MPInverse MPForcedRecurrence CompressedLiftGram

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-! ## Objects -/

/-- The raw seed polynomial: the raw multipliers applied to the signed MP orthogonal modes
`(-1)^l P_l`. -/
noncomputable def seedRawInversePolynomial (z : ℝ) (T : ℕ) : ℝ[X] :=
  ∑ l ∈ Finset.range (T + 1), (rawPathCutMultiplier z T l * (-1 : ℝ) ^ l) • mpOrthogonal z l

/-- The raw seed minus the off-diagonal lift of its polynomial mode `p_T(G) η`, where `G` is the
compressed Gram. This is a polynomial random matrix. -/
noncomputable def seedCollisionResponse {d s : ℕ} (v : Fin s → Fin d → ℝ) (z : ℝ) (T : ℕ) :
    Mat d :=
  rawSeedLeading v z T -
    offdiagLift v (aeval (offdiagGram v) (seedRawInversePolynomial z T) *ᵥ eta v)

/-- The literal off-diagonal Gram window, at the `1001/1000` ratio of `SeedWindowGood`. For
`1/4 ≤ z ≤ 3/4` it makes both Gram matrices invertible. -/
def OffdiagWindowGood {d s : ℕ} (z : ℝ) (v : Fin s → Fin d → ℝ) : Prop :=
  QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ))

/-! ## Supporting identities and bounds -/

/-- The two off-diagonal operations agree. -/
theorem offDiagPart_eq_offdiagProjection {d : ℕ} (X : Mat d) :
    offDiagPart X = offdiagProjection d X := by
  ext i j
  by_cases h : i = j <;> simp [offDiagPart, diagPart, SeedAlgebra.seedOffDiag, h]

/-- The off-diagonal part of `calR` is the compressed inverse lift of `eta` minus the
compressed inverse projection of the diagonal of `calR`. -/
theorem offDiagPart_calR_eq {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det) :
    offDiagPart (calR v) =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ eta v) -
        offdiagInverseProjection v (diagonalPart (calR v)) := by
  have hcal : calR v = liftMap v ((gramMatrix v)⁻¹ *ᵥ eta v) := rfl
  have hoff : offDiagPart (calR v) = offdiagLift v ((gramMatrix v)⁻¹ *ᵥ eta v) := by
    rw [offDiagPart_eq_offdiagProjection, hcal]
    rfl
  have hsplit : offDiagPart (calR v) = calR v - diagonalPart (calR v) := by
    rw [offDiagPart_eq_offdiagProjection, diagonalPart]
    abel
  have hGw : offdiagGram v *ᵥ ((gramMatrix v)⁻¹ *ᵥ eta v) =
      eta v - constraintMap v (diagonalPart (calR v)) := by
    rw [← constraintMap_offdiagLift, ← hoff, hsplit, map_sub, hcal, constraintMap_liftMap,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  have hw : (gramMatrix v)⁻¹ *ᵥ eta v =
      (offdiagGram v)⁻¹ *ᵥ (eta v - constraintMap v (diagonalPart (calR v))) := by
    rw [← hGw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
  rw [hoff, hw, Matrix.mulVec_sub, map_sub]
  rfl

/-- On the seed and off-diagonal windows, the raw seed polynomial inverts the compressed Gram
up to `d^(-2)` after the eta lift, at every long cap. -/
theorem eventually_seed_polynomial_error_le (h : AdmissibleFamily ε a m γ) (κ : ℝ)
    (hκ : 1280 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ (N : ℕ) (v : Fin (m d) → Fin d → ℝ),
      SeedWindowGood (γ d) v → OffdiagWindowGood (γ d) v →
      QFBound (offdiagLift v ((aeval (offdiagGram v)
          (seedRawInversePolynomial (γ d) (mpLongInverseCap κ d N)) - (offdiagGram v)⁻¹) *ᵥ eta v))
        (C * (d : ℝ) ^ (-2 : ℝ)) := by
  refine ⟨80, by norm_num, ?_⟩
  have hlog : ∀ᶠ d : ℕ in atTop, (1 : ℝ) ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_mp_inverse_tail_le_dimension_tenth 640 le_rfl,
    h.calibrated, h.aspect_range, hlog, eventually_ge_atTop (1 : ℕ)]
    with d htail hcal hwindow hlogd hd N v hg hG
  have hG' : QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001 / 1000 : ℝ)) := hG
  have hdpos : 0 < d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdR0 : (0 : ℝ) < d := by exact_mod_cast hdpos
  -- the sample count is at most `d^2`
  have hm2 : (m d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hu := hwindow.2
    rw [hcal, aspect] at hu
    have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)).mp hu
    linarith [sq_nonneg (d : ℝ)]
  have hm4 : (m d : ℝ) ≤ (d : ℝ) ^ 4 :=
    hm2.trans (pow_le_pow_right₀ hdR (by norm_num : (2 : ℕ) ≤ 4))
  -- the long cap is `L + 2` with `640 * log d ≤ L`
  have hlog0 : 0 ≤ Real.log (d : ℝ) := by linarith
  have hTge : κ * Real.log (d : ℝ) ≤ (mpLongInverseCap κ d N : ℝ) := by
    have h1 : κ * Real.log (d : ℝ) ≤ (Nat.ceil (κ * Real.log (d : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (κ * Real.log (d : ℝ)) ≤ mpLongInverseCap κ d N := le_max_right _ _
    exact h1.trans (by exact_mod_cast h2)
  have hT1280 : 1280 * Real.log (d : ℝ) ≤ (mpLongInverseCap κ d N : ℝ) :=
    (mul_le_mul_of_nonneg_right hκ hlog0).trans hTge
  have hT2 : 2 ≤ mpLongInverseCap κ d N := by
    have hr : (2 : ℝ) ≤ (mpLongInverseCap κ d N : ℝ) := by linarith
    exact_mod_cast hr
  obtain ⟨L, hL⟩ : ∃ L : ℕ, mpLongInverseCap κ d N = L + 2 := ⟨mpLongInverseCap κ d N - 2, by omega⟩
  have hLlog : 640 * Real.log (d : ℝ) ≤ (L : ℝ) := by
    have hc : (mpLongInverseCap κ d N : ℝ) = (L : ℝ) + 2 := by exact_mod_cast hL
    linarith
  rw [hL]
  -- split the raw seed polynomial into the MP inverse polynomial and two tail modes
  have hz1 : γ d ≠ 1 := (by linarith [hwindow.2] : γ d < 1).ne
  have hpoly : seedRawInversePolynomial (γ d) (L + 2) =
      mpInversePolynomial (γ d) L +
        (firstTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 1)) • mpOrthogonal (γ d) (L + 1) +
        (secondTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 2)) • mpOrthogonal (γ d) (L + 2) := by
    have hcut := rawPathCut_sum (γ d) hz1 L (fun l => (-1 : ℝ) ^ l • mpOrthogonal (γ d) l)
    have hinv : mpInversePolynomial (γ d) L =
        ∑ l ∈ Finset.range (L + 1), (-1 : ℝ) ^ l • mpOrthogonal (γ d) l :=
      Finset.sum_congr rfl fun l _ => (signedOrthogonalMode_eq_polynomial_sign (γ d) l).symm
    calc seedRawInversePolynomial (γ d) (L + 2)
        = ∑ l ∈ Finset.range (L + 3),
            rawPathCutMultiplier (γ d) (L + 2) l • ((-1 : ℝ) ^ l • mpOrthogonal (γ d) l) := by
          unfold seedRawInversePolynomial
          apply Finset.sum_congr rfl
          intro l _
          exact mul_smul _ _ _
      _ = (∑ l ∈ Finset.range (L + 1), (-1 : ℝ) ^ l • mpOrthogonal (γ d) l) +
            ((1 - 2 * γ d) / (1 - γ d) ^ 2) • ((-1 : ℝ) ^ (L + 1) • mpOrthogonal (γ d) (L + 1)) +
            (1 / (1 - γ d) ^ 2) • ((-1 : ℝ) ^ (L + 2) • mpOrthogonal (γ d) (L + 2)) := hcut
      _ = mpInversePolynomial (γ d) L +
            (firstTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 1)) • mpOrthogonal (γ d) (L + 1) +
            (secondTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 2)) • mpOrthogonal (γ d) (L + 2) := by
          rw [hinv]
          simp only [firstTailMultiplier, secondTailMultiplier, smul_smul]
  have haeval : aeval (offdiagGram v) (seedRawInversePolynomial (γ d) (L + 2)) -
        (offdiagGram v)⁻¹ =
      (aeval (offdiagGram v) (mpInversePolynomial (γ d) L) - (offdiagGram v)⁻¹) +
        (firstTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 1)) •
          aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 1)) +
        (secondTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 2)) •
          aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 2)) := by
    rw [hpoly, map_add, map_add, map_smul, map_smul]
    abel
  -- operator-norm bounds on the three pieces
  set η : ℝ := (d : ℝ) ^ (-10 : ℝ) with hη_def
  have hη0 : 0 ≤ η := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have e0 : ‖aeval (offdiagGram v) (mpInversePolynomial (γ d) L) - (offdiagGram v)⁻¹‖ ≤ η :=
    (mpInversePolynomial_matrix_error hwindow.1 hwindow.2 hG' L).2.trans (htail L hLlog)
  have eo (n : ℕ) (hn : 640 * Real.log (d : ℝ) ≤ n) :
      200 * ‖aeval (offdiagGram v) (mpOrthogonal (γ d) n)‖ ≤ η := by
    have ho := MPInsertion.norm_aeval_mpOrthogonal_le_of_mp_window hwindow.1 hwindow.2 hG' n
    have hc : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
    calc 200 * ‖aeval (offdiagGram v) (mpOrthogonal (γ d) n)‖
        ≤ 200 * (((n + 2 : ℕ) : ℝ) * (15 / 16 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (ho.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
            (by norm_num)
      _ = 200 * ((n + 2 : ℕ) : ℝ) * (15 / 16 : ℝ) ^ n := by ring
      _ ≤ η := htail n hn
  have e1 := eo (L + 1) (by push_cast; linarith)
  have e2 := eo (L + 2) (by push_cast; linarith)
  have hmult := tail_multiplier_abs_le (γ d) (by linarith [hwindow.1]) hwindow.2
  have hE : ‖aeval (offdiagGram v) (seedRawInversePolynomial (γ d) (L + 2)) -
      (offdiagGram v)⁻¹‖ ≤ 2 * η := by
    rw [haeval]
    have hn1 : ‖(firstTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 1)) •
          aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 1))‖ =
        |firstTailMultiplier (γ d)| * ‖aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 1))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hn2 : ‖(secondTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 2)) •
          aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 2))‖ =
        |secondTailMultiplier (γ d)| * ‖aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 2))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hk1 : |firstTailMultiplier (γ d)| *
          ‖aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 1))‖ ≤
        32 * ‖aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 1))‖ :=
      mul_le_mul_of_nonneg_right hmult.1 (norm_nonneg _)
    have hk2 : |secondTailMultiplier (γ d)| *
          ‖aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 2))‖ ≤
        32 * ‖aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 2))‖ :=
      mul_le_mul_of_nonneg_right hmult.2 (norm_nonneg _)
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [hn1, hn2]
    linarith
  -- entrywise bound, eta lift, and removal of the diagonal
  set E := aeval (offdiagGram v) (seedRawInversePolynomial (γ d) (L + 2)) -
    (offdiagGram v)⁻¹ with hE_def
  have ht : 0 ≤ 2 * η := mul_nonneg (by norm_num) hη0
  have hb := liftMap_eta_error_qfBound v E ht
    (fun i j => (VerticalInverse.abs_entry_le_l2_opNorm E i j).trans hE)
  have hoff := qfBound_seedOffDiag hb
  rw [offdiagLift_apply]
  apply hoff.mono
  have hS := hg.2
  have hS0 := VerticalInverse.sampleSquaredNormSum_nonneg v
  have hsum : VerticalInverse.sampleSquaredNormSum v + (m d : ℝ) ≤ 5 * (d : ℝ) ^ 4 := by
    linarith
  have hηd : η * (d : ℝ) ^ 8 = (d : ℝ) ^ (-2 : ℝ) := by
    rw [hη_def, ← Real.rpow_natCast (d : ℝ) 8, ← Real.rpow_add hdR0]
    norm_num
  calc 2 * (2 * η * (VerticalInverse.sampleSquaredNormSum v + (m d : ℝ)) *
        VerticalInverse.sampleSquaredNormSum v)
      ≤ 2 * (2 * η * (5 * (d : ℝ) ^ 4) * (4 * (d : ℝ) ^ 4)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsum ht) hS hS0
          (mul_nonneg ht (by positivity))
    _ = 80 * (η * (d : ℝ) ^ 8) := by ring
    _ = 80 * (d : ℝ) ^ (-2 : ℝ) := by rw [hηd]

/-- The off-diagonal window costs one thirty-second of the small failure. -/
theorem eventually_offdiagWindow_failure_le (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | ¬OffdiagWindowGood (γ d) v} ≤
        (1 / 32 : ENNReal) * smallFailure d := by
  filter_upwards [eventually_offdiagGram_tight_window_failure_le,
    h.calibrated, h.aspect_range, eventually_ge_atTop (1 : ℕ)] with d htight hcal hwindow hd
  have hcal' : 2 * ((m d : ℝ) / (d : ℝ) ^ 2) = γ d := by
    rw [hcal, aspect]
    ring
  have hsub : {v : Fin (m d) → Fin d → ℝ | ¬OffdiagWindowGood (γ d) v} ⊆
      {v | ¬QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
        (2 * Real.sqrt (γ d) * (2001 / 2000 : ℝ))} := by
    intro v hv hq
    apply hv
    unfold OffdiagWindowGood
    apply hq.mono
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have hfailure : ENNReal.ofReal (1 / (32 * (d : ℝ) ^ 2)) =
      (1 / 32 : ENNReal) * smallFailure d := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have h132 : (1 / 32 : ENNReal) = ENNReal.ofReal (1 / 32 : ℝ) := by
      symm
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    unfold smallFailure
    rw [h132, show (-2 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg d), Real.rpow_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 32)]
    congr 1
    field_simp [hdR.ne']
  calc gaussianSample d (m d) {v | ¬OffdiagWindowGood (γ d) v}
      ≤ gaussianSample d (m d) {v | ¬QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
          (2 * Real.sqrt (γ d) * (2001 / 2000 : ℝ))} := measure_mono hsub
    _ ≤ ENNReal.ofReal (1 / (32 * (d : ℝ) ^ 2)) := htight (m d) (γ d) hcal' hwindow.1 hwindow.2
    _ = (1 / 32 : ENNReal) * smallFailure d := hfailure

/-! ## The reduction -/

end EllipsoidFitting.Graph.RemainingScaffold
