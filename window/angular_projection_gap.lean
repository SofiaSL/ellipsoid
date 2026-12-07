import window.angular

/-!
# Angular projection gap

This module collects the following parts, each in its own section:

- `angular_path_moment`: Angular trace moments and the operator tail
- `angular_projection_gap`: Projection gap from the centered polynomial path
-/

/-! ## `angular_path_moment` -/

section

/-! # Angular trace moments and the operator tail -/
open Filter Topology MeasureTheory Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.AngularProjection
open EllipsoidFitting.Graph Graph.GramRankOne Graph.MPInverse Graph.OriginalEstimatesProof
  Graph.RemainingScaffold.RadialCoefficientTransfer Quantitative.polynomialWitness

open Graph.RemainingScaffold Graph.CompressedLiftGram Graph.ProjectedIdentityFeedback
open EllipsoidFitting.Window.AngularProjection (clippedTrace_integrable centeredPath_isSymm)

/-- Any fixed inverse power of the dimension is available by choosing the trace order.
The factor of dimension from the trace costs one of the powers. -/
theorem centeredPath_failure_le {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) {η : ℝ} (hη : 0 < η)
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | ¬(spectralGate v (aspect d (m d)) →
      QFBound (centeredPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))
        ((d : ℝ)^(1/2 + η)))} ≤ ENNReal.ofReal ((d : ℝ)^(-b)) := by
  obtain ⟨p, hp⟩ := exists_nat_gt ((b+1) / η)
  have hp0 : 0 < p := by exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < (b+1)/η) hp)
  have hcost := (div_lt_iff₀ hη).mp hp
  filter_upwards [clippedPath_all_even_moments ha p hp0 (half_pos hη),
    eventually_ge_atTop (1 : ℕ)] with d hmoment hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  let γ := aspect d (m d)
  let L := mpLongInverseCap 1280 d 0
  let T := fun v : Fin (m d) → Fin d → ℝ => ((clippedPath v γ L)^(2*p)).trace
  let μ := gaussianSample d (m d)
  let r := (d : ℝ)^(1/2 + η)
  have hr : 0 < r := Real.rpow_pos_of_pos hd0 _
  have htrace (v : Fin (m d) → Fin d → ℝ) : ‖clippedPath v γ L‖^(2*p) ≤ T v := by
    apply norm_even_le_symmetric_trace _ hp0
    unfold clippedPath
    split
    · exact centeredPath_isSymm v γ L
    · exact Matrix.isSymm_zero
  have hE : μ {v | r^(2*p) ≤ T v} ≤ ENNReal.ofReal ((∫ v, T v ∂μ) / r^(2*p)) := by
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun v => (pow_nonneg (norm_nonneg _) _).trans (htrace v))
      (clippedTrace_integrable (m := m d) (by omega : 0 < d) γ L p hp0) (r^(2*p))
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (pow_pos hr _)).mpr (by linarith only [hmark]))
  apply (measure_mono ?_).trans (hE.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro v hv
    have hg : spectralGate v γ := by by_contra hn; exact hv (fun g => (hn g).elim)
    have hnorm : r < ‖centeredPath v γ L‖ :=
      lt_of_not_ge fun hn => hv (fun _ => EllipsoidFitting.Graph.HorizontalSourceMoments.qfBound_of_symmetric_norm
        (centeredPath_isSymm v γ L) hn)
    exact (pow_le_pow_left₀ hr.le hnorm.le (2*p)).trans (by simpa [clippedPath, hg] using htrace v)
  · refine (div_le_div_of_nonneg_right hmoment (pow_nonneg hr.le _)).trans ?_
    change (d : ℝ) * ((d : ℝ)^(1/2 + η/2))^(2*p) / ((d : ℝ)^(1/2+η))^(2*p) ≤ (d : ℝ)^(-b)
    have he (u : ℝ) : ((d : ℝ)^u)^(2*p) = (d : ℝ)^(u * (2*p : ℕ)) := by
      rw [Real.rpow_mul hd0.le, Real.rpow_natCast]
    rw [he, he]
    nth_rw 1 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd0, ← Real.rpow_sub hd0]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    push_cast
    nlinarith

/-- The centered path has the prescribed operator radius with probability tending to one. -/
theorem centeredPath_good {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) {η : ℝ} (hη : 0 < η) :
    GaussianSampleGood (m := m) (fun d v => spectralGate v (aspect d (m d)) →
      QFBound (centeredPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))
        ((d : ℝ)^(1/2 + η))) := by
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlim' : Tendsto (fun d : ℕ => ENNReal.ofReal ((d : ℝ)^(-(1 : ℝ)))) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  unfold GaussianSampleGood
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) (centeredPath_failure_le ha hη 1 zero_lt_one)

end EllipsoidFitting.Window.AngularProjection

end

/-! ## `angular_projection_gap` -/

section

/-! # Projection gap from the centered polynomial path

The existing inverse approximation at logarithmic depth costs at most
`32/d²` after the lift. Centering doubles this error. The inverse
rank-one denominator then contributes a factor of at most `4096/d`.
-/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Window.AngularProjection
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof RemainingScaffold GramRankOne MPInverse
  ProjectedIdentityFeedback Quantitative.polynomialWitness

open private response_subtraction from window.angular

/-- At an admissible sample ratio, a centered path of size `d^(1/2+η)`
gives a full projected identity of size `O(d^(-1/2+η))`. -/
theorem angular_projection_rate {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) {η : ℝ} (hη : 0 < η) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (projPerp v 1) (270336 * (d : ℝ) ^ (-(1/2) + η))) := by
  let γ := fun d => aspect d (m d)
  let L := fun d => mpLongInverseCap 1280 d 0
  let G := fun d (v : Fin (m d) → Fin d → ℝ) =>
    QFBound (traceFreeGram v - (1 + γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001/1000 : ℝ))
  have hG : GaussianSampleGood G := by
    apply feedback_good_of_rate (feedback_rate_square 16)
    filter_upwards [ha.aspect_range, eventually_traceFreeGram_window_failure_le] with d hg h
    exact h _ _ (by unfold γ aspect; ring) hg.1 hg.2
  have hW : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      WishartProjection.wishartStatistic v ≤ 4096) := by
    apply feedback_good_of_rate (feedback_rate_square 128)
    filter_upwards [feedback_dimensions ha, eventually_ge_atTop (1 : ℕ)] with d hm hd
    simpa only [not_le] using WishartProjection.wishartStatistic_tail_le hd hm.1
  let E := fun d (v : Fin (m d) → Fin d → ℝ) =>
    mpLiftedInverseError v (γ d) (L d) (traceFreeGram v) (1 : Mat d)
  have hE : GaussianSampleGood (fun d v => QFBound (E d v) (32/(d : ℝ)^2)) := by
    have hlim := (feedback_rate_square 16).add (feedback_rate_square 8)
    apply feedback_good_of_rate (by simpa only [zero_add] using hlim)
    filter_upwards [eventually_mp_lifted_inverse_error_failure_le 1280 (by norm_num),
      ha.aspect_range, eventually_traceFreeGram_window_failure_le,
      eventually_ge_atTop (1 : ℕ)] with d h hg hw hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hm : (m d : ℝ) ≤ (d : ℝ)^2/2 := by
      have hu := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hg.2
      linarith [sq_nonneg (d : ℝ)]
    have hI : QFBound (1 : Mat d) 1 := by
      refine ⟨Matrix.isSymm_one, fun x => ?_⟩
      have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
      simp [abs_of_nonneg hx]
    have h' := h (m d) 0 (γ d) 1 traceFreeGram (fun _ => (1 : Mat d))
      hg.1 hg.2 zero_le_one hm
    have hsub : {v | ¬QFBound (E d v) (32/(d : ℝ)^2)} ⊆
        {v | QFBound (1 : Mat d) 1 ∧ ¬QFBound (E d v) (16*(1+1)/(d : ℝ)^2)} := by
      intro v hv
      exact ⟨hI, by norm_num at *; exact hv⟩
    exact ((measure_mono hsub).trans h').trans (add_le_add
      (hw (m d) (γ d) (by unfold γ aspect; ring) hg.1 hg.2) le_rfl)
  apply (((centeredPath_good ha hη).and hE).and (hG.and hW)).mono
  filter_upwards [ha.aspect_range, feedback_dimensions ha, eventually_ge_atTop (1 : ℕ)]
    with d hg hm hd v hv
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : 1 ≤ (d : ℝ) ^ (1/2 + η) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by linarith)
  have hErr := verticalTraceFreePart_qf hd hv.1.2
  change QFBound (verticalTraceFreePart (mpLiftedInverseError v (γ d) (L d) (traceFreeGram v) 1)) _ at hErr
  rw [response_subtraction (by omega)] at hErr
  have hpath := hv.1.1 hv.2.1
  have hresp := hpath.sub hErr
  rw [sub_sub_cancel] at hresp
  have hT := isUnit_det_of_mp_window hg.1 hg.2 hv.2.1
  apply (projectedIdentity_bound (by omega) hm.2.2.ne' v hT hv.2.2 (by positivity) hresp).mono
  have hden : 1 ≤ (d : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hd)
  have he : 32/(d : ℝ)^2 ≤ 32 := div_le_self (by norm_num) hden
  calc
    _ ≤ 4096/(d : ℝ) * (66 * (d : ℝ)^(1/2 + η)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = 270336 * (d : ℝ)^(-(1/2) + η) := by
      rw [show -(1/2 : ℝ) + η = (1/2 + η) - 1 by ring, Real.rpow_sub hd0, Real.rpow_one]
      ring

end EllipsoidFitting.Window.AngularProjection

end
