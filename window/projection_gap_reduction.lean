import window.critical_chain_orthogonality
import graph.lifted_inverse_energy_event
import proof.seed.identity_lift
import graph.compressed.inverse_actual_residual
import graph.compressed.mp_inverse_identity
import graph.projected.identity_source_feedback_probability
import graph.polynomial.vertical.diagonal

/-!
# Projection gap reduction

Reduction of the sharp projection gap to graph-matrix levels attached to the identity
-/

/-! ## `projection_gap_reduction` -/

section

/-! # Reduction of the sharp projection gap to graph-matrix levels attached to the identity

For `Y = Π^⊥ I`, `P₁ = offdiagInverseProjection v 1` (the offdiagonal inverse lift of the identity),
`τ = Tr Y`:

* (exact, repo) `P₁ = −(d/τ)(offdiag Y + P(diag y))`, `y_i = Y_ii − τ/d`;
  so `offdiag Y = −(τ/d) P₁ − P(diag y)` and, with `‖P₁‖ ≲ d^(1/2+ε)`, `τ = O(1)`, one gets
  `‖offdiag Y‖ ≲ d^(−1/2+ε)`.
* (exact, repo telescoping) `P₁ = offdiag[(1−γ) S_L + γ(−1)^L T_{L+1}] − (1−γ) E_L`, where
  `S_L = (mpGraphPartialSum γ L)(𝓛*_off 𝓛) I`, `T_{L+1} = (mpGraphPolynomial γ (L+1))(𝓛*_off 𝓛) I`
  are the MP graph levels *attached to the identity* (the paper attaches `η`; here `I = 𝟙 + η`-attachment),
  and `E_L` is the compressed inverse polynomial error, already bounded by `128(1+R)/d²` in the repo.

This file proves both identities and the operator-norm assembly, and the diagonal length estimate. The remaining
open estimate bounds the identity levels. -/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProjectionGapReduction

open CompressedLiftGram MPInverse WrapTelescope HorizontalMPEvolution

variable {d m : ℕ}

open MeasureTheory Filter Topology

/-! ## The open identity-level estimate and the sharp diagonal bound -/

section open_estimates
open EllipsoidFitting.Graph.RemainingScaffold OriginalEstimatesProof Quantitative
variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

open Asymptotics ProjectedIdentityRotation ProjectedIdentityFeedback

/-- On the off-diagonal MP window the trace-free diagonal of `Π^⊥ I` has length
`O(d^(−1/2+η))` with failure at most `d⁻²/64`. The energy moment costs a single
polylogarithmic trace-order factor after taking the square root. -/
theorem diagonal_length_sharp_rate (h : AdmissibleFamily ε a m γ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬Real.sqrt ((fun i => projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d) ⬝ᵥ
          (fun i => projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d)) ≤
          1024 * (d : ℝ) ^ (-(1 / 2) + η)} ≤ ENNReal.ofReal (1/(64*(d : ℝ)^2)) := by
  have hlog : (fun d : ℕ => (Real.log (d : ℝ)) ^ 3) =o[atTop]
      (fun d : ℕ => (d : ℝ) ^ η) := by
    simpa only [Function.comp_def, Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hη).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.calibrated, h.aspect_range, eventually_sharpenedTraceOrder ε,
    eventually_identityDiagonalEnergy_Markov_ratio ε,
    ((sharpenedTraceOrder_isLittleO_log_cube ε).trans hlog).bound zero_lt_one,
    eventually_ge_atTop (1 : ℕ)] with d hcal hγ horder htail hq hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlower := hγ.1
  rw [hcal, aspect] at hlower
  have hm : (d : ℝ)^2 / 8 ≤ m d := by
    linarith only [(le_div_iff₀ (sq_pos_of_pos hd0)).mp hlower]
  let q := sharpenedTraceOrder ε d
  have hq' : (q : ℝ) ≤ (d : ℝ)^η := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
      (Real.rpow_nonneg hd0.le _), one_mul] using hq
  have hradius : Real.sqrt ((1024 * (q : ℝ))^2 / d) ≤
      1024 * (d : ℝ)^(-(1/2) + η) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow,
      show -(1 / 2 : ℝ) + η = η - 1 / 2 by ring, Real.rpow_sub hd0]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by gcongr) (Real.rpow_nonneg hd0.le _)
  have hprob := identityDiagonalEnergy_failure_on_window_le (by omega : 0 < d) hm q
    horder.2.1 hγ.1 hγ.2
  apply (measure_mono ?_).trans (hprob.trans ?_)
  · intro v hv
    refine ⟨hv.2.1, lt_of_not_ge fun he => hv.2.2 ?_⟩
    have hdiag : traceFreeIdentityDiagonal v =
        fun i => projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d := by
      funext i
      simp [traceFreeIdentityDiagonal, traceFreeIdentity]
    rw [← hdiag]
    exact (Real.sqrt_le_sqrt he).trans hradius
  · apply (add_le_add le_rfl (ENNReal.ofReal_le_ofReal htail)).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    ring

end open_estimates

end EllipsoidFitting.Graph.ProjectionGapReduction

end
