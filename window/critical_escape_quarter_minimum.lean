import window.critical_escape_minimum_stratum
import window.critical_escape_late_geometry
import window.critical_escape_boundary_incidence
import window.critical_escape_remainder_levels
import window.critical_recovered_fourth

/-! # Escape on the quarter schedule from late minimum-deficit terms

Every location below a power of the dimension with exponent less than
one twenty-eighth is controlled for the full retained tree family. The
remaining signed fourth-moment hypothesis only concerns marked terms of
deficit two at later locations. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins

/-- A polynomial bound on the number of locations turns a uniform absolute
fourth-trace estimate into escape at any positive fixed radius. -/
theorem escape_of_fourth_power {m J : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ) {β p ρ : ℝ}
    (hρ : 0 < ρ) (hp : β < p) (hJ : ∀ᶠ d : ℕ in atTop, (J d:ℝ) ≤ (d:ℝ)^β)
    (hfourth : ∀ᶠ d : ℕ in atTop, ∀ n, n+1 < (J d) →
      (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput (f d) (4*(n+2)),
        |collisionFourthTerm d (m d) C X|) ≤ 2*(d:ℝ)^(-4*p)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 (J d), ‖randomCollisionPart (f d) s v‖ ≤ ρ) := by
  have hdecay : Tendsto (fun d : ℕ => (d:ℝ)^(-(4*(p-β)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < 4*(p-β) by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply polynomialWitness.feedback_good_of_rate
    (r:=fun d => ENNReal.ofReal ((2*ρ⁻¹^4)*(d:ℝ)^(-(4*(p-β)))))
  · simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hdecay.const_mul (2*ρ⁻¹^4))
  filter_upwards [hfourth,hJ,eventually_ge_atTop (1:ℕ)] with d h hJ hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply (escape_failure_le_native (skip:=0) hρ _ (f d) (show 0 ≤ 2*(d:ℝ)^(-4*p) by positivity)
    (fun n hn => h n (Finset.mem_Ico.mp hn).2)).trans
  apply ENNReal.ofReal_le_ofReal
  have hj := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) hJ 4
  calc
    _ ≤ ρ⁻¹^4*((d:ℝ)^β)^4*(2*(d:ℝ)^(-4*p)) := by gcongr
    _ = (2*ρ⁻¹^4)*((d:ℝ)^β)^4*(d:ℝ)^(-4*p) := by ring
    _ = _ := by
      rw [mul_assoc,← Real.rpow_mul_natCast hd'.le,←Real.rpow_add hd']
      congr 2
      ring

end EllipsoidFitting.Window.ProfileEscape
