import window.critical_recovered_fourth
import window.critical_profile_escape_rate

/-! # Cumulative random collision at polynomial degrees below one nineteenth

Both calibrated witnesses satisfy the escape budget at every fixed degree
exponent below one nineteenth. The proof applies the complete fourth-moment
estimate with one common bound on the tree cutoff and the escape horizon. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalJoin HorizontalPins

/-- Uniform absolute fourth-moment bound at every positive collision location
through the given schedule. Both cutoffs enter the same scale. -/
theorem recovered_fourth_on_schedule {m S J : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ) {κ M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hκ : 19*κ < 1)
    (hH : ∀ᶠ d : ℕ in atTop, ((max (S d) (J d+1):ℕ):ℝ) ≤ (d:ℝ)^κ)
    (hinputs : ∀ᶠ d : ℕ in atTop, 0 < d ∧ d^2 ≤ 8*m d ∧ d ≤ m d ∧
      (∀t∈(f d).support,Cactus.Proper t) ∧ (∀t∈(f d).support,t.cost ≤ S d) ∧
      VerticalTailVariance.orderedMass (aspect d (m d)) (f d) ≤ 1 ∧
      FiniteForcing.costMoment (aspect d (m d)) (f d) ≤ M₀) :
    ∀ᶠ d : ℕ in atTop, ∀ n, n+1 < J d →
      (∑ C : Fin 4 → Bool, ∑ W : SupportedOriginalWickInput (f d) (4*(n+2)),
        |collisionFourthTerm d (m d) C W|) ≤
        (2*recoveredTiltedConstant M₀)*((max (S d) (J d+1):ℕ):ℝ)^15/d := by
  let H := fun d => max (S d) (J d+1)
  let B := degreeBudgetBase recoveredProfileConstant
  have hD := eventually_tilted_cap (H:=H) (max (2*B) 48) hκ hH
  filter_upwards [hinputs,hD] with d ⟨hd,hm,hdm,hf,hs,hv,hM⟩ hcap n hn
  let N := 2*((n+1)*S d)+1
  have hH₁ : 1 ≤ H d := Nat.le_max_right _ _ |>.trans' (by omega)
  have hH₁' : (1:ℝ) ≤ H d := by exact_mod_cast hH₁
  have hS : S d ≤ H d := Nat.le_max_left ..
  have hlen : n+1 ≤ H d := hn.le.trans (Nat.le_succ _ |>.trans (Nat.le_max_right ..))
  have hprod := Nat.mul_le_mul hlen hS
  have hN : N ≤ 3*(H d)^2 := by
    dsimp only [N]
    rw [pow_two]
    have hpos := Nat.mul_pos hH₁ hH₁
    omega
  have hNH : (N:ℝ) ≤ 3*(H d:ℝ)^2 := by exact_mod_cast hN
  have hpow : 0 ≤ (H d:ℝ)^19 := by positivity
  have hdN : 16*N ≤ d := by
    have h := (mul_le_mul_of_nonneg_right (le_max_right (2*B) (48:ℝ)) hpow).trans hcap
    have hpow' := pow_le_pow_right₀ hH₁' (by decide : 2 ≤ 19)
    exact_mod_cast (show 16*(N:ℝ) ≤ (d:ℝ) by linarith only [h,hpow',hNH])
  have h := recovered_tilted_fourth_bound hd hm (hdN.trans hdm) hdN
    (show 0 ≤ aspect d (m d) by unfold aspect; positivity) (by apply le_of_eq; unfold aspect; ring) (f d)
    hf hs hv hM₀ hM (le_refl N) hH₁' (by exact_mod_cast hS) (by exact_mod_cast hlen) hNH
    ((mul_le_mul_of_nonneg_right (le_max_left (2*B) 48) hpow).trans hcap)
  exact h.trans_eq (by ring)

end EllipsoidFitting.Window.ProfileEscape
