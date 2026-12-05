import graph.product_gaussian_polynomial_ibp
import quantitative.decorations
import random_matrix.hermite_wick
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Unrestricted wick pairing count

This module collects the following parts, each in its own section:

- `spectral_limits`: Probability limits from the original graph moment estimate
- `unrestricted_wick_pairing_count`: Exact unrestricted four-slot Wick counts
-/

/-! ## `spectral_limits` -/

section

/-!
# Probability limits from the original graph moment estimate

The retained matrix has radius `2 + τ`, where `τ` is the degree-adjusted
spectral margin. The boundary uses its proved small variance. A single
polylogarithmic trace order (`sharpenedTraceOrder`, defined in `graph/construction_parameters.lean`) gives
vanishing failure probabilities for both.
-/

open Filter Topology Asymptotics MeasureTheory

namespace EllipsoidFitting.Quantitative

theorem eventually_sharpenedTraceOrder (η : ℝ) :
    ∀ᶠ d in atTop, 0 < d ∧ 0 < sharpenedTraceOrder η d ∧
      0 < degreeAdjustedMargin η d / 4 ∧ degreeAdjustedMargin η d ≤ 1 ∧
      2 * Real.log (d : ℝ) ≤
        (sharpenedTraceOrder η d : ℝ) * (degreeAdjustedMargin η d / 4) := by
  filter_upwards [eventually_degreeAdjustedOrder_spec η 1 (by norm_num)] with d hd
  refine ⟨hd.1, Nat.mul_pos (by norm_num) hd.2.1, div_pos hd.2.2.1 (by norm_num), hd.2.2.2.1, ?_⟩
  dsimp [sharpenedTraceOrder]
  push_cast
  nlinarith [hd.2.2.2.2]

/-- Component: Trace order and norm transfer. -/
theorem sharpenedTraceOrder_isLittleO_log_cube (η : ℝ) :
    (fun d => (sharpenedTraceOrder η d : ℝ)) =o[atTop]
      (fun d => Real.log (d : ℝ) ^ 3) := by
  simpa only [sharpenedTraceOrder, Nat.cast_mul, Nat.cast_ofNat] using
    (degreeAdjustedOrder_isLittleO_log_cube η 1 (by norm_num)).const_mul_left 4

end EllipsoidFitting.Quantitative

end

/-! ## `unrestricted_wick_pairing_count` -/

section

/-!
# Exact unrestricted four-slot Wick counts

The colors are injective here, so the different-color condition removes
only fixed points.  The proof counts genuine involutions by the checked
partner-deletion equivalence.  It does not use a pairing entropy premise.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.Wick

def unrestrictedPairingCount (n : ℕ) : ℕ :=
  Nat.doubleFactorial (2 * n - 1)

@[simp] theorem unrestrictedPairingCount_zero : unrestrictedPairingCount 0 = 1 := rfl

theorem unrestrictedPairingCount_succ (n : ℕ) :
    unrestrictedPairingCount (n + 1) = (2*n+1)*unrestrictedPairingCount n := by
  unfold unrestrictedPairingCount
  rw [show 2*(n+1)-1 = 2*n+1 by omega]
  exact Nat.doubleFactorial_add_one (2*n)

private theorem injectiveColor_partner_card {α ι : Type*} [Fintype α]
    (color : α → ι) (hc : Function.Injective color) (a : α) :
    Fintype.card {b : α // color b ≠ color a} = Fintype.card α - 1 := by
  classical
  let e : {b : α // color b ≠ color a} ≃ {b : α // b ≠ a} :=
    Equiv.subtypeEquivRight (fun b => not_congr hc.eq_iff)
  calc
    _ = Fintype.card {b : α // b ≠ a} := Fintype.card_congr e
    _ = _ := by
      rw [Fintype.card_subtype, Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

theorem pairing_card_of_injective_color (n : ℕ) :
    ∀ (α ι : Type*) [Fintype α], Fintype.card α = 2*n →
      ∀ (color : α → ι), Function.Injective color →
        Nat.card (Pairing color) = unrestrictedPairingCount n := by
  induction n with
  | zero =>
      intro α ι _ hcard color _
      let : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
      apply Nat.card_eq_one_iff_unique.mpr
      refine ⟨⟨fun p q => Pairing.ext (fun x => isEmptyElim x)⟩, ?_⟩
      exact ⟨⟨Equiv.refl α, (fun x => isEmptyElim x), (fun x => isEmptyElim x)⟩⟩
  | succ n ih =>
      intro α ι _ hcard color hc
      classical
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
      have hrem (b : {b : α // color b ≠ color a}) :
          Nat.card (Pairing (fun x : Remaining a b.val => color x)) =
            unrestrictedPairingCount n := by
        have hab : a ≠ b.val := fun h => b.property (congrArg color h.symm)
        apply ih (Remaining a b.val) ι
        · rw [card_remaining hab, hcard]
          omega
        · exact hc.comp Subtype.val_injective
      rw [card_eq_sum color a]
      simp_rw [hrem]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        injectiveColor_partner_card color hc a, hcard,
        unrestrictedPairingCount_succ]
      congr 1

end EllipsoidFitting.Graph.Wick

end
