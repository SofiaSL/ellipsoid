import proof.polynomial.vertical.secondary.free
import proof.polynomial.vertical.secondary.symm
import proof.polynomial.vertical.leading

/-! # Simultaneous Frobenius bounds for every rooted residual and both logarithmic tails -/
open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof DerivativeFourier.Secondary
  RemainingScaffold.RadialCoefficientTransfer InitialSourceDerivative
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

theorem tail_price {d s : ℕ} {γ : ℝ} (hd : 1≤ d) (hg : 0≤γ) (hu : γ≤3/4) (hs : T d ≤ s) :
    γ^s≤1/(d:ℝ) := by
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hl := (Nat.le_ceil (1280*Real.log (d:ℝ))).trans (Nat.cast_le.mpr hs)
  have hh : Real.log (3/4:ℝ)≤ -(1/4) := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/4)]
  apply (pow_le_pow_left₀ hg hu s).trans
  rw [one_div,←Real.rpow_neg_one,←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3/4),
    Real.rpow_def_of_pos hd0]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) s),hl,Real.log_nonneg hd1]

abbrev ResidualIndex (L : ℕ) := Option (Fin L) ⊕ Bool
noncomputable def residualTest {d m : ℕ} (H : FramedCombination) (γ : ℝ) (L : ℕ)
    (v : Fin m→ Fin d→ℝ) : ResidualIndex L → Mat d
  | .inl none => residualLinear v γ H
  | .inl (some j) => laterLinear v γ j H
  | .inr false => stemLinear v L H
  | .inr true => stemLinear v (L+1) H

end EllipsoidFitting.Quantitative.polynomialWitness
