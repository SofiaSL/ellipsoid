import graph.vertical.initial.joint.prefix_alignment
import graph.mp.inverse_insertion
import graph.offdiag.lift

/-!
# Terminal

This module collects the following parts, each in its own section:

- `terminal_spectral`
- `terminal_transfer`
-/

/-! ## `terminal_spectral` -/

section

open Matrix Polynomial Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion CompressedLiftGram HorizontalMPEvolution VerticalLongFiniteCoefficients
  MPForcedRecurrence MPInverse WrapTelescope MPInsertion
variable {d m : ℕ}

/-- The actual derivative initial lies in the lift range, so its
terminal response has no component in the zero eigenspace. -/
noncomputable def sourceDerivativeInitialCoordinates (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) : Fin m→ℝ :=
  -(∑τ∈H.support,H τ • sourceDerivativeWeight τ v)

theorem sourceDerivativeInitial_eq_offdiagLift (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) :
    sourceDerivativeInitial H v=offdiagLift v (sourceDerivativeInitialCoordinates H v) :=by
  simp only [sourceDerivativeInitial,FreshBoundaryCovariance.boundaryInitialOf,
    sourceDerivativeInitialCoordinates,map_neg,map_sum,map_smul]

/-- The actual padded raw primitive decays on the positive Gram band.
The zero spectral branch is excluded explicitly by this MP hypothesis. -/
theorem norm_rawMPPrimitive_add_two_le_of_mp_window {G : Mat m} {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (L : ℕ) :
    ‖aeval G (rawMPPrimitivePolynomial γ (L+2))‖≤
      64*(L+3 : ℝ)*(15/16 : ℝ)^L :=by
  let B : ℝ :=(L+3 : ℝ)*(15/16 : ℝ)^L
  have hB : 0≤ B :=by positivity
  have hs (n : ℕ) : ‖aeval G (signedOrthogonalMode γ n)‖≤
      (n+1 : ℝ)*(15/16 : ℝ)^n :=by
    simpa only [signedOrthogonalMode,map_smul,norm_smul,Real.norm_eq_abs,abs_pow,
      abs_neg,abs_one,one_pow,one_mul,Nat.cast_add,Nat.cast_one] using
      norm_aeval_mpOrthogonal_le_of_mp_window hγ hγ1 hG n
  have hm (j : ℕ) (hj : j≤2) : ‖aeval G (signedOrthogonalMode γ (L+j))‖≤ B :=by
    apply (hs (L+j)).trans
    rw [pow_add]
    push_cast
    have ht : (15/16 : ℝ)^j≤1 :=pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [B]
    have hn : (L+j+1 : ℝ)≤ L+3 :=by exact_mod_cast (show L+j+1≤ L+3 by omega)
    calc
      _≤(L+3 : ℝ)*((15/16 : ℝ)^L*1) :=
        mul_le_mul hn (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity) (by positivity)
      _=_ :=by rw [mul_one]
  have hc : ‖1/(1-γ)^2‖≤(16 : ℝ) :=by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<1-γ))).mpr
    nlinarith [sq_nonneg (γ-3/4)]
  have h2 : ‖2*γ‖≤(2 : ℝ) :=by rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)];linarith
  have hsq : ‖γ^2‖≤(1 : ℝ) :=by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith
  rw [rawMPPrimitivePolynomial_add_two_eq_second_difference γ (by linarith : γ≠1),map_smul,norm_smul]
  apply (mul_le_mul hc (le_refl _) (norm_nonneg _) (by norm_num : (0 : ℝ)≤16)).trans
  have hi : ‖aeval G (signedOrthogonalMode γ (L+2)-(2*γ) •
      signedOrthogonalMode γ (L+1)+γ^2 • signedOrthogonalMode γ L)‖≤4*B :=by
    simp only [map_add,map_sub,map_smul]
    have hfirst :=norm_sub_le (aeval G (signedOrthogonalMode γ (L+2)))
      ((2*γ) • aeval G (signedOrthogonalMode γ (L+1)))
    have hh :=(norm_add_le
      (aeval G (signedOrthogonalMode γ (L+2))-(2*γ) • aeval G (signedOrthogonalMode γ (L+1)))
      (γ^2 • aeval G (signedOrthogonalMode γ L))).trans
      (add_le_add hfirst (le_refl _))
    simp only [norm_smul] at hh
    have hm0 : ‖aeval G (signedOrthogonalMode γ L)‖≤ B :=by simpa only [Nat.add_zero] using hm 0 (by omega)
    have hm1 :=hm 1 (by omega)
    have hm2 :=hm 2 (by omega)
    have ht1 :=mul_le_mul h2 hm1 (norm_nonneg _) (by norm_num : (0 : ℝ)≤2)
    have ht2 :=mul_le_mul hsq hm0 (norm_nonneg _) (by norm_num : (0 : ℝ)≤1)
    nlinarith
  convert mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ)≤16) using 1
  dsimp only [B]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
