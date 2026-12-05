import proof.vertical.long_single_ward
import graph.vertical.physical.feature_moments
import graph.vertical.receiver_leave_one_row
import graph.vertical.fresh.split_coefficient_measurable
import proof.jacobi_kernel_events
import graph.vertical.tail_variance
import proof.family_events
import proof.vertical.long_single_created
import proof.geometric.word_combination
import proof.framed_family
import proof.geometric.word_traversal
import proof.shape.iso
import proof.wrap_traversal
import proof.lift.pattern_order
import proof.lift.pattern_traversal
import proof.vertical.long_single_defect_moment
import proof.vertical.long_single_image_probability
import proof.vertical.long_masked_creation_moment
import proof.vertical.long_single_created_family_mass
import proof.vertical.long_double_decomposition
import proof.vertical.fresh_split
import model.basic
import graph.construction_parameters
import Mathlib.Analysis.Complex.ExponentialBounds
import proof.vertical.fresh_split_scalar
import proof.vertical.long_single_initial_covariance_algebra
import proof.vertical.long_single_initial_root_moment

/-!
# Long single initial inverse reduction

This module collects the following parts, each in its own section:

- `long_single_kernel_budget`
- `long_single_kernel_bound`
- `long_single_principal_reduction`
- `long_single_kernel_reduction`
- `long_single_initial_inverse_reduction`
-/

/-! ## `long_single_initial_inverse_reduction` -/

section

open Matrix Polynomial Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof HorizontalMPEvolution CompressedLiftGram
  MPInverse MPInsertion WrapTelescope VerticalInverse GramRankOne
variable {d m : ℕ}

/-- The common finite prefix is an inverse plus the three literal adjacent
inverse errors. No zero-mode identity is asserted for the physical receiver. -/
theorem rawPrimitivePrefix_sub_inverse_eq_adjacent_errors (G : Mat m)
    (γ : ℝ) (hγ : γ ≠ 1) (L : ℕ) (hL : 1 ≤ L) :
    aeval G (rawPrimitivePrefixPolynomial γ (L+1))-G⁻¹=
      (1/(1-γ)^2) • ((aeval G (mpInversePolynomial γ (L+1))-G⁻¹)-
        (2*γ) • (aeval G (mpInversePolynomial γ L)-G⁻¹)+
        γ^2 • (aeval G (mpInversePolynomial γ (L-1))-G⁻¹)) := by
  have hp := sum_rawMPPrimitivePolynomial_range_eq_adjacent_inverse γ hγ (L+2) (by omega)
  have h1 : L+2-1=L+1 := by omega
  have h2 : L+2-2=L := by omega
  have h3 : L+2-3=L-1 := by omega
  have he : rawPrimitivePrefixPolynomial γ (L+1)=
      (1/(1-γ)^2) • (mpInversePolynomial γ (L+1)-
        (2*γ) • mpInversePolynomial γ L+γ^2 • mpInversePolynomial γ (L-1)) := by
    simpa only [rawPrimitivePrefixPolynomial,h1,h2,h3] using hp
  have hc : (1/(1-γ)^2)*(1-2*γ+γ^2)=1 := by
    have hn : 1-γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
    field_simp
    ring
  rw [he]
  simp only [map_smul,map_add,map_sub]
  have hsplit : (1/(1-γ)^2) • ((aeval G (mpInversePolynomial γ (L+1))-G⁻¹)-
      (2*γ) • (aeval G (mpInversePolynomial γ L)-G⁻¹)+
      γ^2 • (aeval G (mpInversePolynomial γ (L-1))-G⁻¹))=
      (1/(1-γ)^2) • (aeval G (mpInversePolynomial γ (L+1))-
        (2*γ) • aeval G (mpInversePolynomial γ L)+
        γ^2 • aeval G (mpInversePolynomial γ (L-1)))-
      ((1/(1-γ)^2)*(1-2*γ+γ^2)) • G⁻¹ := by module
  rw [hsplit,hc,one_smul]

/-- The literal prefix has the same cubic geometric error allowance as the
noncommuting insertion. Only the original sample MP window is used. -/
theorem norm_rawPrimitivePrefix_sub_inverse_le_of_mp_window {G : Mat m} {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) (hL : 1 ≤ L) :
    ‖aeval G (rawPrimitivePrefixPolynomial γ (L+1))-G⁻¹‖ ≤
      50000*(L+2 : ℝ)^3*(15/16 : ℝ)^L := by
  let B : ℝ := 400*(L+3 : ℝ)*(15/16 : ℝ)^L
  have hB : 0 ≤ B := by positivity
  have herr (j : ℕ) (hj : L-1 ≤ j) (hj' : j ≤ L+1) :
      ‖aeval G (mpInversePolynomial γ j)-G⁻¹‖ ≤ B := by
    have hpow : (15/16 : ℝ)^j ≤ (15/16 : ℝ)^(L-1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have hfactor : (15/16 : ℝ)^(L-1) ≤ 2*(15/16 : ℝ)^L := by
      have hp : (15/16 : ℝ)^L=(15/16 : ℝ)^(L-1)*(15/16) := by
        rw [←pow_succ, Nat.sub_add_cancel hL]
      rw [hp]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 15/16) (L-1)]
    have hjR : (j+2 : ℝ) ≤ L+3 := by exact_mod_cast (by omega : j+2 ≤ L+3)
    have h := (mpInversePolynomial_matrix_error hγ hγ1 hG j).2
    push_cast at h
    apply h.trans
    calc
      _ ≤ 200*(L+3 : ℝ)*(2*(15/16 : ℝ)^L) := by gcongr; exact hpow.trans hfactor
      _ = B := by dsimp only [B];ring
  have h0 := herr L (by omega) (by omega)
  have h1 := herr (L+1) (by omega) (by omega)
  have hm := herr (L-1) (by omega) (by omega)
  have hc : ‖1/(1-γ)^2‖ ≤ (16 : ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<1-γ))).mpr
    nlinarith [sq_nonneg (γ-3/4)]
  have htwo : ‖2*γ‖ ≤ (2 : ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)];linarith
  have hsq : ‖γ^2‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];nlinarith
  rw [rawPrimitivePrefix_sub_inverse_eq_adjacent_errors G γ (by linarith) L hL,norm_smul]
  have hi : ‖(aeval G (mpInversePolynomial γ (L+1))-G⁻¹)-
      (2*γ) • (aeval G (mpInversePolynomial γ L)-G⁻¹)+
      γ^2 • (aeval G (mpInversePolynomial γ (L-1))-G⁻¹)‖ ≤ 4*B := by
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) le_rfl).trans
    simp only [norm_smul]
    have ht := mul_le_mul htwo h0 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    have hs := mul_le_mul hsq hm (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  apply (mul_le_mul hc hi (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 16)).trans
  dsimp only [B]
  have hcubic : 25600*(L+3 : ℝ) ≤ 50000*(L+2 : ℝ)^3 := by
    have hLn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith [sq_nonneg (L : ℝ), pow_nonneg hLn 3]
  calc
    _ = (25600*(L+3 : ℝ))*(15/16 : ℝ)^L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcubic (by positivity)

/-- At the original cap minus two, the initial-prefix matrix error is
dimension-small uniformly in the baseline cutoff. -/
theorem eventually_rawPrimitivePrefix_sub_inverse_le (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m N : ℕ) (G : Mat m) (γ : ℝ),
      1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (G-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖aeval G (rawPrimitivePrefixPolynomial γ (mpLongInverseCap κ d N-2+1))-G⁻¹‖ ≤
        (d : ℝ)^(-10 : ℝ) := by
  filter_upwards [eventually_mpInsertion_cubic_tail_sub_two_le κ hκ,
    Quantitative.tendsto_log_dimension.eventually_ge_atTop (1 : ℝ)]
    with d htail hlog m N G γ hγ hγ1 hG
  have hTceil : κ*Real.log (d : ℝ) ≤ (mpLongInverseCap κ d N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N (Nat.ceil (κ*Real.log (d : ℝ)))))
  have hTreal : (3 : ℝ) ≤ mpLongInverseCap κ d N := by nlinarith only [hTceil,hlog,hκ]
  have hT : 3 ≤ mpLongInverseCap κ d N := by exact_mod_cast hTreal
  apply (norm_rawPrimitivePrefix_sub_inverse_le_of_mp_window hγ hγ1 hG _ (by omega)).trans
  simpa only [Nat.cast_add,Nat.cast_ofNat] using htail N

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
