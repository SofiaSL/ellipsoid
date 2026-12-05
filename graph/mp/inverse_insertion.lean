import graph.horizontal.space_support
import graph.centered.semicircle_trace_copies
import graph.compressed.mp_inverse_identity
import graph.mp.weighted_binomial_bound
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import graph.mp.orthogonal_window_criterion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import graph.positive.rank_one_inverse_error
import graph.mp.long_cap_label_room
import graph.mp.inverse
import graph.offdiag.schur.projected_deficit_decomposition

/-!
# Inverse insertion

This module collects the following parts, each in its own section:

- `inverse_insertion_window_bound`: Norm bounds for the genuine NONCOMMUTING inverse insertion. All estimates use the actual MP window. The direction remains between its two polynomial factors. The final direction is literally Ctf*Ctfᵀ;
- `inverse_insertion_long_cap`: Uniform inverse-insertion accuracy at the LITERAL true cap minus2. The cubic prefactor is absorbed before the logarithmic exponential bound. No upper bound on N, no extra probability event and no coll
-/

/-! ## `inverse_insertion_window_bound` -/

section

/-! Norm bounds for the genuine NONCOMMUTING inverse insertion.
All estimates use the actual MP window. The direction remains between
its two polynomial factors. The final direction is literally Ctf*Ctfᵀ;
no collision-family identification or source-energy estimate is asserted. -/
open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInsertion
open MPInverse CompressedLiftGram
variable {m d : ℕ}

/-- The actual MP operator modes, with their original aspect and window. -/
theorem norm_aeval_mpOrthogonal_le_of_mp_window {G : Mat m} {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (n : ℕ) :
    ‖aeval G (mpOrthogonal γ n)‖ ≤ ((n+1 : ℕ) : ℝ)*(15/16 : ℝ)^n := by
  have hself : IsSelfAdjoint G :=
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_of_shifted_qfBound hG)).isSelfAdjoint
  rw [←cfc_polynomial (mpOrthogonal γ n) G hself]
  apply norm_cfc_le (by positivity)
  intro x hx
  have hw := spectrum_abs_sub_le_of_shifted_qfBound hG hx
  have hρ := mp_window_geometric_ratio hγ1
  have ho := mpOrthogonal_eval_bound (by linarith : 0<γ)
    (by norm_num : (1 : ℝ) ≤ 1001/1000) hw n
  have hb : |(mpOrthogonal γ n).eval x| ≤ ((n+1 : ℕ) : ℝ)*(15/16 : ℝ)^n :=
    ho.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1 hρ.2 n)
      (Nat.cast_nonneg (n+1)))
  simpa only [Real.norm_eq_abs] using hb

end EllipsoidFitting.Graph.MPInsertion

end

/-! ## `inverse_insertion_long_cap` -/

section

/-! Uniform inverse-insertion accuracy at the LITERAL true cap minus2.
The cubic prefactor is absorbed before the logarithmic exponential bound.
No upper bound on N, no extra probability event and no collision/source
family identification is used. -/
open Filter Topology Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInsertion
open MPInverse Quantitative

/-- A cubic boundary factor is still dimension-small at the true padded
cap, uniformly over ALL N. In particular no baseline cutoff factor occurs. -/
theorem eventually_mpInsertion_cubic_tail_sub_two_le (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ N : ℕ,
      50000*((mpLongInverseCap κ d N-2+2 : ℕ) : ℝ)^3*
        (15/16 : ℝ)^(mpLongInverseCap κ d N-2) ≤ (d : ℝ)^(-10 : ℝ) := by
  let s : ℝ := Real.sqrt (15/16 : ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs63 : s ≤ 63/64 := by
    dsimp only [s]
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
  have hs1 : s < 1 := by linarith
  have hs2 : s^2=(15/16 : ℝ) := Real.sq_sqrt (by norm_num)
  have hlogs : Real.log s ≤ -1/64 := by
    have h := Real.log_le_sub_one_of_pos hs0
    linarith
  have ht0 := tendsto_pow_const_mul_const_pow_of_lt_one 0 hs0.le hs1
  have ht1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hs0.le hs1
  have ht2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hs0.le hs1
  have ht3 := tendsto_pow_const_mul_const_pow_of_lt_one 3 hs0.le hs1
  have ht : Tendsto (fun L : ℕ=>50000*((L+2 : ℕ) : ℝ)^3*s^L) atTop (𝓝 0) := by
    convert ((ht3.add (ht2.const_mul 6)).add
      ((ht1.const_mul 12).add (ht0.const_mul 8))).const_mul 50000 using 1
    · funext L
      push_cast
      ring
    · norm_num
  obtain ⟨L0,hL0⟩ := eventually_atTop.mp
    (ht.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  filter_upwards [tendsto_log_dimension.eventually_ge_atTop (((L0 : ℝ)+2)/1280),
    tendsto_log_dimension.eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (1 : ℕ)]
    with d hlogL0 hlog1 hd N
  let T := mpLongInverseCap κ d N
  let L := T-2
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := zero_lt_one.trans_le hdR
  have hlog0 : 0 ≤ Real.log (d : ℝ) := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  have hTceil : κ*Real.log (d : ℝ) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right N (Nat.ceil (κ*Real.log (d : ℝ)))))
  have hκlog : 1280*Real.log (d : ℝ) ≤ κ*Real.log (d : ℝ) :=
    mul_le_mul_of_nonneg_right hκ hlog0
  have hbig : (1280 : ℝ) ≤ κ*Real.log (d : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlog1 (by norm_num : (0 : ℝ) ≤ 1280)
    linarith
  have hT : 2 ≤ T := by
    have hh : (2 : ℝ) ≤ T := by linarith
    exact_mod_cast hh
  have hLnat : L+2=T := Nat.sub_add_cancel hT
  have hLcast : (L : ℝ)+2=(T : ℝ) := by exact_mod_cast hLnat
  have hL0R : (L0 : ℝ) ≤ L := by nlinarith
  have hL0N : L0 ≤ L := by exact_mod_cast hL0R
  have hsmall := hL0 L hL0N
  have hLhalf : (κ/2)*Real.log (d : ℝ) ≤ L := by nlinarith
  have hk : Real.log s*(κ/2) ≤ -10 := by
    have hm := mul_le_mul_of_nonneg_right hlogs (by linarith : (0 : ℝ) ≤ κ/2)
    have hn := mul_le_mul_of_nonpos_left (by linarith : (640 : ℝ) ≤ κ/2)
      (by norm_num : (-1/64 : ℝ) ≤ 0)
    nlinarith
  have hpower : s^L ≤ (d : ℝ)^(-10 : ℝ) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos hs0,Real.rpow_def_of_pos hdpos]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonpos_left hLhalf (show Real.log s ≤ 0 by linarith)
    have hn := mul_le_mul_of_nonneg_right hk hlog0
    nlinarith
  change 50000*((L+2 : ℕ) : ℝ)^3*(15/16 : ℝ)^L ≤ _
  calc
    _=(50000*((L+2 : ℕ) : ℝ)^3*s^L)*s^L := by
      rw [←hs2,pow_two,mul_pow]
      ring
    _ ≤ 1*s^L := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hs0.le L)
    _=s^L := one_mul _
    _ ≤ _ := hpower

end EllipsoidFitting.Graph.MPInsertion

end
