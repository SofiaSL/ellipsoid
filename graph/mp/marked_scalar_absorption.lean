import graph.mp.inverse_insertion
import graph.vertical.offdiag.actual_witness
import graph.offdiag.gram.pure.detector_ratio
import graph.mp.weighted_binomial_bound

/-!
# Marked scalar absorption

Dimension payment for the fully resummed marked scalar envelope
-/

/-! ## `marked_scalar_absorption` -/

section

/-! # Dimension payment for the fully resummed marked scalar envelope

Only fixed powers of the detector degree occur here. A logarithmic degree
makes their ratio to dimension eventually small; the positive-defect
geometric sum and the final inverse-square detector cost are explicit.
No actual marked-family identity is assumed or asserted by this scalar
calculation.
-/

open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem eventually_log_degree_polynomial_ratio_le_half (K B : ℝ) (P : ℕ) (hB : 0 ≤ B) :
    ∀ᶠd : ℕ in atTop,∀n : ℕ,(n : ℝ) ≤ K*Real.log (d : ℝ) →
      (B*((n : ℝ)+1))^P/(d : ℝ) ≤ 1/2 := by
  let C:=B*(max 0 K+1)
  have hs:=(((Real.isLittleO_pow_log_id_atTop (n:=P)).const_mul_left (2*C^P)).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠd : ℕ in atTop,1 ≤ Real.log (d : ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs,hl,eventually_gt_atTop (0 : ℕ)] with d hs hl hd n hn
  have hdR : (0 : ℝ) < d:=by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (d : ℝ):=by linarith
  have hdom : 2*C^P*Real.log (d : ℝ)^P ≤ (d : ℝ):=by
    exact (le_abs_self _).trans
      (by simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hdR.le] using hs)
  have hbase : B*((n : ℝ)+1) ≤ C*Real.log (d : ℝ):=by
    have hK:=mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) K) hlog
    have hh : (n : ℝ)+1 ≤ (max 0 K+1)*Real.log (d : ℝ):=by nlinarith only [hn,hl,hK]
    simpa only [C,mul_assoc] using mul_le_mul_of_nonneg_left hh hB
  have hpow:=pow_le_pow_left₀ (mul_nonneg hB (by positivity)) hbase P
  simp only [mul_pow] at hpow
  apply (div_le_iff₀ hdR).mpr
  rw [mul_pow]
  nlinarith only [hpow,hdom]

theorem finite_positive_defect_geometric_mass_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/2)
    (D : ℕ) :
    (∑δ∈Finset.range D,if δ=0 then (0 : ℝ) else r^δ) ≤ 1 := by
  cases D with
  | zero => simp
  | succ D =>
    rw [Finset.sum_range_succ']
    simp only [ite_true,add_zero,show ∀j : ℕ,j+1≠0 by omega,ite_false,pow_succ]
    rw [←Finset.sum_mul]
    have hlt : r < 1:=by linarith
    have hs:=MPForcedRecurrence.finite_geometric_mass_le hr0 hlt (Finset.range D)
    calc
      _≤(1-r)⁻¹*r:=mul_le_mul_of_nonneg_right hs hr0
      _≤1:=by
        rw [inv_mul_eq_div]
        exact (div_le_one (by linarith : 0 < 1-r)).mpr (by linarith)

theorem gramMarkedDetector_scalar_polynomial_ratio_le {d n : ℕ}
    (hd : 40000 ≤ d) (hn : n ≤ d) (hlarge : 5005*Real.log (d : ℝ) ≤ n) :
    2048*(n : ℝ)^5*(d : ℝ)^2/(1001/1000 : ℝ)^(2*n) ≤ 1/(16*(d : ℝ)^2) := by
  have hdR : (40000 : ℝ) ≤ d:=by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d:=by linarith
  have hnd : (n : ℝ) ≤ d:=by exact_mod_cast hn
  have hn5:=pow_le_pow_left₀ (Nat.cast_nonneg n) hnd 5
  have hden:=gramPureDetector_log_gain (by omega : 1 ≤ d) hlarge
  have hnum : 2048*(n : ℝ)^5*(d : ℝ)^2 ≤ 2048*(d : ℝ)^7:=by
    have hh : 2048*(n : ℝ)^5 ≤ 2048*(d : ℝ)^5:=
      mul_le_mul_of_nonneg_left hn5 (by norm_num)
    have h:=mul_le_mul_of_nonneg_right hh (pow_nonneg hd0.le 2)
    convert h using 1
    ring
  calc
    _≤2048*(d : ℝ)^7/(d : ℝ)^10:=
      div_le_div₀ (by positivity) hnum (pow_pos hd0 _) hden
    _≤_:=by
      apply (div_le_div_iff₀ (pow_pos hd0 _) (by positivity : (0 : ℝ) < 16*(d : ℝ)^2)).mpr
      have h:=mul_le_mul_of_nonneg_right (by linarith : (32768 : ℝ) ≤ d)
        (pow_nonneg hd0.le 9)
      nlinarith only [h,show (d : ℝ)*(d : ℝ)^9=(d : ℝ)^10 by ring]

end EllipsoidFitting.Graph.CompressedLiftGram

end
