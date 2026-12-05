import window.critical_escape_sparse_minimum
import window.critical_escape_remainder_levels
import window.critical_escape_quarter_minimum

/-! # Sparse minimum-deficit diagrams on the full quarter horizon

The calibrated tree and location cutoffs both have exponent `1/12`. After
the cubic moment pays for three incidences in each length-one head, up to
fifteen remaining powers give a per-level bound `d^(-4p)` for `p < 3/32`. -/

open Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
open private eventually_power_cap from window.critical_profile_escape_rate

/-- For arbitrary calibrated degree and up to thirty effective pins at
deficit two, the full-horizon absolute Wick mass has rate `d^(-4p)` if
`kκ/2 + 4p < 1`. -/
theorem calibrated_sparse_minimum_fourth_of_budget {h k : ℕ} (hh : h ≤ 3) (hk : k ≤ 30)
    {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hp : 0 ≤ p)
    (hbudget : (exponent ε)*(1/2)*(k:ℝ)+4*p < 1)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, n+1 < levels ε d →
      sparseMinimumFourthWithHeads h k d (m d) n (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  let t := (1-((exponent ε)*(1/2)*(k:ℝ)+4*p))/200
  let a := exponent ε+t
  let w := a+2*t
  have ht : 0 < t := by dsimp only [t]; linarith
  have hκ := exponent_pos hu
  have hκ' : exponent ε < 1/6 := by unfold exponent; linarith
  have ht' : t ≤ 1/200 := by
    have hk0 := mul_nonneg hκ.le (Nat.cast_nonneg (α:=ℝ) k)
    dsimp only [t]; linarith
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hw : 0 ≤ w := by dsimp only [w]; linarith
  have hfit : 9*t+(w*(1/2))*(k:ℝ)-1 ≤ -4*p := by
    have hkt := mul_le_mul_of_nonneg_left (by exact_mod_cast hk : (k:ℝ) ≤ 30) ht.le
    have he : 200*t=1-((exponent ε)*(1/2)*(k:ℝ)+4*p) := by dsimp only [t]; ring
    dsimp only [w,a]; linarith only [he,hkt,ht]
  let S := (witness hε hu).size
  let N := fun d => 2*S d*(levels ε d+1)+1
  let M := fun d => thirdCostBound (degree ε d)
  have hS := calibrated_escape_schedule_bounds hε hu (show exponent ε < a by dsimp only [a]; linarith)
  have hN : ∀ᶠ d : ℕ in atTop, (N d:ℝ) ≤ (d:ℝ)^(2*a) := hS.mono fun _ h => h.2
  have hdim := eventually_power_cap 1 16 (by dsimp only [a]; linarith : (1:ℝ)*(2*a)<1) hN
  have hM := thirdCostBound_eventually_le_rpow hε hu ht
  have hlg := ((tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 2 sparseMinimumConstant)
  filter_upwards [hS,hdim,hM,hlg,calibrated_profile_inputs _ _ fam,calibrated_third_cost _ _ fam]
    with d hsch hdim hm hlg ⟨hd,hmd,hmd',hf,hcost,hv,_⟩ hthird n hn
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := zero_lt_one.trans_le hd1
  have ht2 : 2 ≤ (d:ℝ)^t := (le_max_left ..).trans hlg
  have htB : sparseMinimumConstant ≤ (d:ℝ)^t := (le_max_right ..).trans hlg
  have hnd : 16*N d ≤ d := by
    rw [pow_one] at hdim
    exact_mod_cast hdim
  have hnJ : n+1 ≤ levels ε d+1 := by omega
  have hnN : 2*((n+1)*S d)+1 ≤ N d := by
    dsimp only [N]
    rw [mul_comm (n+1) (S d),←mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hnJ) _
  have hlen : ((n+1:ℕ):ℝ) ≤ (d:ℝ)^a :=
    (Nat.cast_le.mpr (hnJ.trans (le_max_right ..))).trans hsch.1
  have hs : (S d:ℝ) ≤ (d:ℝ)^a := (Nat.cast_le.mpr (le_max_left ..)).trans hsch.1
  have hs1 := Real.one_le_rpow hd1 ha
  have hW := Real.one_le_rpow hd1 hw
  have hsplus : (S d:ℝ)+1 ≤ (d:ℝ)^w := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hd1 (by dsimp only [w]; linarith : a+t ≤ w))
    rw [Real.rpow_add hd0]
    nlinarith only [hs,hs1,mul_le_mul_of_nonneg_left ht2 (Real.rpow_nonneg hd0.le a)]
  have hM0 : 0 ≤ M d := by
    unfold M thirdCostBound
    have h := Real.log_nonneg (show 1 ≤ 12*(degree ε d:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) (degree ε d)])
    positivity
  have hMplus : 1+M d ≤ (d:ℝ)^(2*t) := by
    rw [show 2*t=t+t by ring,Real.rpow_add hd0]
    change M d ≤ (d:ℝ)^t at hm
    nlinarith only [hm,ht2,mul_le_mul_of_nonneg_right ht2 (Real.rpow_nonneg hd0.le t)]
  have hfirst : ((n+1:ℕ):ℝ)*(1+M d) ≤ (d:ℝ)^w := by
    rw [show w=a+2*t from rfl,Real.rpow_add hd0]
    exact mul_le_mul hlen hMplus (by positivity) (by positivity)
  have htenth := mul_le_mul hfirst (pow_le_pow_left₀ (by positivity) hsplus 7) (by positivity) (by positivity)
  have hprice := sparse_minimum_fourth_bound_of_head_budget (h:=h) (k:=k) hd (by unfold aspect; positivity)
    (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    _ hf hcost hv hM0 hthird hW hfirst (htenth.trans (by
      rw [←pow_succ']; exact pow_le_pow_right₀ hW (by decide))) (show 1 ≤ 1+M d by linarith)
    (Or.inr ⟨hh,(by linarith : (S d:ℝ) ≤ (d:ℝ)^w),by linarith⟩) hmd (hnd.trans hmd') hnd hnN
  have hQ : sparseMinimumConstant*(1+M d)^4 ≤ (d:ℝ)^(9*t) := by
    apply (mul_le_mul htB (pow_le_pow_left₀ (by positivity) hMplus 4) (by positivity) (by positivity)).trans_eq
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0]
    congr 1; push_cast; ring
  apply hprice.trans
  calc
    _ ≤ (d:ℝ)^(9*t)*(Real.sqrt ((d:ℝ)^w))^k/d := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hQ (by positivity)) hd0.le
    _ = (d:ℝ)^(9*t+(w*(1/2))*(k:ℝ)-1) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hd0.le,←Real.rpow_mul_natCast hd0.le,
        ←Real.rpow_add hd0,Real.rpow_sub hd0,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 hfit

open private escape_length_decay from window.critical_escape_minimum_stratum

end EllipsoidFitting.Window.ProfileEscape
