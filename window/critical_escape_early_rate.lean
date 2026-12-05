import window.critical_escape_remainder_levels
import window.critical_escape_discarded_mass
import window.critical_remainder_word_mass
import window.critical_remainder_first_mean
import graph.horizontal.terminal_norm
import random_matrix.hermite_contractions
import graph.trace.overlap
import graph.exact_covariance
import graph.overlap.rough_count
import graph.block.peak_existence
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.centered.hermite_copy_moments
import graph.wick.matching_edge_chart
import window.critical_glue_block_sampling
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import graph.horizontal.full_backtrack
import graph.vertical.gaussian.pair_collision_probability
import window.critical_window_tasks
import graph.polynomial.horizontal.direct_replacement
import window.near_optimal_window
import window.critical_minimum_deficit
import graph.reference.oriented_marked_aggregation
import graph.vertical.tail_variance
import graph.counting
import graph.variance.seminorm
import Mathlib.Algebra.Order.Chebyshev
import graph.orbit_equality
import graph.variance.classes
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import graph.coefficient_contraction
import graph.adjacent.deletion
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.gaussian.fourier
import graph.supported_wick_deficit_partition
import proof.polynomial.vertical.created.witness
import proof.vertical.long_double_source_transport
import proof.polynomial.vertical.feedback
import graph.polynomial.collision.critical_fourth
import graph.polynomial.horizontal.chain_pairs
import quantitative.polynomial
import graph.defect_port_cut
import graph.critical.repeated_circle_completion
import proof.polynomial.vertical
import graph.polynomial.horizon
import window.critical_escape_early_fourth

/-! # Full-cost random escape through polynomially early locations

At early locations the four-copy trace spends different powers on the word
length and the maximum cost of a retained tree. The cubic cost moment grows
logarithmically with degree. These estimates control the original signed
collision at the calibrated tree cutoff through a polynomial number of
locations. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins

private theorem early_of_cubic_bounds {ε β ρ C B : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hr : 0 < ρ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (h₁ : 11*exponent ε+19*β < 1) (h₂ : 23*exponent ε+27*β < 2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hwick : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      let J := ⌊(d:ℝ)^β⌋₊
      let S := (witness hε hu).size d
      let N := 2*(J*S)+1
      16*N ≤ d → 2*recoveredProfileConstant*(N:ℝ)^8 ≤ d → ∀ n, n+1 < J →
      (∑ z : Fin 4 → Bool,∑ w : SupportedOriginalWickInput f (4*(n+2)),|collisionFourthTerm d (m d) z w|) ≤
        C*(1+thirdCostBound (degree ε d))^4*(J:ℝ)^15*((S:ℝ)+1)^11/d + B*(N:ℝ)^23/(d:ℝ)^2) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 ⌊(d:ℝ)^β⌋₊, ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ ρ) := by
  let κ := exponent ε
  let t := min (1-(11*κ+19*β)) (2-(23*κ+27*β))/100
  have ht : 0 < t := by dsimp [t,κ]; exact div_pos (lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)) (by norm_num)
  have ht₁ : 100*t ≤ 1-(11*κ+19*β) := by dsimp [t]; linarith only [min_le_left (1-(11*κ+19*β)) (2-(23*κ+27*β))]
  have ht₂ : 100*t ≤ 2-(23*κ+27*β) := by dsimp [t]; linarith only [min_le_right (1-(11*κ+19*β)) (2-(23*κ+27*β))]
  have hk : 0 < κ := exponent_pos hu
  let α := κ+2*t
  let u := 1-(8*t+19*β+11*α)
  let v := 2-(4*β+23*(β+α))
  have hu' : 0 < u := by dsimp only [u,α]; linarith only [ht₁,ht]
  have hv : 0 < v := by dsimp only [v,α]; linarith only [ht₂,ht]
  let J := fun d : ℕ => ⌊(d:ℝ)^β⌋₊
  let S := (witness hε hu).size
  let N := fun d => 2*(J d*S d)+1
  let M := fun d => thirdCostBound (degree ε d)
  let f := retainedWith ε c S
  have hlarge := ((tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 3
  have hS := calibrated_escape_schedule_bounds hε hu (show exponent ε < κ+t by dsimp only [κ]; linarith)
  have hscale : ∀ᶠ d : ℕ in atTop, (J d:ℝ) ≤ (d:ℝ)^β ∧
      (S d:ℝ)+1 ≤ (d:ℝ)^α ∧ (N d:ℝ) ≤ (d:ℝ)^(β+α) ∧ 1+M d ≤ (d:ℝ)^(2*t) := by
    filter_upwards [hlarge,hS,thirdCostBound_eventually_le_rpow hε hu ht,eventually_ge_atTop (1:ℕ)] with d hlg hs hm hd
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hd0 := zero_lt_one.trans_le hd1
    have hJ : (J d:ℝ) ≤ (d:ℝ)^β := Nat.floor_le (by positivity)
    have hs0 : (S d:ℝ) ≤ (d:ℝ)^(κ+t) := (Nat.cast_le.mpr (le_max_left ..)).trans hs.1
    have hs1 := Real.one_le_rpow hd1 (show 0 ≤ κ+t by linarith)
    have hj1 := Real.one_le_rpow hd1 hβ
    have ht1 := Real.one_le_rpow hd1 ht.le
    change 3 ≤ (d:ℝ)^t at hlg
    have hx : (d:ℝ)^α = (d:ℝ)^(κ+t)*(d:ℝ)^t := by
      rw [←Real.rpow_add hd0]; congr 1; dsimp [α]; ring
    refine ⟨hJ,?_,?_,?_⟩
    · rw [hx]
      linarith only [hs0,hs1,mul_le_mul_of_nonneg_left hlg (Real.rpow_nonneg hd0.le (κ+t))]
    · rw [Real.rpow_add hd0,hx]
      have hjS := mul_le_mul hJ hs0 (Nat.cast_nonneg _) (Real.rpow_nonneg hd0.le _)
      have hjs1 := one_le_mul_of_one_le_of_one_le hj1 hs1
      have h3 := mul_le_mul_of_nonneg_left hlg (mul_nonneg (Real.rpow_nonneg hd0.le β) (Real.rpow_nonneg hd0.le (κ+t)))
      dsimp only [N]; push_cast
      nlinarith only [hjS,hjs1,h3]
    · rw [show 2*t=t+t by ring,Real.rpow_add hd0]
      change 1+thirdCostBound (degree ε d) ≤ _
      nlinarith only [hm,ht1,mul_le_mul_of_nonneg_right hlg (Real.rpow_nonneg hd0.le t)]
  have hsize := hscale.mono fun _ h => h.2.2.1
  have hcap := eventually_profile_cap (N:=N) (max 16 (2*recoveredProfileConstant))
    (show 8*(β+α) < 1 by dsimp only [v,α] at hv ⊢; linarith only [hv,hβ]) hsize
  have decay (a : ℝ) (ha : 0 < a) (b : ℝ) :
      Tendsto (fun d : ℕ => b*(d:ℝ)^(-a)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul b
  have hlim := ENNReal.tendsto_ofReal ((decay u hu' (ρ⁻¹^4*C)).add (decay v hv (ρ⁻¹^4*B)))
  simp only [add_zero,ENNReal.ofReal_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ => zero_le)
  filter_upwards [hcap,hscale,hwick,eventually_ge_atTop (1:ℕ)] with d hc ⟨hj,hs,hn,hm⟩ hwick hd
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hN1 : 1 ≤ (N d:ℝ) := by exact_mod_cast (show 1 ≤ N d by dsimp [N]; omega)
  have h8 : 0 ≤ (N d:ℝ)^8 := by positivity
  have hN8 : (N d:ℝ) ≤ (N d:ℝ)^8 := by simpa using pow_le_pow_right₀ hN1 (by decide : 1 ≤ 8)
  have hdN : 16*N d ≤ d := by
    exact_mod_cast ((mul_le_mul_of_nonneg_left hN8 (by norm_num : (0:ℝ)≤16)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left 16 (2*recoveredProfileConstant)) h8).trans hc))
  have hncap := (mul_le_mul_of_nonneg_right (le_max_right 16 (2*recoveredProfileConstant)) h8).trans hc
  let R := 1+M d
  have hM0 : 0 ≤ M d := by
    dsimp [M,thirdCostBound]
    have h := Real.log_nonneg (show 1 ≤ 12*(degree ε d:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) (degree ε d)])
    positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  apply (escape_failure_le_native (skip:=0) hr (J d) (f d)
    (show 0 ≤ C*R^4*(J d:ℝ)^15*((S d:ℝ)+1)^11/d + B*(N d:ℝ)^23/(d:ℝ)^2 by positivity)
    (fun n he => hwick hdN hncap n (Finset.mem_Ico.mp he).2)).trans
  apply ENNReal.ofReal_le_ofReal
  have hdiv (z : ℝ) : (d:ℝ)^z/d = (d:ℝ)^(z-1) := by rw [Real.rpow_sub hd0,Real.rpow_one]
  have h₁' : ρ⁻¹^4*C*(R^4*(J d:ℝ)^19*((S d:ℝ)+1)^11/(d:ℝ)) ≤ ρ⁻¹^4*C*(d:ℝ)^(-u) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ hR hm 4) (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 19)
        (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) hs 11) (by positivity) (by positivity)) hd0.le).trans_eq
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,
      ←Real.rpow_add hd0,←Real.rpow_add hd0,hdiv]
    congr 1
    dsimp [u]; ring
  have h₂' : ρ⁻¹^4*B*((J d:ℝ)^4*(N d:ℝ)^23/(d:ℝ)^2) ≤ ρ⁻¹^4*B*(d:ℝ)^(-v) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 4)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 23) (by positivity) (by positivity)) (sq_nonneg (d:ℝ))).trans_eq
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,
      ←Real.rpow_natCast (d:ℝ) 2,←Real.rpow_sub hd0]
    congr 1
    dsimp [v]; ring
  apply le_trans (le_of_eq ?_) (add_le_add h₁' h₂')
  ring

/-- Full-cost calibrated random collision, cumulatively over the positive
locations below `floor(d^β)`, at every fixed positive radius. -/
theorem calibrated_early_all_tree_escape {ε β ρ : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hr : 0 < ρ) (hβ : 0 ≤ β) (h₁ : 11*exponent ε+19*β < 1) (h₂ : 23*exponent ε+27*β < 2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 ⌊(d:ℝ)^β⌋₊, ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ ρ) := by
  let b := recoveredProfileConstant
  have hb : 0 ≤ b := by dsimp [b,recoveredProfileConstant]; positivity
  have hc := cubicDeficitConstant_nonneg
  apply early_of_cubic_bounds hε hu hr (C:=2*b^5*cubicDeficitConstant) (B:=4*b^6)
    (by positivity) (by positivity) hβ h₁ h₂
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_third_cost hε hu fam]
    with d ⟨hd,hm,hdm,hf,hs,hv,_⟩ hM
  let S := (witness hε hu).size d
  let J := ⌊(d:ℝ)^β⌋₊
  let N := 2*(J*S)+1
  let M := thirdCostBound (degree ε d)
  let f := retainedWith ε c (witness hε hu).size d
  have hM0 : 0 ≤ M := by
    dsimp [M,thirdCostBound]
    have h := Real.log_nonneg (show 1 ≤ 12*(degree ε d:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) (degree ε d)])
    positivity
  dsimp only
  intro hdim hcap n hn
  have hle : n+1 ≤ J := Nat.le_of_lt hn
  have hN := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right S hle)) 1
  have h := cubic_early_fourth_bound hd hm (hdim.trans hdm) hdim (by unfold aspect; positivity)
    (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    f hf hs hv hM0 hM hN hcap
  apply h.trans
  calc
    _ = (2*b^5*cubicDeficitConstant)*(1+M)^4*((n+1:ℕ):ℝ)^15*((S:ℝ)+1)^11/d + 4*b^6*(N:ℝ)^23/(d:ℝ)^2 := by dsimp only [b]; ring
    _ ≤ _ := by
      gcongr

end EllipsoidFitting.Window.ProfileEscape
