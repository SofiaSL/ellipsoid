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
import graph.orbit_count
import graph.polynomial.horizontal.direct_replacement
import window.critical_window_tasks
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

/-!
# Critical remainder word mass

Total cost of the actual signed horizontal words
-/

/-! ## `critical_remainder_word_mass` -/

section

/-! # Total cost of the actual signed horizontal words

The squared child coefficients define a subprobability law with bounded
second cost moment. Exponential tilting at log(d)/K gives a polynomially
small mass outside a total cost linear in the word length and in K. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Window.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion VerticalTailVariance OriginalEstimatesProof

private theorem exp_le_quadratic {x : ℝ} (hx : 0≤ x) :
    Real.exp x ≤ 1+x+x^2*Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [inv_mul_cancel₀ (Real.exp_pos x).ne'] at h'
  nlinarith only [h',mul_le_mul_of_nonneg_left (by linarith only [h'] :
    Real.exp x-1 ≤ x*Real.exp x) hx]

/-- Exponential moment bound under the actual coefficient envelope. The
dimension enters only through the maximum child cost S and the tilt t. -/
private theorem child_mgf {α : Type*} [Fintype α] (p c : α → ℝ) {M t S : ℝ}
    (hp : ∀ i, 0≤ p i) (hc : ∀ i, 1≤ c i) (hS : ∀ i, c i≤ S)
    (hm : ∑ i, p i ≤ 1) (hM : ∑ i, p i*(c i)^2 ≤ M)
    (ht : 0≤ t) (hsmall : t*Real.exp (t*S)≤1) :
    ∑ i, p i*Real.exp (t*c i) ≤ Real.exp (2*M*t) := by
  have he (i) : Real.exp (t*c i) ≤ 1+(2*t)*(c i)^2 := by
    have hci := hc i
    have hti : t*Real.exp (t*c i)≤1 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS i) ht)) ht).trans hsmall
    have hc' : c i ≤ (c i)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hci) (zero_le_one.trans hci)]
    apply (exp_le_quadratic (mul_nonneg ht (zero_le_one.trans hci))).trans
    nlinarith only [mul_le_mul_of_nonneg_left hc' ht,
      mul_le_mul_of_nonneg_left hti (mul_nonneg ht (sq_nonneg (c i)))]
  calc _ ≤ ∑ i, (p i+(2*t)*(p i*(c i)^2)) := Finset.sum_le_sum fun i _ =>
             (mul_le_mul_of_nonneg_left (he i) (hp i)).trans_eq (by ring)
       _ = (∑ i,p i)+(2*t)*∑ i,p i*(c i)^2 := by rw [Finset.sum_add_distrib,Finset.mul_sum]
       _ ≤ 1 + (2*t)*M := add_le_add hm (mul_le_mul_of_nonneg_left hM (by positivity))
       _ ≤ _ := by simpa only [add_comm,mul_right_comm (2:ℝ)] using Real.add_one_le_exp (2*M*t)

/-- The signed word norm uses a product of squared child weights. Excluding
total cost above 2Mj+L costs at most exp(-tL), uniformly in the length j. -/
theorem word_mass_above_linear_cost {α : Type*} [Fintype α] (p c : α → ℝ) {M t S : ℝ}
    (hp : ∀ i, 0≤ p i) (hc : ∀ i, 1≤ c i) (hS : ∀ i, c i≤ S)
    (hm : ∑ i, p i ≤ 1) (hM : ∑ i, p i*(c i)^2 ≤ M)
    (ht : 0≤ t) (hsmall : t*Real.exp (t*S)≤1) (j : ℕ) (L : ℝ) :
    (∑ w : Fin j → α, if 2*M*j+L < ∑ i, c (w i) then ∏ i,p (w i) else 0) ≤
      Real.exp (-(t*L)) := by
  let U := 2*M*j+L
  have hexp := Real.exp_pos (t*U)
  have prod_id (w : Fin j → α) : (∏ i,p (w i))*Real.exp (t*∑ i,c (w i)) =
      ∏ i,(p (w i)*Real.exp (t*c (w i))) := by rw [Finset.prod_mul_distrib,Finset.mul_sum,Real.exp_sum]
  have hb := calc
    (∑ w : Fin j → α, if U < ∑ i,c (w i) then ∏ i,p (w i) else 0)*Real.exp (t*U)
      ≤ ∑ w : Fin j → α, ∏ i,(p (w i)*Real.exp (t*c (w i))) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro w _
        rw [←prod_id]
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le ht))
            (Finset.prod_nonneg fun _ _ => hp _)
        · exact (zero_mul _).le.trans (mul_nonneg (Finset.prod_nonneg fun _ _ => hp _) (Real.exp_pos _).le)
    _ = (∑ i,p i*Real.exp (t*c i))^j := by simpa only using (Fintype.sum_pow (fun i => p i*Real.exp (t*c i)) j).symm
    _ ≤ (Real.exp (2*M*t))^j := pow_le_pow_left₀
          (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le)
          (child_mgf p c hp hc hS hm hM ht hsmall) _
  apply (le_div_iff₀ hexp).mpr hb |>.trans_eq
  rw [←Real.exp_nat_mul,←Real.exp_sub]
  congr 1
  dsimp [U]
  ring

private abbrev secondCostBound : ℝ := 300000000

/-- Threshold on the sum of child costs, in units of the original trees. -/
noncomputable def wordCostBudget (ε : ℝ) (d j : ℕ) : ℝ :=
  2*secondCostBound*j+3840*(witnessCutoff+1)*(degree ε d:ℝ)

private theorem tilt_eventually {ε : ℝ} (hκ : 1/16 ≤ exponent ε) :
    ∀ᶠ d : ℕ in atTop, let K := (degree ε d:ℝ)
      let C := witnessCutoff+1
      let t := Real.log d/(48*C*K)
      0< t ∧ t*Real.exp (t*(C*K))≤1 ∧
        Real.exp (-(t*(3840*C*K))) = (d:ℝ)^(-(80:ℝ)) := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/24)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.bound zero_lt_one,eventually_ge_atTop (2:ℕ)] with d hl hd
  let K := (degree ε d:ℝ)
  let C := witnessCutoff+1
  have hd1 : (1:ℝ)< d := by exact_mod_cast hd
  have hd0 := zero_le_one.trans_lt hd1
  have hC : 1≤ C := by dsimp [C]; linarith only [witnessCutoff_pos]
  have hC0 := zero_lt_one.trans_le hC
  have hK : (d:ℝ)^exponent ε ≤ K := Nat.le_ceil _
  have hK0 := (Real.rpow_pos_of_pos hd0 _).trans_le hK
  have hK1 : (d:ℝ)^(1/24+1/48:ℝ) ≤ K :=
    (Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith only [hκ])).trans hK
  have hlog' : Real.log d ≤ (d:ℝ)^(1/24:ℝ) := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd1.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _),one_mul] using hl
  let t := Real.log d/(48*C*K)
  change 0< t ∧ t*Real.exp (t*(C*K))≤1 ∧ Real.exp (-(t*(3840*C*K)))=_
  refine ⟨div_pos (Real.log_pos hd1) (by positivity),?_,?_⟩
  · have ht : t*(C*K) = Real.log d*(1/48) := by dsimp [t]; field_simp
    rw [ht,←Real.rpow_def_of_pos hd0]
    dsimp only [t]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    apply (mul_le_mul_of_nonneg_right hlog' (Real.rpow_nonneg hd0.le _)).trans
    rw [←Real.rpow_add hd0]
    exact hK1.trans (le_mul_of_one_le_left hK0.le (by linarith : 1≤48*C))
  · rw [Real.rpow_def_of_pos hd0]
    congr 1
    dsimp [t]
    field_simp
    ring

/-- For either calibrated input, all word lengths have at most d^(-80) of
their squared coefficient mass above the linear total-cost budget. -/
theorem word_mass_of_degree_and_moments {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hκ : 1/16 ≤ exponent ε)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hdata : ∀ᶠ d : ℕ in atTop,
      let γ := aspect d (m d)
      let f := retainedWith ε b (witness hε hu).size d
      orderedMass γ f ≤ 1 ∧ FiniteForcing.costMoment γ f ≤ 300000000) :
    ∀ᶠ d : ℕ in atTop, ∀ j : ℕ, let f := retainedWith ε b (witness hε hu).size d
      let γ := aspect d (m d)
      (∑ w : Fin j → f.support, if wordCostBudget ε d j < ∑ i, ((w i).val.cost:ℝ)
        then ∏ i, γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤ (d:ℝ)^(-(80:ℝ)) := by
  filter_upwards [hdata,tilt_eventually hκ]
    with d ⟨hv,hM⟩ ⟨ht,hsmall,he⟩ j
  let K := (degree ε d:ℝ)
  let C := witnessCutoff+1
  let f := retainedWith ε b (witness hε hu).size d
  let γ := aspect d (m d)
  let p := fun t : f.support => γ^t.val.cost*(f t.val)^2
  have hmass : ∑ t, p t ≤ 1 := by
    rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)]
    exact hv
  have hm : ∑ t : f.support,p t*(t.val.cost:ℝ)^2 ≤ secondCostBound := by
    rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)]
    exact hM
  have hS (t : f.support) : (t.val.cost:ℝ) ≤ C*K :=
    (by exact_mod_cast retained_support_cost _ _ _ _ _ t.property :
      (t.val.cost:ℝ) ≤ ((witness hε hu).size d:ℝ)).trans (witness_size_le hε hu d)
  exact (word_mass_above_linear_cost p (fun t => (t.val.cost:ℝ)) (fun t => by dsimp [p,γ,aspect]; positivity)
    (fun t => by exact_mod_cast t.val.cost_pos) hS hmass hm ht.le hsmall j (3840*C*K)).trans_eq he

end EllipsoidFitting.Window.HorizontalTasks

end
