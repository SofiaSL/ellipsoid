import window.near_optimal_window
import window.critical_horizontal_pair
import window.critical_minimum_deficit
import graph.polynomial.horizontal.fourier_contraction
import graph.polynomial.vertical.column_quadratic_score
import graph.vertical.gaussian.pair_collision_probability
import window.critical_fresh_diagonal
import window.critical_chain_orthogonality
import proof.vertical.long_masked_creation_moment
import proof.vertical.fresh_split
import graph.exceptional.square_excess
import graph.cycle_ownership
import graph.square.endpoint_balance
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.overlap.dimension_bound
import graph.overlap.rough_count
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.unrestricted_wick_pairing_count
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.cut.partition
import graph.finite.exceptional_count
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.regular.wick_partition
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import graph.minimal
import graph.finite.surjection_anchors
import graph.finite.partition.sparse_encoding
import graph.graph.isotropy
import graph.polynomial.horizontal.direct_replacement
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
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.trace.overlap
import graph.exact_covariance
import graph.adjacent.deletion
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.gaussian.fourier
import graph.supported_wick_deficit_partition
import window.critical_remainder_first_centering
import graph.root.pair_coordinate_sum
import window.angular_projection_gap
import graph.vertical.gaussian.gradient_smoothing
import graph.gaussian.hermite_differentiation
import Mathlib.MeasureTheory.Function.L2Space
import graph.gram_positive_rank_one_decomposition
import linalg.psd
import Mathlib

/-!
# Critical window tasks

This module collects the following parts, each in its own section:

- `critical_window`: Both sides of the critical window
- `critical_gram_calibrated_energy`: A single collision energy test for the upper witness
- `critical_gram_long_energy`: Upper Gram energy from the long random collisions
-/

/-! ## `critical_window` -/

section

/-! # Both sides of the critical window

The conditional theorem takes the primal construction and the dual refutation
at their calibrated schedules as explicit inputs. The theorem at the end
supplies them from the estimates proved in `window/`. -/

open Filter Topology
namespace EllipsoidFitting.Window
open Quantitative EllipsoidFitting.Graph.ProperRecursion

/-- Both fitting-probability limits for half-width `d^(3/2+ε)` with prefactor one. -/
def CriticalWindow (ε : ℝ) : Prop :=
  ∀ m : ℕ → ℕ,
    ((∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ)^2/4 - (d : ℝ)^(3/2 + ε)) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1)) ∧
    ((∀ᶠ d : ℕ in atTop, (d : ℝ)^2/4 + (d : ℝ)^(3/2 + ε) ≤ m d) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0))

/-- One internal schedule with strictly smaller exponent absorbs its width
constant and proves the unit-prefactor window at the requested exponent. -/
theorem criticalWindow_of_fixed_certificates {τ ε : ℝ} (hτ : 0 < τ) (hu : τ < 1/2) (hgap : τ < ε)
    (primal : let P := witness hτ hu
      Nonempty (ConstructionControl 0 P.sampleMinus P.degree P.size P.aspectMinus
        P.primalCoefficients (inverseDegreeCube (degree τ)) (edgeMargin τ)))
    (dual : Tendsto (fun d => fitProb d ((witness hτ hu).samplePlus d)) atTop (𝓝 0)) :
    CriticalWindow ε := by
  intro m
  let P := witness hτ hu
  have hC : 0 ≤ activationWindowConstant := by norm_num [activationWindowConstant]
  have hb := (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hw : ∀ᶠ d : ℕ in atTop, activationWindowConstant * (d : ℝ)^(3/2 + τ) ≤
      (d : ℝ)^(3/2 + ε) := by
    filter_upwards [hb.eventually_ge_atTop activationWindowConstant, eventually_ge_atTop (1 : ℕ)]
      with d h hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    change activationWindowConstant ≤ (d:ℝ)^(ε-τ) at h
    apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hd0.le (3/2+τ))).trans_eq
    rw [← Real.rpow_add hd0]
    congr 1
    ring
  constructor
  · intro hm
    obtain ⟨CP⟩ := primal
    apply calibrated_primal_threshold P CP m
    filter_upwards [hw, hm, eventually_ge_atTop (1 : ℕ)] with d hwidth hsample hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hp : (d : ℝ)^(-(1/2 - τ)) * (d : ℝ)^2 = (d : ℝ)^(3/2 + τ) := by
      rw [← Real.rpow_two, ← Real.rpow_add hd0]
      congr 1
      ring
    have hδ := mul_le_mul_of_nonneg_right (slack_bounds hu d hd).1 (sq_nonneg (d : ℝ))
    rw [hp] at hδ
    change (m d : ℝ) ≤ (1 - (witness hτ hu).width * inverseDegreeCube (degree τ) d) * _ / 4
    rw [witness_width hτ hu]
    nlinarith only [mul_le_mul_of_nonneg_left hδ hC, hsample, hwidth]
  · intro hm
    apply negative_of_calibrated (W := fun d => (d : ℝ)^(3/2 + ε)) _
      dual m hm
    filter_upwards [samplePlus_le hτ hu, hw] with d hu hwidth
    exact hu.trans (add_le_add_right hwidth _)

end EllipsoidFitting.Window

end

/-! ## `critical_gram_calibrated_energy` -/

section

/-! # A single collision energy test for the upper witness -/

open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof Quantitative CriticalGram Quantitative.polynomialWitness

private theorem score_weights_subpower {ε η : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, let W := weightBound (degree ε d)
      3*(1+W+W^2) ≤ (d:ℝ)^η := by
  have hlog : (fun d : ℕ => (Real.log (d:ℝ))^2) =o[atTop] (fun d : ℕ => (d:ℝ)^η) := by
    simpa only [Function.comp_def, Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (2:ℝ) hη).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hb := (hlog.const_mul_left (10^13 : ℝ)).bound zero_lt_one
  filter_upwards [hb, (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop (26:ℕ)] with d hb hl hd
  have hd1 : 1 ≤ d := by omega
  have hd1' : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hk := (degree_bounds hu hd1).2
  have hx := Real.rpow_le_rpow_of_exponent_le hd1' (show exponent ε ≤ 1 by unfold exponent; linarith)
  rw [Real.rpow_one] at hx
  have hD : (((12 * degree ε d + 2 : ℕ):ℝ)) ≤ (d:ℝ)^2 := by
    push_cast
    have hd26 : (26:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [hk,hx,hd26,mul_nonneg (sub_nonneg.mpr hd26) (Nat.cast_nonneg (α:=ℝ) d)]
  have hlogD := Real.log_le_log (by positivity) hD
  rw [Real.log_pow] at hlogD
  let W := weightBound (degree ε d)
  have hl' : 1 ≤ Real.log (d:ℝ) := hl
  have hW0 : 0 ≤ W := by
    dsimp [W,weightBound]
    have h := Real.log_nonneg (show (1:ℝ) ≤ (12 * degree ε d + 2 : ℕ) by exact_mod_cast (by omega : 1 ≤ 12 * degree ε d + 2))
    linarith
  have hW : W ≤ 540024*Real.log d := by
    dsimp [W,weightBound]; push_cast at hlogD ⊢; linarith
  have hsq := pow_le_pow_left₀ hW0 hW 2
  change 3*(1+W+W^2) ≤ _
  calc _ ≤ (10^13:ℝ)*(Real.log d)^2 := by nlinarith only [hW,hsq,hl',sq_nonneg (Real.log d-1)]
       _ ≤ _ := by simpa only [one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (10^13:ℝ)*(Real.log d)^2),
            Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)] using hb

/-- The squared Frobenius energy of each collision, integrated on one event of
probability tending to one on the upper calibrated sample. -/
def DualCollisionEnergyAt {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (q : ℝ) (firstLevel : ℕ := 1) : Prop :=
  ∃ G : (d : ℕ) → Set (Fin ((witness hε hu).samplePlus d) → Fin d → ℝ),
    (∀ d, MeasurableSet (G d)) ∧ GaussianSampleGood (fun d v => v ∈ G d) ∧
    (∀ᶠ d : ℕ in atTop, ∀ j, firstLevel ≤ j → j ≤ 2*(12*degree ε d+2) →
      let P := witness hε hu
      let E := semicircleCollision (retainedWith ε P.dualCoefficients P.size d) j
      (∫ v in G d, frobInner (E v) (E v) ∂gaussianSample d (P.samplePlus d)) ≤ (d:ℝ)^q)

/-- Any power strictly below the calibrated inverse-cube slack is negligible. -/
theorem neg_power_small {ε b : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hb : 1/2 - ε < b) :
    (fun d : ℕ => (d : ℝ)^(-b)) =o[atTop] inverseDegreeCube (degree ε) := by
  apply IsLittleO.trans_isBigO _ (slack_theta hε hu).symm.isBigO
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd h0
    exact absurd h0 (Real.rpow_pos_of_pos (by exact_mod_cast hd) _).ne'
  · have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    change (d : ℝ)^(-(b-(1/2-ε))) = (d : ℝ)^(-b) / (d : ℝ)^(-(1/2-ε))
    rw [← Real.rpow_sub hd0]
    congr 1
    ring

/-- On the calibrated upper sample, a gated squared Frobenius moment at each
collision level suffices for the empirical energy tests. The gate is common to
all levels, and no union bound over the growing set of levels is required. -/
theorem dual_empirical_energies_of_collision_power {ε q b : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hb : 1/2-ε < b) (hq : q < 1-2*b) (control : DualCollisionEnergyAt hε hu q) :
    DualEmpiricalEnergies hε hu := by
  obtain ⟨G,hGm,hG,hE⟩ := control
  let P := witness hε hu
  let X := dualGramScore hε hu
  let F := fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    |X .linear d v| + |X .mixed d v| + |X .nonlinear d v|
  have hF (d) (v) : 0 ≤ F d v := by dsimp [F]; positivity
  have hI d t : Integrable (fun v => |X t d v|) (gaussianSample d (P.samplePlus d)) :=
    (score_poly _ _ t).integrable.abs
  let a := (1-q)/2
  let η := (a-b)/2
  have hη : 0 < η := by dsimp [η,a]; linarith
  let R := fun d : ℕ => (d:ℝ)^(1-b)
  have hz := (tendsto_rpow_neg_atTop hη).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hcut : GaussianSampleGood (fun d v => (G d).indicator (F d) v ≤ R d) := by
    apply feedback_good_of_rate (r := fun d => ENNReal.ofReal ((d:ℝ)^(-η)))
      (by simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hz)
    filter_upwards [hE,score_weights_subpower hε hu hη,
      P.eventually_dual_coefficients,P.eventually_dual_variance,eventually_ge_atTop (1:ℕ)]
      with d hE hw hc hV hd
    let K := degree ε d
    let r := (d:ℝ)^(-a)
    let f := retainedWith ε P.dualCoefficients P.size d
    let μ := gaussianSample d (P.samplePlus d)
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hr : 0 < r := Real.rpow_pos_of_pos hd' _
    have hR : 0 < R d := Real.rpow_pos_of_pos hd' _
    have hcal : (P.samplePlus d:ℝ)/(d:ℝ)^2 ≤ aspect d (P.samplePlus d)/2 := by unfold aspect; apply le_of_eq; ring
    have hrad : (d:ℝ)*r^2 = (d:ℝ)^q := by
      dsimp [r,a]
      rw [←Real.rpow_natCast ((d:ℝ)^_) 2,←Real.rpow_mul hd'.le]
      nth_rw 1 [←Real.rpow_one (d:ℝ)]
      rw [←Real.rpow_add hd']; congr 1; push_cast; ring
    obtain ⟨hl, hm, hq⟩ := scores_of_collision_energy f (μ := μ.restrict (G d)) Measure.restrict_le_self
      K hr (fun j hj _ => retained_level_energy_le (by omega) (by unfold aspect; positivity)
        hcal (P.dualCoefficients d) K (12*K+2) (P.size d) hc.1 hV.2 j hj)
      (fun j hj hD => (hE j hj hD).trans_eq hrad.symm)
    have hi := ((hI d .linear).add (hI d .mixed)).add (hI d .nonlinear)
    have hIc : Integrable ((G d).indicator (F d)) μ := hi.indicator (hGm d)
    have hsum : (∫ v in G d, F d v ∂μ) ≤ 3*(1+weightBound K+(weightBound K)^2)*(d*r) := by
      dsimp only [F]
      have h₁ : Integrable (fun v => |X .linear d v| + |X .mixed d v|) (μ.restrict (G d)) :=
        (hI d .linear).integrableOn.add (hI d .mixed).integrableOn
      rw [integral_add h₁ (hI d .nonlinear).integrableOn,
        integral_add (hI d .linear).integrableOn (hI d .mixed).integrableOn]
      exact (add_le_add (add_le_add hl hm) hq).trans_eq (by ring)
    have hprob := (hIc.div_const (R d)).measure_le_integral
      (.of_forall fun v => div_nonneg (Set.indicator_nonneg (fun v _ => hF d v) _) hR.le)
      (s := {v | ¬ (G d).indicator (F d) v ≤ R d})
      (fun v h => (one_le_div hR).mpr (lt_of_not_ge h).le)
    apply hprob.trans
    rw [integral_div,integral_indicator (hGm d)]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right (hsum.trans (mul_le_mul_of_nonneg_right hw (by positivity))) hR.le).trans_eq
    dsimp only [R,r]
    nth_rw 2 [←Real.rpow_one (d:ℝ)]
    rw [←Real.rpow_add hd',←Real.rpow_add hd',←Real.rpow_sub hd']
    congr 1
    dsimp [η]
    ring
  apply dual_empirical_energies_of_score_radius hε hu (neg_power_small hε hu hb) ((hG.and hcut).mono ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd v h
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have scale : R d = (d : ℝ)^(-b) * d := by
    dsimp [R]
    nth_rw 3 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd0]
    congr 1
    ring
  obtain ⟨hg,hc⟩ := h
  rw [Set.indicator_of_mem hg] at hc
  change |X .linear d v|+|X .mixed d v|+|X .nonlinear d v| ≤ R d at hc
  rw [scale] at hc
  exact ⟨by linarith only [hc,abs_nonneg (X .mixed d v),abs_nonneg (X .nonlinear d v)],
    by linarith only [hc,abs_nonneg (X .linear d v),abs_nonneg (X .nonlinear d v)],
    (le_abs_self _).trans (by linarith only [hc,abs_nonneg (X .linear d v),abs_nonneg (X .mixed d v)])⟩

end EllipsoidFitting.Window

end

/-! ## `critical_gram_long_energy` -/

section

/-! # Upper Gram energy from the long random collisions

The short random collision has subpower squared Frobenius energy on the
full sample. Each finite backtrack has energy tending uniformly to zero
through twice the activation degree. Thus the common upper event needs
to control only the difference between the full and short random sectors.
-/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Window
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalJoin
  OriginalEstimatesProof.ActualMixedCollision Quantitative Quantitative.polynomialWitness

private theorem energy_three {d : ℕ} (A B C : Mat d) :
    frobInner (A+B+C) (A+B+C) ≤ 3*(frobInner A A+frobInner B B+frobInner C C) := by
  simp only [frobInner_eq_sum,Matrix.add_apply,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (A i j-B i j),sq_nonneg (B i j-C i j),sq_nonneg (A i j-C i j)]

theorem random_poly {d m s : ℕ} (f : DerivationTree →₀ ℝ) (hs : 0< s) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => randomCollisionPart f s v i j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simpa only [randomCollisionPart,Matrix.add_apply,randomCollisionLevel,Bool.false_eq_true,ite_false,ite_true] using
    (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=n) f false i j).add
      (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=n) f true i j)

private theorem energy_integrable {d m : ℕ} {X : (Fin m → Fin d → ℝ) → Mat d}
    (hX : ∀ i j, IsPolyFn (fun v => X v i j)) :
    Integrable (fun v => frobInner (X v) (X v)) (gaussianSample d m) := by
  simp only [frobInner_eq_sum]
  exact (IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hX i j).mul (hX i j)).integrable

private theorem backtrack_budget {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (C : ℝ) (hC : 0< C) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, s≤2*(12*degree ε d+2) → C*(s:ℝ)^2/d ≤ 1 := by
  have ht := (pow_div_dimension hu 2 (t:=1) (by unfold exponent; push_cast; linarith)).trans_tendsto
    (quadraticDegree.slack_tendsto (degree_tendsto hu))
  filter_upwards [ht.eventually_le_const (show 0 < (C*28^2)⁻¹ by positivity),
    (degree_tendsto hu).eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d h hk hd s hs
  have hk' : (1:ℝ)≤ degree ε d := by exact_mod_cast hk
  have hD : (s:ℝ) ≤ 28*(degree ε d:ℝ) := by
    have hs' : (s:ℝ) ≤ ((2*(12*degree ε d+2):ℕ):ℝ) := by exact_mod_cast hs
    push_cast at hs'
    linarith
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  change (degree ε d:ℝ)^2/(d:ℝ)^(1:ℝ) ≤ _ at h
  rw [Real.rpow_one] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0≤ C*28^2 by positivity)
  rw [mul_inv_cancel₀ (by positivity)] at hh
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2) hC.le) hd0.le).trans
  exact (by simpa only [mul_pow,mul_assoc,mul_div_assoc] using hh)

end EllipsoidFitting.Window

end
