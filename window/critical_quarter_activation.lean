import window.critical_escape_marked_words

/-! # Signed activation after removing finite backtracks

The inverse-order Chebyshev propagator cancels the linear growth in the
root-mean-square finite-label backtrack. Summation through the full activation
degree therefore costs only one power of the degree in the norm bound.
-/

open Filter Topology Asymptotics MeasureTheory Matrix Polynomial
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  Quantitative.polynomialWitness

/-- Propagate a family of signed collision matrices on the actual retained matrix. -/
noncomputable def propagatedCollision {d : ℕ} (K : ℕ) (W : Mat d) (A : ℕ → Mat d) : Mat d :=
  ∑ s ∈ Finset.Ico 1 (12*K+2), aeval W (collisionPropagator K s) * A s

theorem activation_eq_propagatedCollision {d m : ℕ} (K : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    horizonErr (activationCoefficients K 0) (positiveLocalizedActivation K)
      (evaluate v f) (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K)
        (12*K+2) f)) =
      propagatedCollision K (evaluate v f) (fun s => semicircleCollision f s v) := by
  rw [activation_horizon_signed_split, firstCollisionPropagator_eq_location,
    laterCollisionSum_by_location, propagatedCollision, Finset.sum_eq_add_sum_sdiff_singleton_of_mem
      (show 1 ∈ Finset.Ico 1 (12*K+2) from Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)]
  congr 2

theorem propagatedCollision_weighted {d : ℕ} (K : ℕ) (W : Mat d) (A : ℕ → Mat d)
    {τ : ℝ} (hτ : 0 ≤ τ) (hu : τ ≤ 1) (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1)
    (hW : QFBound W (2+τ)) :
    ‖propagatedCollision K W A‖ ≤ 4*Real.exp 2 *
      ∑ s ∈ Finset.Ico 1 (12*K+2), ‖A s‖ / ((s:ℝ)+1) := by
  unfold propagatedCollision
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have hp := norm_aeval_le_of_QFBound hW (collisionPropagator K s)
    (show 0 ≤ 4*Real.exp 2 / ((s:ℝ)+1) by positivity)
    (fun _ hx => collisionPropagator_decay_edge K s hτ hu hscale (abs_le.mpr hx))
  apply (norm_mul_le _ _).trans
  rw [←mul_div_assoc,←div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

namespace BacktrackEscape

/-- Expected weighted second moment followed by one Markov inequality for the full sum. -/
theorem weighted_failure_le {d m J : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hE : ∀ s ∈ Finset.Ico 1 J,
      (∫v : Fin m → Fin d → ℝ, ((backtrackNormCorrection f s v)^2).trace ∂gaussianSample d m) ≤
        C*(s:ℝ)^2/d) :
    gaussianSample d m {v | ¬ ∑ s ∈ Finset.Ico 1 J,
      ‖backtrackNormCorrection f s v‖ / ((s:ℝ)+1) ≤ r} ≤
      ENNReal.ofReal (C*(J:ℝ)^2/d/r^2) := by
  classical
  let I := Finset.Ico 1 J
  let A := fun s (v : Fin m → Fin d → ℝ) => backtrackNormCorrection f s v
  let X := fun s v => ((A s v)^2).trace / ((s:ℝ)+1)^2
  let Y := fun v => (J:ℝ) * ∑s ∈ I, X s v
  let μ := gaussianSample d m
  let γ := (2:ℝ)*m/(d:ℝ)^2
  have hg : (m:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ]; ring
  have hn (s : ℕ) (hs : s ∈ I) (v) : (‖A s v‖ / ((s:ℝ)+1))^2 ≤ X s v := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (norm_even_le_symmetric_trace
      (backtrackNormCorrection_isSymm hd hm hg f (Finset.mem_Ico.mp hs).1 v) (by decide : 0<1)) (sq_nonneg _)
  have hi (s : ℕ) (hs : s ∈ I) : Integrable (X s) μ :=
    ((IsPolyFn.trace_pow (backtrackNormCorrection_isPolyFn hd hm hg f (Finset.mem_Ico.mp hs).1) 2).integrable).div_const _
  have hc : (I.card:ℝ) ≤ J := by exact_mod_cast (show I.card ≤ J by simp [I])
  have hsq (v) : (∑s ∈ I, ‖A s v‖/((s:ℝ)+1))^2 ≤ Y v := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun s => ‖A s v‖/((s:ℝ)+1))
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul hc (Finset.sum_le_sum fun s hs => hn s hs v)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have hY : Integrable Y μ := (integrable_finsetSum I hi).const_mul _
  have hsum : (∫v,Y v ∂μ) ≤ C*(J:ℝ)^2/d := by
    simp only [Y,integral_const_mul,integral_finsetSum I hi]
    calc
      _ ≤ (J:ℝ)*∑_s ∈ I, C/d := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
        intro s hs
        simp only [X,integral_div]
        apply (div_le_div_of_nonneg_right (hE s hs) (sq_nonneg _)).trans
        apply (div_le_iff₀ (by positivity : 0 < ((s:ℝ)+1)^2)).mpr
        rw [mul_div_right_comm]
        gcongr
        linarith
      _ = (J:ℝ)*((I.card:ℝ)*(C/d)) := by simp
      _ ≤ (J:ℝ)*((J:ℝ)*(C/d)) := by gcongr
      _ = _ := by ring
  apply (measure_mono (t:={v | r^2 ≤ Y v}) ?_).trans
  · have hmark := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun v => (sq_nonneg _).trans (hsq v)) hY (r^2)
    rw [←ofReal_measureReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact hmark.trans hsum
  intro v hv
  exact (pow_le_pow_left₀ hr.le (le_of_not_ge hv) 2).trans (hsq v)

end BacktrackEscape

private theorem activation_length_bound {ε : ℝ} (hu : ε < 1/2) {d : ℕ} (hd : 1 ≤ d) :
    ((12*degree ε d+2:ℕ):ℝ) ≤ 26*(d:ℝ)^exponent ε := by
  have h1 := Real.one_le_rpow (by exact_mod_cast hd : 1 ≤ (d:ℝ)) (exponent_pos hu).le
  push_cast
  linarith only [(degree_bounds hu hd).2,h1]

end EllipsoidFitting.Window
