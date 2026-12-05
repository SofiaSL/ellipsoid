import proof.tracefree_polar
import proof.radial.stein

/-!
# Ingredients for the inverse lift of the trace-free diagonal

On the windows the inverse lift of the trace-free diagonal is `Φ_θ(ε)`: the angular linear map
`Φ_θ` applied to the radial vector `ε_a = 1 - 1/|v_a|²`. The directions `θ` and the radial vector
are independent, so the estimate splits into an angular event and a radial tail at fixed `θ`.

This file proves the radial tail and the facts the angular event uses. On the gate, `Φ_θ(ε)` is an
affine image of the radial sum `Σ_a ψ_d(|v_a|²) Φ_θ(e_a)`, and the radial Stein recursion bounds
its `80`-th trace moment by `(Cν/d)^39 (CT/d)` (`angularDiagLift_radial_tail`). The remaining
lemmas give measurability of the quadratic-form event (`measurableSet_qfBound`), the permutation
covariance of the capped diagonal residual, and integrability of its trace powers.
-/

open Matrix MeasureTheory Filter Topology ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof Quantitative CompressedLiftGram GramRankOne MPInverse
open ProductVariance ProjectedIdentityRotation

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-- Quadratic-form bounds define measurable sets. -/
theorem measurableSet_qfBound {α : Type*} [MeasurableSpace α] {d : ℕ} (f : α → Mat d)
    (hf : ∀ a b, Measurable fun x => f x a b) (r : ℝ) :
    MeasurableSet {x | QFBound (f x) r} := by
  have hsymm : MeasurableSet {x | (f x).IsSymm} := by
    have he : {x | (f x).IsSymm} = ⋂ i, ⋂ j, {x | f x j i = f x i j} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsSymm.ext_iff]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (hf j i) (hf i j)
  have hclosed : IsClosed {E : Fin d → Fin d → ℝ |
      ∀ y : Fin d → ℝ, |y ⬝ᵥ ((E : Mat d) *ᵥ y)| ≤ r * (y ⬝ᵥ y)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun y => isClosed_le ?_ continuous_const
    simp only [dotProduct, Matrix.mulVec]
    exact (continuous_finsetSum _ fun i _ => continuous_const.fun_mul
      (continuous_finsetSum _ fun j _ =>
        (continuous_apply_apply i j).fun_mul continuous_const)).abs
  have hF : Measurable fun x => (f x : Fin d → Fin d → ℝ) :=
    measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => hf a b
  have hq : MeasurableSet {x | ∀ y : Fin d → ℝ, |y ⬝ᵥ (f x *ᵥ y)| ≤ r * (y ⬝ᵥ y)} :=
    hF hclosed.measurableSet
  exact hsymm.inter hq

/-! ## The angular event -/

/-- The permutation matrix of `π`, as a rotation. -/
private def u14_permRot {d : ℕ} (π : Equiv.Perm (Fin d)) : Rotation d :=
  ⟨π.permMatrix ℝ, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
      inv_mul_cancel, Matrix.permMatrix_one]⟩

private theorem u14_conjugate_permRot_diagonal {d : ℕ} (π : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    conjugate (u14_permRot π) (Matrix.diagonal x) = Matrix.diagonal (x ∘ π) := by
  ext i j
  simp [conjugate, u14_permRot, Matrix.mul_apply, Matrix.diagonal_apply, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply]
  rw [Finset.sum_eq_single (π i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private theorem u14_conjugate_pow {d : ℕ} (U : Rotation d) (X : Mat d) (k : ℕ) :
    conjugate U X ^ k = conjugate U (X ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, conjugate_mul, ← pow_succ]

/-- Permuting the pattern is conjugating by the permutation matrix after rotating the sample. -/
private theorem u14_cappedDiagResidual_perm {d m : ℕ} (π : Equiv.Perm (Fin d))
    (v : Fin m → Fin d → ℝ) (lam : ℝ) (x : Fin d → ℝ) :
    cappedDiagResidual (rotateSample (u14_permRot π) v) lam (x ∘ π) =
      conjugate (u14_permRot π) (cappedDiagResidual v lam x) := by
  rw [cappedDiagResidual, cappedDiagResidual, ← u14_conjugate_permRot_diagonal, ridgeMap_rotate,
    ridgeTrace_rotate, conjugate_smul]

/-- **Exchangeability.** The trace moments of the capped residual of a permuted pattern do not
depend on the permutation. -/
private theorem u14_integral_perm {d m : ℕ} (π : Equiv.Perm (Fin d)) (lam : ℝ)
    (x : Fin d → ℝ) (n : ℕ) :
    ∫ v, (cappedDiagResidual v lam (x ∘ π) ^ n).trace ∂gaussianSample d m =
      ∫ v, (cappedDiagResidual v lam x ^ n).trace ∂gaussianSample d m := by
  have h := integral_rotateSample (m := m) (u14_permRot π)
    (fun v => (cappedDiagResidual v lam (x ∘ π) ^ n).trace)
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [u14_cappedDiagResidual_perm, u14_conjugate_pow, trace_conjugate]

private theorem u14_perm_dot {d : ℕ} (hd : 2 ≤ d) (π : Equiv.Perm (Fin d)) :
    (twoValuedPattern d ∘ π) ⬝ᵥ (twoValuedPattern d ∘ π) = 1 :=
  (comp_equiv_dotProduct_comp_equiv _ _ π).trans (twoValuedPattern_dotProduct hd)

private theorem u14_integrable_trace_pow {d m : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (π : Equiv.Perm (Fin d)) (n : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      (cappedDiagResidual v lam (twoValuedPattern d ∘ π) ^ n).trace) (gaussianSample d m) := by
  refine integrable_bounded (B := (d : ℝ) * ((d : ℝ) * 1 + 1) ^ n) ?_ ?_
  · simp only [Matrix.trace, Matrix.diag]
    exact Finset.measurable_fun_sum _ (fun a _ => measurable_matrix_power_entries
      (fun v : Fin m → Fin d → ℝ => cappedDiagResidual v lam (twoValuedPattern d ∘ π))
      (measurable_cappedDiagResidual_entry lam _) n a a)
  · intro v
    refine matrix_trace_abs_le (matrix_power_abs_le zero_le_one ?_ n)
    intro a b
    have h := (entry_square_le_frobInner _ a b).trans
      (cappedDiagResidual_frob_le v hlam (twoValuedPattern d ∘ π))
    rw [u14_perm_dot hd] at h
    exact (sq_le_one_iff_abs_le_one _).mp h

/-! ## The radial tail -/

/-- On the row-norm gate, the angular lift of the radial deviation is an affine image of the
radial sum `Σ_a ψ_d(|v_a|²) Φ_θ(e_a)`. -/
private theorem u15_lift_eq_radial {d s : ℕ} (hd : 8 ≤ d) (θ v : Fin s → Fin d → ℝ)
    (hv : ∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2) :
    angularDiagLift θ (fun c => 1 - (v c ⬝ᵥ v c)⁻¹) =
      (1 - 2 / (d : ℝ))⁻¹ • ((∑ a, radialCoeff d (v a ⬝ᵥ v a) • angularDiagLift θ (Pi.single a 1)) -
        (2 / (d : ℝ)) • angularDiagLift θ (fun _ => 1)) := by
  have hdR : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ : 2 / (d : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h1δ : (1 : ℝ) - 2 / d ≠ 0 := by linarith
  rw [angularDiagLift_eq_sum θ (fun c => 1 - (v c ⬝ᵥ v c)⁻¹),
    angularDiagLift_eq_sum θ (fun _ => 1), Finset.smul_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hr : 1 / 2 ≤ v c ⬝ᵥ v c := by linarith [(abs_le.mp (hv c)).1]
  rw [radialCoeff_of_half_le d hr, one_smul, ← sub_smul, smul_smul]
  congr 1
  rw [show 1 - (1 - 2 / (d : ℝ)) / (v c ⬝ᵥ v c) - 2 / d =
      (1 - 2 / d) * (1 - (v c ⬝ᵥ v c)⁻¹) by ring, ← mul_assoc, inv_mul_cancel₀ h1δ, one_mul]

/-- **The radial tail at a fixed angular configuration.** If the variance proxy of `θ` is at
most `ν` with trace at most `T`, and the angular lift of the constant vector is at most `c₁`,
then on the gate the angular lift of the radial deviation exceeds `t` with probability at most
`(Kqν/d)^(q-1) (KT/d) / (t/2)^(2q)`. -/
theorem angularDiagLift_radial_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ {d s : ℕ}, 8 ≤ d → ∀ (θ : Fin s → Fin d → ℝ) {ν T c₁ t : ℝ},
      0 ≤ ν → QFBound (angularProxy θ) ν → (angularProxy θ).trace ≤ T →
      QFBound (angularDiagLift θ (fun _ => 1)) c₁ → 0 < t → 2 / (d : ℝ) * c₁ ≤ t / 4 →
      ∀ q : ℕ, 1 ≤ q →
        gaussianSample d s {v | (∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2) ∧
          ¬QFBound (angularDiagLift θ (fun c => 1 - (v c ⬝ᵥ v c)⁻¹)) t} ≤
            ENNReal.ofReal ((K * q * ν / d) ^ (q - 1) * (K * T / d) / (t / 2) ^ (2 * q)) := by
  obtain ⟨K, hK, hmom⟩ := integral_trace_radialSum_pow_le
  obtain ⟨Kψ, hKψ, hψ⟩ := radialCoeff_bounds
  refine ⟨K, hK, ?_⟩
  intro d s hd θ ν T c₁ t hν hV hT h1 ht htc q hq
  have hd3 : 3 ≤ d := le_trans (by norm_num) hd
  have hdR : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hδ0 : 0 ≤ 2 / (d : ℝ) := by positivity
  have hδ : 2 / (d : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hdpos]
    linarith
  have h1δ : 0 < 1 - 2 / (d : ℝ) := by linarith
  have ht2 : 0 < t / 2 := by linarith
  -- the coefficient matrices `C_a = Φ_θ(e_a)` and the radial sum
  set C : Fin s → Mat d := fun a => angularDiagLift θ (Pi.single a 1) with hC_def
  have hCs : ∀ a, (C a).IsSymm := fun a => angularDiagLift_isSymm θ _
  have hsum : ∑ a, C a ^ 2 = angularProxy θ := rfl
  set F : (Fin s → Fin d → ℝ) → Mat d := fun v => ∑ a, radialCoeff d (v a ⬝ᵥ v a) • C a
    with hF_def
  have hFs : ∀ v, (F v).IsSymm := by
    intro v
    have hFv : F v = angularDiagLift θ (fun a => radialCoeff d (v a ⬝ᵥ v a)) :=
      (angularDiagLift_eq_sum θ _).symm
    rw [hFv]
    exact angularDiagLift_isSymm θ _
  -- a large lift on the gate forces a large radial sum
  have hbad : ∀ v : Fin s → Fin d → ℝ, (∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2) →
      ¬QFBound (angularDiagLift θ (fun c => 1 - (v c ⬝ᵥ v c)⁻¹)) t →
        ¬QFBound (F v) (t / 2) := by
    intro v hv hnot hF
    apply hnot
    rw [u15_lift_eq_radial hd θ v hv]
    refine ((hF.sub (h1.smul (2 / (d : ℝ)))).smul (1 - 2 / (d : ℝ))⁻¹).mono ?_
    rw [abs_of_nonneg hδ0, abs_of_pos (inv_pos.mpr h1δ), inv_mul_le_iff₀ h1δ]
    nlinarith [mul_le_mul_of_nonneg_right hδ ht.le]
  -- the radial sum is bounded and measurable
  have hFapply : ∀ v i j, F v i j = ∑ a, radialCoeff d (v a ⬝ᵥ v a) * C a i j := by
    intro v i j
    simp only [hF_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hmeasF : ∀ i j, Measurable fun v : Fin s → Fin d → ℝ => F v i j := by
    intro i j
    simp only [hFapply]
    exact Finset.measurable_sum _ fun a _ =>
      ((contDiff_radialCoeff d).continuous.comp
        ((continuous_apply a).dotProduct (continuous_apply a))).measurable.mul_const _
  set M : ℝ := ∑ i, ∑ j, Kψ * ∑ a, |C a i j| with hM_def
  have hterm0 : ∀ i j, 0 ≤ Kψ * ∑ a, |C a i j| := fun i j =>
    mul_nonneg hKψ.le (Finset.sum_nonneg fun a _ => abs_nonneg _)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm0 i j
  have hFb : ∀ v i j, |F v i j| ≤ M := by
    intro v i j
    rw [hFapply]
    calc |∑ a, radialCoeff d (v a ⬝ᵥ v a) * C a i j|
        ≤ ∑ a, |radialCoeff d (v a ⬝ᵥ v a) * C a i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, Kψ * |C a i j| := Finset.sum_le_sum fun a _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hψ d hd3 _).1 (abs_nonneg _)
      _ = Kψ * ∑ a, |C a i j| := by rw [Finset.mul_sum]
      _ ≤ ∑ j', Kψ * ∑ a, |C a i j'| :=
          Finset.single_le_sum (f := fun j' => Kψ * ∑ a, |C a i j'|)
            (fun j' _ => hterm0 i j') (Finset.mem_univ j)
      _ ≤ M := Finset.single_le_sum (f := fun i' => ∑ j', Kψ * ∑ a, |C a i' j'|)
            (fun i' _ => Finset.sum_nonneg fun j' _ => hterm0 i' j') (Finset.mem_univ i)
  have hint : Integrable (fun v => (F v ^ (2 * q)).trace) (gaussianSample d s) := by
    refine integrable_bounded (B := (d : ℝ) * ((d : ℝ) * M + 1) ^ (2 * q)) ?_ ?_
    · simp only [Matrix.trace, Matrix.diag]
      exact Finset.measurable_sum _ (fun a _ =>
        measurable_matrix_power_entries F hmeasF (2 * q) a a)
    · intro v
      exact matrix_trace_abs_le (matrix_power_abs_le hM0 (hFb v) (2 * q))
  -- the moment bound and Markov's inequality
  have hmomF := hmom hd3 C hCs hν (hsum ▸ hV) (hsum ▸ hT) q hq
  have hpos : 0 ≤ᵐ[gaussianSample d s] fun v => (F v ^ (2 * q)).trace / (t / 2) ^ (2 * q) :=
    Filter.Eventually.of_forall fun v =>
      div_nonneg (trace_pow_two_mul_nonneg (hFs v) q) (pow_nonneg ht2.le _)
  calc gaussianSample d s {v | (∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2) ∧
        ¬QFBound (angularDiagLift θ (fun c => 1 - (v c ⬝ᵥ v c)⁻¹)) t}
      ≤ ENNReal.ofReal (∫ v, (F v ^ (2 * q)).trace / (t / 2) ^ (2 * q) ∂gaussianSample d s) :=
        (hint.div_const _).measure_le_integral hpos fun v hv => by
          rw [le_div_iff₀ (pow_pos ht2 _), one_mul]
          exact (pow_lt_trace_of_not_QFBound (hFs v) ht2.le (by omega) (hbad v hv.1 hv.2)).le
    _ = ENNReal.ofReal ((∫ v, (F v ^ (2 * q)).trace ∂gaussianSample d s) / (t / 2) ^ (2 * q)) := by
        rw [integral_div]
    _ ≤ ENNReal.ofReal ((K * q * ν / d) ^ (q - 1) * (K * T / d) / (t / 2) ^ (2 * q)) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmomF (pow_nonneg ht2.le _))

/-! ## Step 04 -/

end EllipsoidFitting.Graph.RemainingScaffold
