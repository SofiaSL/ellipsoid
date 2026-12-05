import proof.ridge.projection
import graph.coarse.completion
import graph.projected.identity
import random_matrix.trace_method

/-!
# Measurability, orthogonal covariance, bounded trace cap, and transfer to the exact projection.

Supporting estimates for the completed dual-side operator-gap proof.
-/

open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse OriginalEstimatesProof

variable {d m : ℕ}

theorem ridgeTrace_le_dimension (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam) :
    ridgeTrace v lam≤(d : ℝ) := by
  have hh:=ridge_residual_variational_le v (1 : Mat d) (ridgeCoefficients v lam) 0 hlam.le
    (ridgeResidual_constraint v hlam)
  simpa only [map_zero,sub_zero,dotProduct_zero,mul_zero,add_zero,frobInner_one_one,
    frobInner_one_left,ridgeTrace,ridgeResidual,Matrix.trace_one,Fintype.card_fin] using hh

theorem ridgeResidual_frob_le_trace (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam) :
    frobInner (ridgeResidual v lam) (ridgeResidual v lam)≤ ridgeTrace v lam := by
  have hh:=ridgeTrace_objective_identity v hlam
  have hp : 0≤ lam*(ridgeCoefficients v lam ⬝ᵥ ridgeCoefficients v lam) :=
    mul_nonneg hlam.le (Finset.sum_nonneg (fun _ _=>mul_self_nonneg _))
  linarith only [hh,hp]

theorem cappedRidgeResidual_scale_bounds (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hlam : 0< lam) : 0≤8192/(8192+ridgeTrace v lam) ∧
      8192/(8192+ridgeTrace v lam)≤(1 : ℝ) := by
  have hJ:=ridgeTrace_nonneg v hlam
  have hd : (0 : ℝ)<8192+ridgeTrace v lam := by linarith only [hJ]
  exact ⟨div_nonneg (by norm_num) hd.le,(div_le_one hd).mpr (by linarith only [hJ])⟩

theorem cappedRidgeResidual_trace_bounds (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hlam : 0< lam) : 0≤(cappedRidgeResidual v lam).trace ∧
      (cappedRidgeResidual v lam).trace≤8192 := by
  have hJ:=ridgeTrace_nonneg v hlam
  have hd : (0 : ℝ)<8192+ridgeTrace v lam := by linarith only [hJ]
  rw [cappedRidgeResidual,Matrix.trace_smul,smul_eq_mul]
  change 0≤(8192/(8192+ridgeTrace v lam))*ridgeTrace v lam ∧
    (8192/(8192+ridgeTrace v lam))*ridgeTrace v lam≤8192
  refine ⟨mul_nonneg (div_nonneg (by norm_num) hd.le) hJ,?_⟩
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  nlinarith only [hJ]

theorem cappedRidgeResidual_frob_le (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hlam : 0< lam) :
    frobInner (cappedRidgeResidual v lam) (cappedRidgeResidual v lam)≤8192 := by
  let a : ℝ:=8192/(8192+ridgeTrace v lam)
  have ha:=cappedRidgeResidual_scale_bounds v hlam
  have hJ:=ridgeTrace_nonneg v hlam
  have he:=ridgeResidual_frob_le_trace v hlam
  have ht:=(cappedRidgeResidual_trace_bounds v hlam).2
  rw [cappedRidgeResidual,Matrix.trace_smul,smul_eq_mul] at ht
  change a*ridgeTrace v lam≤8192 at ht
  have ha2 : a^2≤ a := by change 0≤ a ∧ a≤1 at ha;nlinarith only [ha.1,ha.2]
  have hfr : frobInner (cappedRidgeResidual v lam) (cappedRidgeResidual v lam)=
      a^2*frobInner (ridgeResidual v lam) (ridgeResidual v lam) := by
    rw [cappedRidgeResidual,frobInner_smul_left,frobInner_comm,frobInner_smul_left,
      frobInner_comm]
    ring
  rw [hfr]
  exact ((mul_le_mul_of_nonneg_left he (sq_nonneg a)).trans
    (mul_le_mul_of_nonneg_right ha2 hJ)).trans ht

theorem cappedRidgeResidual_isSymm (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    (cappedRidgeResidual v lam).IsSymm :=
  (ridgeResidual_isSymm v lam).smul _

theorem continuous_ridgeGram (lam : ℝ) :
    Continuous (fun v : Fin m → Fin d → ℝ=>ridgeGram v lam) :=
  (continuous_gramMatrix d m).add continuous_const

theorem measurable_ridgeGram_inverse_entry (lam : ℝ) (i j : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ=>(ridgeGram v lam)⁻¹ i j) := by
  have hc:=continuous_ridgeGram (d:=d) (m:=m) lam
  simpa only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul] using
    hc.matrix_det.measurable.fun_inv.fun_mul
      (hc.matrix_adjugate.measurable.eval_matrix (i:=i) (j:=j))

theorem measurable_ridgeCoefficients_entry (lam : ℝ) (i : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ=>ridgeCoefficients v lam i) := by
  simp only [ridgeCoefficients,Matrix.mulVec,dotProduct]
  apply Finset.measurable_fun_sum
  intro j _
  have hn : Measurable (fun v : Fin m → Fin d → ℝ=>sampleNormVector v j) := by
    simpa only [sampleNormVector_eq_constraint_one] using
      (measurable_constraintMap_entry (d:=d) (m:=m) (1 : Mat d) j)
  exact (measurable_ridgeGram_inverse_entry lam i j).fun_mul hn

theorem measurable_ridgeResidual_entry (lam : ℝ) (a b : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ=>ridgeResidual v lam a b) := by
  change Measurable (fun v : Fin m → Fin d → ℝ=>(1 : Mat d) a b-
    liftMap v (ridgeCoefficients v lam) a b)
  exact measurable_const.fun_sub (measurable_liftMap_entry
    (fun v=>ridgeCoefficients v lam) (fun i=>measurable_ridgeCoefficients_entry lam i) a b)

theorem measurable_ridgeTrace (lam : ℝ) :
    Measurable (fun v : Fin m → Fin d → ℝ=>ridgeTrace v lam) := by
  change Measurable (fun v : Fin m → Fin d → ℝ=>∑a : Fin d,ridgeResidual v lam a a)
  exact Finset.measurable_fun_sum _ (fun a _=>measurable_ridgeResidual_entry lam a a)

theorem measurable_cappedRidgeResidual_entry (lam : ℝ) (a b : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ=>cappedRidgeResidual v lam a b) := by
  simp only [cappedRidgeResidual,Matrix.smul_apply,smul_eq_mul]
  exact (measurable_const.fun_div (measurable_const.fun_add (measurable_ridgeTrace lam))).fun_mul
    (measurable_ridgeResidual_entry lam a b)

@[simp] theorem ridgeDeleteRow_update (v : Fin m → Fin d → ℝ) (i : Fin m)
    (x : Fin d → ℝ) : ridgeDeleteRow (Function.update v i x) i=ridgeDeleteRow v i := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [ridgeDeleteRow]
  · simp [ridgeDeleteRow,hj]

theorem sampleNormVector_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) :
    sampleNormVector (rotateSample U v)=sampleNormVector v := by
  rw [sampleNormVector_eq_constraint_one,sampleNormVector_eq_constraint_one]
  simpa only [conjugate_one] using constraintMap_rotate U v (1 : Mat d)

theorem ridgeGram_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    ridgeGram (rotateSample U v) lam=ridgeGram v lam := by
  simp only [ridgeGram,gramMatrix_rotate]

theorem ridgeCoefficients_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    ridgeCoefficients (rotateSample U v) lam=ridgeCoefficients v lam := by
  simp only [ridgeCoefficients,ridgeGram_rotate,sampleNormVector_rotate]

theorem ridgeResidual_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    ridgeResidual (rotateSample U v) lam=conjugate U (ridgeResidual v lam) := by
  simp only [ridgeResidual,ridgeCoefficients_rotate,liftMap_rotate,
    conjugate_sub,conjugate_one]

theorem ridgeTrace_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    ridgeTrace (rotateSample U v) lam=ridgeTrace v lam := by
  simp only [ridgeTrace,ridgeResidual_rotate,trace_conjugate]

theorem cappedRidgeResidual_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    cappedRidgeResidual (rotateSample U v) lam=conjugate U (cappedRidgeResidual v lam) := by
  simp only [cappedRidgeResidual,ridgeTrace_rotate,ridgeResidual_rotate,conjugate_smul]

theorem ridgeMap_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (lam : ℝ) (Z : Mat d) :
    ridgeMap (rotateSample U v) lam (conjugate U Z)=conjugate U (ridgeMap v lam Z) := by
  simp only [ridgeMap_apply,ridgeGram_rotate,constraintMap_rotate,liftMap_rotate,conjugate_sub]

theorem cappedRidgeResidual_entry_abs_le (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hlam : 0< lam) (a b : Fin d) : |cappedRidgeResidual v lam a b|≤128 := by
  have hh:=(entry_square_le_frobInner (cappedRidgeResidual v lam) a b).trans
    (cappedRidgeResidual_frob_le v hlam)
  have ha:=abs_nonneg (cappedRidgeResidual v lam a b)
  have hs:=sq_abs (cappedRidgeResidual v lam a b)
  nlinarith only [hh,ha,hs]

end EllipsoidFitting.Graph.RemainingScaffold

open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
