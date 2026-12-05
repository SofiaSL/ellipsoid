import graph.polynomial.vertical.schur_grid_projection
import proof.seed.tracefree_lift
import proof.polynomial.vertical.secondary.joint
import proof.polynomial.vertical.rsc.probability
import proof.polynomial.vertical.schur.kernel_step
import proof.polynomial.vertical.column.response
import proof.vertical.long_single_normal
import proof.vertical.long_single_defect_moment
import proof.polynomial.vertical.derivative
import graph.vertical.signed_normal_occupied_high_moment
import proof.polynomial.vertical.projected.hessian_energy
import proof.polynomial.vertical.deleted.measurement
import proof.polynomial.vertical.projected.split
import graph.vertical.used.boundary_words
import proof.polynomial.vertical.fresh.pin_transfer
import proof.polynomial.vertical.feedback
import proof.vertical.long_single_ward
import graph.vertical.universal_wrap_differential
import graph.vertical.occupied_receiver_transfer
import graph.vertical.source.boundary_derivatives
import graph.compressed.mp_inverse_identity
import graph.horizontal.mp_signed_graph_telescope
import proof.polynomial.vertical.double
import proof.polynomial.vertical.column.pin_modes
import proof.vertical.long_single_initial_root_moment
import proof.polynomial.vertical.propagated_constraints
import graph.polynomial.vertical.canonical_mask
import proof.vertical.fresh_split
import proof.polynomial.vertical.deleted.active_fourth
import proof.polynomial.vertical.deleted.two_blocks
import graph.weighted.offdiag_measurement_response
import graph.polynomial.horizontal.direct_replacement
import proof.polynomial.vertical.recurrent.raw
import graph.h2.row
import graph.overlap.rough_count
import proof.polynomial.vertical.derivative.leading
import proof.polynomial.vertical.leading
import proof.polynomial.vertical.scalar.endpoint

/-!
# Polynomial constraints

Transferring the conditional Haar event to the original Gaussian sample
-/

/-! ## `haar_transfer` -/

section

/-! # Transferring the conditional Haar event to the original Gaussian sample -/
open Matrix MeasureTheory
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.SchurRotation
open ProjectedIdentityRotation OriginalEstimatesProof
variable {d m : ℕ}

theorem qfBound_conjugate_iff (U : Rotation d) (A : Mat d) (r : ℝ) :
    QFBound (conjugate U A) r ↔ QFBound A r := by
  have f (V : Rotation d) (B : Mat d) (h : QFBound B r) : QFBound (conjugate V B) r := by
    refine ⟨?_,?_⟩
    · change (conjugate V B)ᵀ=conjugate V B
      rw [conjugate_transpose,h.1.eq]
    · intro x
      obtain ⟨z,hz⟩ := (pointRotationMeasurableEquiv V).surjective x
      change rotatePoint V z=x at hz
      rw [←hz,conjugate_mulVec_rotatePoint,rotatePoint_dotProduct,rotatePoint_dotProduct]
      exact h.2 z
  refine ⟨fun h=>?_,f U A⟩
  have hh := f U⁻¹ _ h
  rw [conjugate_comp,inv_mul_cancel] at hh
  simpa [conjugate] using hh

private theorem measurable_qf_proj (X : Mat d) (R : ℝ) : MeasurableSet {v : Fin m→ Fin d→ℝ | QFBound (projPerp v X) R} := by
  apply RemainingScaffold.measurableSet_qfBound
  intro i j
  simp only [projPerp_apply, Matrix.sub_apply, projS_apply, liftMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, constraintMap_apply, Matrix.mulVec, dotProduct]
  apply Measurable.fun_sub measurable_const
  apply Finset.measurable_fun_sum
  intro k _
  apply Measurable.fun_mul _ (by fun_prop)
  apply Finset.measurable_fun_sum
  intro l _
  apply (measurable_gramMatrix_inv_entry d m k l).fun_mul
  fun_prop

theorem original_subsets_failure_of_rotated {R : ℝ} {e : ENNReal}
    (hrot : ∀v : Fin m→ Fin d→ℝ, IsUnit (gramMatrix v).det → QFBound (projPerp v (1:Mat d)) 64 →
      haarRotation d {U | ¬∀S : Finset (Fin d),QFBound (projPerp v (conjugate U (subsetProjection S))) R} ≤ e) :
    gaussianSample d m {v | IsUnit (gramMatrix v).det ∧ QFBound (projPerp v (1:Mat d)) 64 ∧
      ¬∀S : Finset (Fin d),QFBound (projPerp v (subsetProjection S)) R} ≤ e := by
  let Ω := Fin m→ Fin d→ℝ
  let η := haarRotation d
  let μ := gaussianSample d m
  let B : Set Ω := {v | IsUnit (gramMatrix v).det ∧ QFBound (projPerp v (1:Mat d)) 64 ∧
    ¬∀S : Finset (Fin d),QFBound (projPerp v (subsetProjection S)) R}
  have hG : MeasurableSet {v : Ω | IsUnit (gramMatrix v).det} := by
    simp only [isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun (continuous_gramMatrix d m).matrix_det.measurable measurable_const).compl
  have hB : MeasurableSet B := by
    simp only [B, Set.ofPred_and]
    apply hG.inter
    apply (measurable_qf_proj 1 64).inter
    rw [← Set.compl_ofPred]
    apply MeasurableSet.compl
    change MeasurableSet {v : Fin m→ Fin d→ℝ | ∀S : Finset (Fin d),QFBound (projPerp v (subsetProjection S)) R}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun S=>measurable_qf_proj (m:=m) (subsetProjection S) R)
  let act (p : Ω × Rotation d) := rotateSample p.2⁻¹ p.1
  have hm : Measurable act := by
    apply Continuous.measurable
    change Continuous (fun p : (Fin m→ Fin d→ℝ) × Rotation d=>rotateSample p.2⁻¹ p.1)
    apply continuous_pi;intro r;apply continuous_pi;intro i
    change Continuous (fun p : (Fin m→ Fin d→ℝ) × Rotation d => ∑j,((p.2⁻¹:Rotation d):Mat d) i j*p.1 r j)
    apply continuous_finsetSum _
    intro j _
    have hu : Continuous (fun p : (Fin m→ Fin d→ℝ) × Rotation d=>((p.2⁻¹:Rotation d):Mat d)) := continuous_subtype_val.comp continuous_snd.inv
    exact ((continuous_apply_apply i j).comp hu).mul ((continuous_apply j).comp ((continuous_apply r).comp continuous_fst))
  let D := act ⁻¹' B
  have hD : MeasurableSet D := hm hB
  have hprod : μ.prod η D=μ B := by
    rw [Measure.prod_apply_symm hD]
    have hh (U : Rotation d) : μ ((fun x=>(x,U)) ⁻¹' D)=μ B :=
      (gaussianSample_measurePreserving_rotate U⁻¹).measure_preimage hB.nullMeasurableSet
    change (∫⁻U : Rotation d, μ ((fun x=>(x,U)) ⁻¹' D) ∂η)=μ B
    simp_rw [hh]
    simp [η]
  change μ B≤ e
  rw [←hprod,Measure.prod_apply hD]
  suffices hle : ∀v : Ω,η (Prod.mk v ⁻¹' D)≤ e by
    exact (lintegral_mono hle).trans_eq (by simp [μ])
  intro v
  have hgate (U : Rotation d) (h : (v,U)∈D) :
      IsUnit (gramMatrix v).det ∧ QFBound (projPerp v (1:Mat d)) 64 ∧
        ¬∀S : Finset (Fin d),QFBound (projPerp v (conjugate U (subsetProjection S))) R := by
    change IsUnit (gramMatrix (rotateSample U⁻¹ v)).det ∧ QFBound (projPerp (rotateSample U⁻¹ v) 1) 64 ∧
      ¬∀S : Finset (Fin d),QFBound (projPerp (rotateSample U⁻¹ v) (subsetProjection S)) R at h
    rw [gramMatrix_rotate,projectedIdentity_rotate,qfBound_conjugate_iff] at h
    refine ⟨h.1,h.2.1,fun hc=>h.2.2 (fun S=>?_)⟩
    have he : conjugate U⁻¹ (conjugate U (subsetProjection S))=subsetProjection S := by
      rw [conjugate_comp,inv_mul_cancel];simp [conjugate]
    rw [←he,projPerp_rotate,qfBound_conjugate_iff]
    exact hc S
  by_cases hg : IsUnit (gramMatrix v).det ∧ QFBound (projPerp v (1:Mat d)) 64
  · exact (measure_mono (fun U hU=>(hgate U hU).2.2)).trans (hrot v hg.1 hg.2)
  · have h0 : Prod.mk v ⁻¹' D ⊆ ∅ := fun U hU=>False.elim (hg ⟨(hgate U hU).1,(hgate U hU).2.1⟩)
    exact (measure_mono (μ:=η) h0).trans (by simp)

end EllipsoidFitting.Graph.SchurRotation

end
