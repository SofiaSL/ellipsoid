import graph.offdiag.schur.original.root_receiver_alphabet
import Mathlib.Data.Fintype.BigOperators
import graph.vertical.inverse.receiver
import graph.radial.gaussian
import graph.polynomial.matrix_norm_moments

/-!
# Split coefficient measurable

This module collects the following parts, each in its own section:

- `root_binary_decoupling`
- `split_coefficient`
- `split_coefficient_measurable`
-/

/-! ## `root_binary_decoupling` -/

section

open Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RadialRowDecoupling
open ProperRecursion VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening
variable {d m n : ℕ}

/-- The literal source labels use only the false class and the root uses
the true class. Freshness follows from these two simultaneous conditions. -/
noncomputable def splitFreshSampleWeight (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑S : Fin τ.squares ↪ Fin m,
    if b r=true ∧ ∀i,b (S i)=false then
      ∑C : Fin (τ.interior+2) ↪ Fin d,sourceColumnScalar τ v r S C else 0

end EllipsoidFitting.Graph.RadialRowDecoupling

end

/-! ## `split_coefficient` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RadialRowDecoupling
open ProperRecursion VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening
  MPInsertion.GaussianIBP CompressedLiftGram RadialGaussianStein
variable {d m : ℕ}

/-- All original Hermite factors use the passive source labels, so changing
any number of active rows leaves this literal source labeling unchanged. -/
theorem source_labelingWeight_scale_passive_labels (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m → ℝ)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (hS : ∀i,a (S i)=1) :
    τ.toShape.labelingWeight (scaleSampleRows v a) S C=τ.toShape.labelingWeight v S C := by
  unfold BipartiteShape.labelingWeight
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  have he : scaleSampleRows v a (S i) (C j)=v (S i) (C j) := by
    simp only [scaleSampleRows,hS i,one_mul]
  exact congrArg (fun x=>(sampleHermite d (τ.toShape.index i j)).eval x) he

theorem sourceColumnScalar_scale_passive_labels (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m → ℝ) (r : Fin m)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (hS : ∀i,a (S i)=1) :
    sourceColumnScalar τ (scaleSampleRows v a) r S C=
      (a r)^2*sourceColumnScalar τ v r S C := by
  unfold sourceColumnScalar
  rw [source_labelingWeight_scale_passive_labels τ v a S C hS]
  simp only [scaleSampleRows]
  ring

theorem splitFreshSampleWeight_eq_zero_of_passive (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) (hr : b r=false) :
    splitFreshSampleWeight τ v b r=0 := by
  simp [splitFreshSampleWeight,hr]

/-- The complete split source is homogeneous of degree two in its active
root and degree zero in every other active row, jointly. -/
theorem splitFreshSampleWeight_scale_active_rows (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (a : Fin m → ℝ)
    (ha : ∀s,b s=false → a s=1) (r : Fin m) :
    splitFreshSampleWeight τ (scaleSampleRows v a) b r=
      (a r)^2*splitFreshSampleWeight τ v b r := by
  simp only [splitFreshSampleWeight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : b r=true ∧ ∀i,b (S i)=false
  · simp only [ite_eq_left hS,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun C _=>
      sourceColumnScalar_scale_passive_labels τ v a r S C (fun i=>ha (S i) (hS.2 i)))
  · simp only [ite_eq_right hS,mul_zero]

/-- Signed, degree-reweighted literal source coefficient paired with the
same-sample inverse receiver. -/
noncomputable def splitFreshInverseRootCoefficient (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) : Mat d :=
  (∑τ∈H.support,(H τ*(2 : ℝ)^(τ.squares+1))*splitFreshSampleWeight τ v b r) •
    inverseCoordinateReceiver v r

theorem splitFreshInverseRootCoefficient_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) :
    (splitFreshInverseRootCoefficient H v b r).IsSymm := by
  have hR : (inverseCoordinateReceiver v r).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [inverseCoordinateReceiver,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hij : i=j <;>
      simp [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,vecMulVec_apply,
        hij,eq_comm,mul_comm]
  exact hR.smul _

theorem splitFreshInverseRootCoefficient_eq_zero_of_passive (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) (hr : b r=false) :
    splitFreshInverseRootCoefficient H v b r=0 := by
  simp only [splitFreshInverseRootCoefficient,
    splitFreshSampleWeight_eq_zero_of_passive _ v b r hr,mul_zero,Finset.sum_const_zero,zero_smul]

/-- Every active coefficient is invariant under simultaneous nonzero
scalings of all active rows. The passive sample is held fixed. -/
theorem splitFreshInverseRootCoefficient_scale_active_rows (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (a : Fin m → ℝ)
    (ha : ∀s,a s≠0) (hpassive : ∀s,b s=false → a s=1) (r : Fin m) :
    splitFreshInverseRootCoefficient H (scaleSampleRows v a) b r=
      splitFreshInverseRootCoefficient H v b r := by
  unfold splitFreshInverseRootCoefficient
  simp only [splitFreshSampleWeight_scale_active_rows _ v b a hpassive,
    inverseCoordinateReceiver_scaleSampleRows v a ha r,smul_smul]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ _
  field_simp [ha r]

/-- Normalize exactly the active rows; the entire passive sample remains
available to the coefficient. The zero-radius convention is total. -/
noncomputable def activeUnitSample (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) :
    Fin m → Fin d → ℝ :=
  fun r=>if b r=true then (Real.sqrt (sqRadius (v r)))⁻¹ • v r else v r

theorem sqRadius_eq_zero_iff (x : Fin d → ℝ) : sqRadius x=0 ↔ x=0 := by
  rw [sqRadius_eq_dot,dotProduct_self_eq_zero]

/-- A nonzero simultaneous scaling realizes active normalization even at zero
rows: there the scale is one, and both the original and normalized row vanish. -/
theorem activeUnitSample_eq_nondegenerate_scaling (v : Fin m → Fin d → ℝ)
    (b : Fin m → Bool) :
    ∃a : Fin m → ℝ, (∀s,a s≠0) ∧ (∀s,b s=false → a s=1) ∧
      activeUnitSample v b=scaleSampleRows v a := by
  let a : Fin m → ℝ := fun s=>
    if b s=true ∧ Real.sqrt (sqRadius (v s))≠0 then (Real.sqrt (sqRadius (v s)))⁻¹ else 1
  refine ⟨a,?_,?_,?_⟩
  · intro s
    dsimp [a]
    split_ifs with hs
    · exact inv_ne_zero hs.2
    · norm_num
  · intro s hs
    simp [a,hs]
  · funext s i
    by_cases hb : b s=true
    · by_cases hs : Real.sqrt (sqRadius (v s))=0
      · have hq0 : sqRadius (v s)=0 := by
          have he := Real.sq_sqrt (show 0 ≤ sqRadius (v s) from
            Finset.sum_nonneg (fun j _=>sq_nonneg (v s j)))
          simpa only [hs,zero_pow (by decide : 2≠0),eq_comm] using he
        have hv0 : v s=0 := (sqRadius_eq_zero_iff _).mp hq0
        simp [activeUnitSample,scaleSampleRows,a,hb,hv0]
      · simp [activeUnitSample,scaleSampleRows,a,hb,hs]
    · simp [activeUnitSample,scaleSampleRows,a,hb]

/-- Global measurable factorization through all active directions and the
passive sample. No nonzero-row event or almost-everywhere qualification is needed. -/
theorem splitFreshInverseRootCoefficient_eq_activeUnitSample (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) :
    splitFreshInverseRootCoefficient H v b r=
      splitFreshInverseRootCoefficient H (activeUnitSample v b) b r := by
  obtain ⟨a,ha,hpassive,he⟩ := activeUnitSample_eq_nondegenerate_scaling v b
  rw [he,splitFreshInverseRootCoefficient_scale_active_rows H v b a ha hpassive r]

end EllipsoidFitting.Graph.RadialRowDecoupling

end

/-! ## `split_coefficient_measurable` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RadialRowDecoupling
open ProperRecursion VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening
  MPInsertion.GaussianIBP CompressedLiftGram RadialGaussianStein
variable {d m : ℕ}

theorem splitFreshSampleWeight_isPolyFn (τ : FramedShape)
    (b : Fin m → Bool) (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>splitFreshSampleWeight τ v b r) := by
  unfold splitFreshSampleWeight
  apply IsPolyFn.sum
  intro S _
  by_cases hS : b r=true ∧ ∀i,b (S i)=false
  · simp only [ite_eq_left hS]
    exact IsPolyFn.sum _ (fun C _=>sourceColumnScalar_isPolyFn τ r S C)
  · simp only [ite_eq_right hS]
    exact IsPolyFn.const 0

theorem continuous_split_offdiagGram :
    Continuous (offdiagGram : (Fin m → Fin d → ℝ) → Mat m) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [offdiagGram_apply]
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro c _
  split_ifs <;> fun_prop

/-- Measurability of the actual total inverse includes singular Gram matrices;
no spectral gate is needed for the coefficient's measurable factorization. -/
theorem measurable_split_offdiagGram_inv_entry (i j : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ=>(offdiagGram v)⁻¹ i j) := by
  have hc := continuous_split_offdiagGram (d:=d) (m:=m)
  simpa only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul] using
    hc.matrix_det.measurable.fun_inv.fun_mul
      (hc.matrix_adjugate.measurable.eval_matrix (i:=i) (j:=j))

theorem measurable_split_inverseCoordinateReceiver (r : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ=>inverseCoordinateReceiver v r) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [inverseCoordinateReceiver,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.measurable_sum
  intro s _
  apply (measurable_split_offdiagGram_inv_entry s r).mul
  have hF : Continuous (fun v : Fin m → Fin d → ℝ=>offdiagFeature v s i j) := by
    simp only [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,vecMulVec_apply]
    split_ifs <;> fun_prop
  exact hF.measurable

theorem measurable_splitFreshInverseRootCoefficient (H : FramedCombination)
    (b : Fin m → Bool) (r : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ=>splitFreshInverseRootCoefficient H v b r) := by
  have hscalar : Measurable (fun v : Fin m → Fin d → ℝ=>
      ∑τ∈H.support,(H τ*(2 : ℝ)^(τ.squares+1))*splitFreshSampleWeight τ v b r) := by
    apply Finset.measurable_sum
    intro τ _
    exact measurable_const.mul (splitFreshSampleWeight_isPolyFn τ b r).continuous.measurable
  exact hscalar.smul (measurable_split_inverseCoordinateReceiver r)

end EllipsoidFitting.Graph.RadialRowDecoupling

end
