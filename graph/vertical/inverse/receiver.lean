import graph.vertical.angular.matrix_insertion
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import graph.offdiag.graph_terminal_decay

/-!
# Receiver

This module collects the following parts, each in its own section:

- `receiver_derivatives`
- `receiver_radial`
- `receiver_square`
- `receiver_transport`
-/

/-! ## `receiver_radial` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators Topology Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram
variable {d m : ℕ}

/-- Independent scaling of the actual sample rows. -/
def scaleSampleRows (v : Fin m → Fin d → ℝ) (a : Fin m → ℝ) : Fin m → Fin d → ℝ :=
  fun r i => a r*v r i

theorem offdiagFeature_scaleSampleRows (v : Fin m → Fin d → ℝ) (a : Fin m → ℝ)
    (r : Fin m) :
    offdiagFeature (scaleSampleRows v a) r=(a r)^2 • offdiagFeature v r := by
  ext i j
  by_cases hij : i=j
  · simp [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,hij]
  · simp only [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,
      ite_eq_right hij,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,scaleSampleRows]
    ring

theorem offdiagGram_scaleSampleRows (v : Fin m → Fin d → ℝ) (a : Fin m → ℝ) :
    offdiagGram (scaleSampleRows v a)=
      Matrix.diagonal (fun r=>(a r)^2)*offdiagGram v*Matrix.diagonal (fun r=>(a r)^2) := by
  ext r s
  simp only [offdiagGram,Matrix.of_apply,offdiagFeature_scaleSampleRows,
    Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [frobInner_smul_left,frobInner_comm,frobInner_smul_left,frobInner_comm]
  ring

/-- The true receiver of one coordinate in the literal initial prefix. -/
noncomputable def inverseCoordinateReceiver (v : Fin m → Fin d → ℝ) (r : Fin m) : Mat d :=
  ∑s : Fin m,(offdiagGram v)⁻¹ s r • offdiagFeature v s

theorem inverseCoordinateReceiver_eq_lift (v : Fin m → Fin d → ℝ) (r : Fin m) :
    inverseCoordinateReceiver v r=
      offdiagLift v ((offdiagGram v)⁻¹*ᵥPi.single r 1) := by
  simp only [inverseCoordinateReceiver,offdiagLift_eq_sum,Matrix.mulVec, dotProduct,
    Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Row scaling of the feature and inverse receiver cancels exactly. This
holds even with the total nonsingular-inverse convention at singular G. -/
theorem inverseCoordinateReceiver_scaleSampleRows
    (v : Fin m → Fin d → ℝ) (a : Fin m → ℝ) (ha : ∀s,a s≠0) (r : Fin m) :
    inverseCoordinateReceiver (scaleSampleRows v a) r=
      ((a r)^2)⁻¹ • inverseCoordinateReceiver v r := by
  have hi : (Matrix.diagonal (fun s=>(a s)^2))⁻¹=
      Matrix.diagonal (fun s=>((a s)^2)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      simp [ha i]
    · simp [hij]
  simp only [inverseCoordinateReceiver,offdiagGram_scaleSampleRows,Matrix.mul_inv_rev,
    hi,Matrix.diagonal_mul,Matrix.mul_diagonal,
    offdiagFeature_scaleSampleRows,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  field_simp [ha s,ha r]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `receiver_square` -/

section

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInsertion.GaussianIBP
variable {d m : ℕ}

/-- The actual response to one measurement coordinate. -/
noncomputable def sampleMatrixReceiver (v : Fin m → Fin d → ℝ)
    (B : Mat m) (r : Fin m) : Mat d :=
  offdiagLift v (B *ᵥ Pi.single r 1)

theorem sampleMatrixReceiver_eq_sum (v : Fin m → Fin d → ℝ)
    (B : Mat m) (r : Fin m) :
    sampleMatrixReceiver v B r =
      ∑ s, B s r • offdiagProjection d (vecMulVec (v s) (v s)) := by
  simp only [sampleMatrixReceiver,offdiagLift,LinearMap.comp_apply,liftMap_apply,
    Matrix.mulVec_single,op_smul_eq_smul,one_smul,Matrix.col,Matrix.transpose_apply,map_sum,map_smul]

theorem symmetric_square_quadratic (A : Mat d) (hA : A.IsSymm)
    (x : Fin d → ℝ) : x ⬝ᵥ ((A^2) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [pow_two,←Matrix.mulVec_mulVec,hA.dotProduct_mulVec_comm]

/-- Mixing an entire matrix frame costs the square of the mixing norm,
without a factor for the number of measurement rows. -/
theorem matrix_frame_mixing_energy (F : Fin m → Mat d) (B : Mat m)
    (hB : B.IsSymm) (x : Fin d → ℝ) :
    (∑ r, ((∑ s, B s r • F s) *ᵥ x) ⬝ᵥ ((∑ s, B s r • F s) *ᵥ x)) ≤
      ‖B‖^2 * ∑ s, (F s *ᵥ x) ⬝ᵥ (F s *ᵥ x) := by
  have he (r : Fin m) (i : Fin d) :
      ((∑ s, B s r • F s) *ᵥ x) i =
        (B *ᵥ fun s => (F s *ᵥ x) i) r := by
    simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    change (∑ s, B s r * (F s *ᵥ x) i) = ∑ s, B r s * (F s *ᵥ x) i
    apply Finset.sum_congr rfl
    intro s _
    rw [hB.apply s r]
  simp only [dotProduct,he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i : Fin d, ‖B‖^2 * ∑ s : Fin m, ((F s *ᵥ x) i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [dotProduct,pow_two] using
        dotProduct_mulVec_self_le_l2_opNorm B (fun s => (F s *ᵥ x) i)
    _ = _ := by rw [←Finset.mul_sum,Finset.sum_comm]; simp only [pow_two]

theorem sampleMatrixReceiver_square_qfBound (v : Fin m → Fin d → ℝ)
    (B : Mat m) (hB : B.IsSymm) {R : ℝ}
    (hF : QFBound (∑ s, (offdiagProjection d (vecMulVec (v s) (v s)))^2) R) :
    QFBound (∑ r, (sampleMatrixReceiver v B r)^2) (‖B‖^2 * R) := by
  have hr (r : Fin m) : (sampleMatrixReceiver v B r).IsSymm :=
    offdiagLift_isSymm v _
  have hf (s : Fin m) : (offdiagProjection d (vecMulVec (v s) (v s))).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [offdiagProjection_apply,SeedAlgebra.seedOffDiag,vecMulVec_apply]
    split_ifs <;> simp_all [mul_comm]
  have hsq (x : Fin d → ℝ) :
      x ⬝ᵥ ((∑ r, (sampleMatrixReceiver v B r)^2) *ᵥ x) =
        ∑ r, (sampleMatrixReceiver v B r *ᵥ x) ⬝ᵥ
          (sampleMatrixReceiver v B r *ᵥ x) := by
    simp only [Matrix.sum_mulVec,dotProduct_sum,symmetric_square_quadratic _ (hr _)]
  refine ⟨?_,fun x => ?_⟩
  · show (∑ r, (sampleMatrixReceiver v B r)^2)ᵀ = _
    simp only [Matrix.transpose_sum,Matrix.transpose_pow,fun r => (hr r).eq]
  · rw [hsq,abs_of_nonneg (Finset.sum_nonneg (fun r _ => by
      simpa using dotProduct_star_self_nonneg (sampleMatrixReceiver v B r *ᵥ x)))]
    simp_rw [sampleMatrixReceiver_eq_sum]
    apply (matrix_frame_mixing_energy _ B hB x).trans
    have hh := (le_abs_self _).trans (hF.2 x)
    simp only [Matrix.sum_mulVec,dotProduct_sum,symmetric_square_quadratic _ (hf _)] at hh
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg ‖B‖)).trans_eq (by ring)

noncomputable def offdiagRowTest (x : Fin d → ℝ) (i : Fin d) : Mat d :=
  offdiagProjection d (vecMulVec (Pi.single i 1) x)

theorem offdiagRowTest_apply (x : Fin d → ℝ) (i a b : Fin d) :
    offdiagRowTest x i a b = if a=i then (if a=b then 0 else x b) else 0 := by
  by_cases hai : a=i
  · subst a
    simp [offdiagRowTest,SeedAlgebra.seedOffDiag,vecMulVec_apply]
  · simp [offdiagRowTest,SeedAlgebra.seedOffDiag,vecMulVec_apply,hai]

theorem constraintMap_offdiagRowTest (v : Fin m → Fin d → ℝ)
    (x : Fin d → ℝ) (i : Fin d) (r : Fin m) :
    constraintMap v (offdiagRowTest x i) r = (offdiagFeature v r *ᵥ x) i := by
  simp only [constraintMap_apply,Matrix.mulVec,dotProduct,offdiagRowTest_apply,
    ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,vecMulVec_apply,
    Finset.mul_sum,ite_mul]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem offdiagRowTest_frob_le (x : Fin d → ℝ) (i : Fin d) :
    frobInner (offdiagRowTest x i) (offdiagRowTest x i) ≤ x ⬝ᵥ x := by
  simp only [frobInner_eq_sum,offdiagRowTest_apply,ite_mul,mul_ite,zero_mul,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,dotProduct]
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> nlinarith only [sq_nonneg (x j)]

/-- The original MP event alone bounds the physical feature square sum.
No row-norm or ordinary-covariance event is required. -/
theorem offdiagFeature_square_qfBound_of_mp_window (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    QFBound (∑ r, (offdiagFeature v r)^2) (4*(d : ℝ)) := by
  have hs (r : Fin m) : (offdiagFeature v r).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,vecMulVec_apply]
    split_ifs <;> simp_all [mul_comm]
  refine ⟨?_,fun x => ?_⟩
  · show (∑ r, (offdiagFeature v r)^2)ᵀ = _
    simp only [Matrix.transpose_sum,Matrix.transpose_pow,fun r => (hs r).eq]
  · simp only [Matrix.sum_mulVec,dotProduct_sum,symmetric_square_quadratic _ (hs _)]
    rw [abs_of_nonneg (Finset.sum_nonneg (fun r _ => by
      simpa using dotProduct_star_self_nonneg (offdiagFeature v r *ᵥ x)))]
    have hi (i : Fin d) : (∑ r, ((offdiagFeature v r *ᵥ x) i)^2) ≤ 4*(x ⬝ᵥ x) := by
      have hh := constraintMap_energy_le_frob_of_mp_window v hγ hγ1 hG
        (offdiagRowTest x i) (offdiagProjection_idempotent _)
      simp only [dotProduct,constraintMap_offdiagRowTest,←pow_two] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (offdiagRowTest_frob_le x i) (by norm_num))
    simp only [dotProduct,←pow_two]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : Fin d, 4*(x ⬝ᵥ x) := Finset.sum_le_sum (fun i _ => hi i)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];
                  simp only [dotProduct,←pow_two]; ring

/-- A linear-in-dimension square-sum bound for the genuine inverse
receivers, on precisely the original offdiagonal MP event. -/
theorem inverseCoordinateReceiver_square_qfBound_of_mp_window
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    QFBound (∑ r, (inverseCoordinateReceiver v r)^2) (40000*(d : ℝ)) := by
  simp_rw [inverseCoordinateReceiver_eq_lift]
  change QFBound (∑ r, (sampleMatrixReceiver v (offdiagGram v)⁻¹ r)^2) _
  have hb := MPInverse.norm_inverse_le_of_mp_window hγ hγ1 hG
  have hi : ((offdiagGram v)⁻¹).IsSymm := (offdiagGram_isSymm v).inv
  have hh := sampleMatrixReceiver_square_qfBound v (offdiagGram v)⁻¹ hi
    (offdiagFeature_square_qfBound_of_mp_window v hγ hγ1 hG)
  apply hh.mono
  have hs : ‖(offdiagGram v)⁻¹‖^2 ≤ 10000 := by nlinarith only [hb,norm_nonneg (offdiagGram v)⁻¹]
  nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 4*(d : ℝ) by positivity)]

/-- A signed coefficient bound controls the full matrix variance proxy;
the coefficient may depend on the same sample as the receiver. -/
theorem weighted_inverseCoordinateReceiver_square_qfBound
    (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) {γ J : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hJ : 0 ≤ J) (hw : ∀ r, |w r| ≤ J) :
    QFBound (∑ r, (w r • inverseCoordinateReceiver v r)^2)
      (40000*(d : ℝ)*J^2) := by
  have hs (r : Fin m) : (inverseCoordinateReceiver v r).IsSymm := by
    rw [inverseCoordinateReceiver_eq_lift]
    exact offdiagLift_isSymm v _
  have hb := inverseCoordinateReceiver_square_qfBound_of_mp_window v hγ hγ1 hG
  have hws (r : Fin m) : (w r • inverseCoordinateReceiver v r).IsSymm := (hs r).smul _
  refine ⟨?_,fun x => ?_⟩
  · show (∑ r, (w r • inverseCoordinateReceiver v r)^2)ᵀ = _
    simp only [Matrix.transpose_sum,Matrix.transpose_pow,fun r => (hws r).eq]
  · simp only [Matrix.sum_mulVec,dotProduct_sum,symmetric_square_quadratic _ (hws _)]
    rw [abs_of_nonneg (Finset.sum_nonneg (fun r _ => by
      simpa using dotProduct_star_self_nonneg ((w r • inverseCoordinateReceiver v r) *ᵥ x)))]
    have hpoint (r : Fin m) :
        ((w r • inverseCoordinateReceiver v r) *ᵥ x) ⬝ᵥ
          ((w r • inverseCoordinateReceiver v r) *ᵥ x) ≤
        J^2*((inverseCoordinateReceiver v r *ᵥ x) ⬝ᵥ
          (inverseCoordinateReceiver v r *ᵥ x)) := by
      simp only [Matrix.smul_mulVec,dotProduct_smul,smul_dotProduct,smul_eq_mul]
      have hh : (w r)^2 ≤ J^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hJ).mpr (hw r)
      have ht := mul_le_mul_of_nonneg_right hh (show 0 ≤
        (inverseCoordinateReceiver v r *ᵥ x) ⬝ᵥ (inverseCoordinateReceiver v r *ᵥ x) by
        simpa using dotProduct_star_self_nonneg (inverseCoordinateReceiver v r *ᵥ x))
      nlinarith only [ht]
    have ht := (le_abs_self _).trans (hb.2 x)
    simp only [Matrix.sum_mulVec,dotProduct_sum,symmetric_square_quadratic _ (hs _)] at ht
    calc
      _ ≤ ∑ r, J^2*((inverseCoordinateReceiver v r *ᵥ x) ⬝ᵥ
          (inverseCoordinateReceiver v r *ᵥ x)) := Finset.sum_le_sum (fun r _ => hpoint r)
      _ = J^2*∑ r, (inverseCoordinateReceiver v r *ᵥ x) ⬝ᵥ
          (inverseCoordinateReceiver v r *ᵥ x) := by rw [Finset.mul_sum]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg J)]

end EllipsoidFitting.Graph.CompressedLiftGram

end
