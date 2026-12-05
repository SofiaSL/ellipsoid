import graph.vertical.raw_evaluation
import graph.product_gaussian_polynomial_ibp
import linalg.psd
import random_matrix.gaussian

/-!
# Lifted inverse energy event

This module collects the following parts, each in its own section:

- `raw_symmetry`: Symmetry of raw Marchenko--Pastur corrections
- `lifted_inverse_transfer`: Deterministic inverse approximation after the actual constraint lift
- `lifted_inverse_energy_event`: An explicit Gaussian event for the actual lift amplification
-/

/-! ## `raw_symmetry` -/

section

/-!
# Symmetry of raw Marchenko--Pastur corrections

The outer leaves of a wrapped shape have equal incidences, so raw vertical
outputs are symmetric even when the framed input has no symmetry. The inverse
correction preserves symmetry because the lift is a sum of rank-one matrices.
These statements include singular Gram matrices and exceptional dimensions.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting

variable {d m : ℕ}

theorem liftMap_isSymm (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (liftMap v w).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [liftMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem projS_isSymm (v : Fin m → Fin d → ℝ) (X : Mat d) :
    (projS v X).IsSymm := by
  rw [projS_apply]
  exact liftMap_isSymm _ _

theorem calR_isSymm (v : Fin m → Fin d → ℝ) : (calR v).IsSymm :=
  liftMap_isSymm _ _

namespace Graph

namespace FramedShape

theorem matrix_isSymm {τ : FramedShape} (hτ : τ.BoundarySymmetric)
    (v : Fin m → Fin d → ℝ) : (τ.toShape.matrix v).IsSymm :=
  BipartiteShape.matrix_isSymm _ (τ.transposeIso hτ) v

theorem stem_leaf_matrix_isSymm (l : ℕ) (v : Fin m → Fin d → ℝ) :
    ((stem l leaf).toShape.matrix v).IsSymm :=
  matrix_isSymm (stem_boundarySymmetric l leaf_boundarySymmetric) v

end FramedShape

end Graph
end EllipsoidFitting

end

/-! ## `lifted_inverse_transfer` -/

section

/-! # Deterministic inverse approximation after the actual constraint lift

An entrywise error in the sample-space inverse is amplified by at most the
square of the total sample energy. This deliberately coarse polynomial loss
is sufficient for a logarithmic inverse cap: an inverse error of order d^-6
and total sample energy O(d²) give a lifted error of order d^-2.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalInverse

variable {d m : ℕ}

private theorem dot_self_nonneg (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

noncomputable def sampleSquaredNormSum (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ i, v i ⬝ᵥ v i

theorem sampleSquaredNormSum_nonneg (v : Fin m → Fin d → ℝ) :
    0 ≤ sampleSquaredNormSum v :=
  Finset.sum_nonneg (fun _ _ => dot_self_nonneg _)

private theorem rankOne_quadratic (a x : Fin d → ℝ) :
    x ⬝ᵥ (vecMulVec a a *ᵥ x)=(a ⬝ᵥ x)^2 := by
  rw [vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul,
    dotProduct_comm x a,sq]

/-- A single actual rank-one form has its exact Euclidean energy radius. -/
theorem rankOne_qfBound (a : Fin d → ℝ) : QFBound (vecMulVec a a) (a ⬝ᵥ a) := by
  refine ⟨Matrix.IsSymm.ext (fun i j => by simp [vecMulVec,mul_comm]),fun x => ?_⟩
  rw [rankOne_quadratic,abs_of_nonneg (sq_nonneg _)]
  simpa only [dotProduct,pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) a x

/-- Every lift has an explicit weighted sample-energy bound. -/
theorem liftMap_qfBound (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    QFBound (liftMap v w) (∑ i,|w i| *(v i ⬝ᵥ v i)) :=
  QFBound.sum Finset.univ (fun i _ => (rankOne_qfBound (v i)).smul (w i))

theorem liftMap_qfBound_of_abs_le (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ)
    {B : ℝ} (hw : ∀ i,|w i|≤ B) :
    QFBound (liftMap v w) (B*sampleSquaredNormSum v) := by
  apply (liftMap_qfBound v w).mono
  calc
    _ ≤ ∑ i,B*(v i ⬝ᵥ v i) := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_right (hw i) (dot_self_nonneg _))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Control an inverse error only after both the actual constraint map and
its actual lift have been applied. No invertibility or probabilistic premise
is needed for this finite deterministic transfer. -/
theorem lifted_matrix_error_qfBound (v : Fin m → Fin d → ℝ) {H : Mat d}
    {R η : ℝ} (hH : QFBound H R) (_hR : 0 ≤ R) (hη : 0 ≤ η)
    (E : Mat m) (hE : ∀ i j,|E i j|≤η) :
    QFBound (liftMap v (E *ᵥ constraintMap v H))
      (η*R*(sampleSquaredNormSum v)^2) := by
  have hw (i : Fin m) : |(E *ᵥ constraintMap v H) i|≤η*R*sampleSquaredNormSum v := by
    change |∑ j,E i j*constraintMap v H j|≤_
    calc
      _ ≤ ∑ j,|E i j*constraintMap v H j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j,|E i j| *|constraintMap v H j| := by simp only [abs_mul]
      _ ≤ ∑ j,η*(R*(v j ⬝ᵥ v j)) := Finset.sum_le_sum (fun j _ =>
        mul_le_mul (hE i j) (hH.2 (v j)) (abs_nonneg _) hη)
      _ = _ := by simp only [← Finset.mul_sum,sampleSquaredNormSum];ring
  convert liftMap_qfBound_of_abs_le v (E *ᵥ constraintMap v H) hw using 1
  ring

/-- Each matrix entry is bounded by its true Euclidean operator norm. -/
theorem abs_entry_le_l2_opNorm (E : Mat m) (i j : Fin m) : |E i j|≤‖E‖ := by
  let z : EuclideanSpace ℝ (Fin m) := PiLp.single 2 j (1 : ℝ)
  have hM := E.l2_opNorm_mulVec z
  have hc := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin m) ℝ).symm (E *ᵥ z)) i
  have hz : ‖z‖=1 := by simp [z]
  have heq : ((EuclideanSpace.equiv (Fin m) ℝ).symm (E *ᵥ z)) i=E i j := by
    change (E *ᵥ Pi.single j (1 : ℝ)) i=E i j
    rw [Matrix.mulVec_single_one]
    rfl
  calc
    _ = ‖((EuclideanSpace.equiv (Fin m) ℝ).symm (E *ᵥ z)) i‖ := by rw [heq,Real.norm_eq_abs]
    _ ≤ _ := hc
    _ ≤ ‖E‖ := hM.trans_eq (by rw [hz,mul_one])

end EllipsoidFitting.Graph.VerticalInverse

end

/-! ## `lifted_inverse_energy_event` -/

section

/-! # An explicit Gaussian event for the actual lift amplification

Only the first moment of the total sample energy is needed. A coarse fourth
power dimension threshold leaves ample polynomial room in a logarithmic MP
inverse approximation and has failure at most one eighth of d^-2.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical NNReal ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalInverse

variable {d m : ℕ}

theorem sampleSquaredNormSum_isPolyFn :
    IsPolyFn (sampleSquaredNormSum : (Fin m → Fin d → ℝ) → ℝ) := by
  unfold sampleSquaredNormSum dotProduct
  exact IsPolyFn.sum Finset.univ (fun i _ => IsPolyFn.sum Finset.univ
    (fun j _ => (IsPolyFn.coord i j).mul (IsPolyFn.coord i j)))

/-- A single actual sample coordinate has variance 1/d. -/
theorem integral_sample_coordinate_sq (i : Fin m) (j : Fin d) :
    (∫ v : Fin m → Fin d → ℝ,v i j^2 ∂gaussianSample d m)=1/(d : ℝ) := by
  rw [← gaussianSample_eq_map_curry,integral_map_equiv]
  change (∫ v : Fin m × Fin d → ℝ,v (i,j)^2
    ∂Measure.pi (fun _ => gaussianReal 0 (d : ℝ≥0)⁻¹))=1/(d : ℝ)
  calc
    _ = ∫ x : ℝ,x^2 ∂gaussianReal 0 (d : ℝ≥0)⁻¹ :=
      integral_comp_eval (X := fun _ : Fin m × Fin d => ℝ)
        (μ := fun _ => gaussianReal 0 (d : ℝ≥0)⁻¹) (i := (i,j)) (f := fun x : ℝ => x^2)
        (gaussian_pow_integrable (d : ℝ≥0)⁻¹ 2).aestronglyMeasurable
    _ = _ := by rw [gaussian_moment_two];simp only [NNReal.coe_inv,NNReal.coe_natCast,one_div]

/-- The actual total squared sample norm has expectation exactly m. -/
theorem integral_sampleSquaredNormSum (hd : 0 < d) :
    (∫ v : Fin m → Fin d → ℝ,sampleSquaredNormSum v ∂gaussianSample d m)=(m : ℝ) := by
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  have hc (i : Fin m) (j : Fin d) : Integrable (fun v : Fin m → Fin d → ℝ => v i j^2)
      (gaussianSample d m) := ((IsPolyFn.coord i j).pow 2).integrable
  have hr (i : Fin m) : Integrable (fun v : Fin m → Fin d → ℝ => ∑ j,v i j^2)
      (gaussianSample d m) := integrable_finsetSum _ (fun j _ => hc i j)
  calc
    _ = ∫ v : Fin m → Fin d → ℝ,∑ i,∑ j,v i j^2 ∂gaussianSample d m := by
      congr 1
      funext v
      simp only [sampleSquaredNormSum,dotProduct,pow_two]
    _ = ∑ i,∫ v : Fin m → Fin d → ℝ,∑ j,v i j^2 ∂gaussianSample d m :=
      integral_finsetSum _ (fun i _ => hr i)
    _ = ∑ i,∑ j,∫ v : Fin m → Fin d → ℝ,v i j^2 ∂gaussianSample d m := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _ => hc i j)
    _ = _ := by simp only [integral_sample_coordinate_sq,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul];field_simp [hd0]

/-- Markov's inequality on the genuine sample energy, with no quantile or
unproved random-matrix estimate as an input. -/
theorem sampleSquaredNormSum_tail_le (hd : 0 < d) {T : ℝ} (hT : 0 < T) :
    gaussianSample d m {v | T< sampleSquaredNormSum v}≤ ENNReal.ofReal ((m : ℝ)/T) := by
  have hint := (sampleSquaredNormSum_isPolyFn (d := d) (m := m)).integrable.div_const T
  have hpos : 0 ≤ᵐ[gaussianSample d m] (fun v => sampleSquaredNormSum v/T) :=
    Filter.Eventually.of_forall (fun v => div_nonneg (sampleSquaredNormSum_nonneg v) hT.le)
  calc
    _ ≤ ENNReal.ofReal (∫ v : Fin m → Fin d → ℝ,sampleSquaredNormSum v/T ∂gaussianSample d m) :=
      hint.measure_le_integral hpos (fun v hv => (le_div_iff₀ hT).mpr (by simpa using hv.le))
    _ = _ := by rw [integral_div,integral_sampleSquaredNormSum hd]

/-- The deliberately coarse event already spends only an eighth of the
available inverse-square failure probability. -/
theorem sampleSquaredNormSum_tail_four_dimension_four (hd : 0 < d)
    (hm : (m : ℝ)≤(d : ℝ)^2/2) :
    gaussianSample d m {v | 4*(d : ℝ)^4< sampleSquaredNormSum v}≤
      ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  have hd0 : (d : ℝ)≠0 := hdR.ne'
  apply (sampleSquaredNormSum_tail_le hd (by positivity : 0<4*(d : ℝ)^4)).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((d : ℝ)^2/2)/(4*(d : ℝ)^4) := div_le_div_of_nonneg_right hm (by positivity)
    _ = _ := by field_simp [hd0]; ring

end EllipsoidFitting.Graph.VerticalInverse

end
