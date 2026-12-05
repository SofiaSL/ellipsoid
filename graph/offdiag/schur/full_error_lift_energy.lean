import graph.offdiag.schur.projected_deficit_decomposition
import graph.h2.covariance
import graph.offdiag.gram.actual.mp_window
import graph.offdiag.schur.tracefree_lift_energy

/-!
# Full error lift energy

- `full_error_lift_energy`
-/

/-! ## `full_error_lift_energy` -/

section

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse
variable {d m : ℕ}

/-- Euclidean source energy under a genuine RECTANGULAR matrix. -/
theorem rectangular_mulVec_energy_le_l2_opNorm {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℝ) (w : Fin c → ℝ) :
    (A*ᵥw) ⬝ᵥ (A*ᵥw) ≤ ‖A‖^2*(w ⬝ᵥ w) := by
  let x : EuclideanSpace ℝ (Fin c):=(EuclideanSpace.equiv (Fin c) ℝ).symm w
  have hn := Matrix.l2_opNorm_mulVec A x
  change ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (A*ᵥw)‖ ≤
    ‖A‖*‖(EuclideanSpace.equiv (Fin c) ℝ).symm w‖ at hn
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hs
  change (∑i,((A*ᵥw) i)^2) ≤ ‖A‖^2*(∑i,(w i)^2) at hs
  simpa only [dotProduct,pow_two] using hs

/-- The actual sample-norm vector is the constant vector plus the
centered-square matrix applied to the constant coordinate vector. -/
theorem sampleNormVector_eq_one_add_centered_mulVec
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ) :
    sampleNormVector v = (1 : Fin m  →  ℝ)+
      centeredSquareCoordinates v *ᵥ (1 : Fin d  →  ℝ) := by
  have hdR : (d : ℝ)  ≠  0 := by exact_mod_cast hd
  have hc : (∑a : Fin d,1/(d : ℝ))=1 := by
    simp [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,hdR]
  ext i
  rw [sampleNormVector_eq_constraint_one,constraintMap_apply,Matrix.one_mulVec]
  change (∑a : Fin d,v i a*v i a)=
    1+∑a : Fin d,((v i a)^2-1/(d : ℝ))*1
  simp only [mul_one,Finset.sum_sub_distrib,hc]
  simp only [pow_two]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
