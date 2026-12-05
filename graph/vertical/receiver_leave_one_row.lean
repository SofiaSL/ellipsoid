import graph.vertical.inverse.receiver
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInsertion.GaussianIBP MPInverse
variable {d m : ℕ}

/-- Frobenius coordinates, used only for the projection geometry. -/
noncomputable def frobeniusCoordinates (d : ℕ) :
    Mat d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d × Fin d) where
  toFun A := WithLp.toLp 2 (fun ij => A ij.1 ij.2)
  invFun x i j := x (i,j)
  left_inv A := rfl
  right_inv x := by apply (WithLp.ext_iff 2).mpr; rfl
  map_add' A B := rfl
  map_smul' c A := rfl

theorem frobeniusCoordinates_inner (A B : Mat d) :
    inner ℝ (frobeniusCoordinates d A) (frobeniusCoordinates d B) = frobInner A B := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,frobInner_eq_sum]
  change (∑ i, ∑ j, B i j * A i j) = ∑ i, ∑ j, A i j * B i j
  simp only [mul_comm]

theorem frobeniusCoordinates_norm_sq (A : Mat d) :
    ‖frobeniusCoordinates d A‖^2 = frobInner A A := by
  rw [←real_inner_self_eq_norm_sq, frobeniusCoordinates_inner]

/-- Frobenius energy controls the squared action on every physical vector. -/
theorem matrix_mulVec_energy_le_frob (A : Mat d) (z : Fin d → ℝ) :
    (A *ᵥ z) ⬝ᵥ (A *ᵥ z) ≤ frobInner A A * (z ⬝ᵥ z) := by
  simp only [dotProduct,Matrix.mulVec,←pow_two,frobInner_eq_sum]
  calc
    _ ≤ ∑ i, (∑ j, (A i j)^2)*(∑ j, (z j)^2) :=
      Finset.sum_le_sum (fun i _ =>
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) z)
    _ = _ := by rw [Finset.sum_mul]

end EllipsoidFitting.Graph.CompressedLiftGram
