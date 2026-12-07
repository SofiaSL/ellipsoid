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

end EllipsoidFitting.Graph.CompressedLiftGram
