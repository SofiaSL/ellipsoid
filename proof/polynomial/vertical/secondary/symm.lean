import proof.polynomial.vertical.secondary.polynomial

/-!
# Symm

Frobenius contraction of the symmetric part of a framed family
-/

/-! ## `symm` -/

section

/-! # Frobenius contraction of the symmetric part of a framed family -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
variable {d m : ℕ}

noncomputable def matrixSymmetricPart : Mat d →ₗ[ℝ] Mat d where
  toFun A := (1/2:ℝ) • (A + Aᵀ)
  map_add' A B := by ext i j; simp [Matrix.transpose_apply]; ring
  map_smul' a A := by ext i j; simp [Matrix.transpose_apply]; ring

theorem symmetricPart_frob_le (A : Mat d) :
    frobInner (matrixSymmetricPart A) (matrixSymmetricPart A) ≤ frobInner A A := by
  have h : ∑ i, ∑ j, A j i * A j i = ∑ i, ∑ j, A i j * A i j := Finset.sum_comm
  simp only [matrixSymmetricPart,LinearMap.coe_mk,AddHom.coe_mk,frobInner_eq_sum,Matrix.smul_apply,
    Matrix.add_apply,Matrix.transpose_apply,smul_eq_mul]
  calc
    _ ≤ (1/2:ℝ)*(∑i,∑j,A i j*A i j)+(1/2:ℝ)*(∑i,∑j,A j i*A j i) := by
      simp only [Finset.mul_sum,←Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by nlinarith only [sq_nonneg (A i j-A j i)]
    _ = _ := by rw [h];ring

theorem symmetricPart_poly (X : (Fin m→ Fin d→ℝ)→ Mat d)
    (hp : ∀i j, IsPolyFn (fun v=>X v i j)) (i j : Fin d) :
    IsPolyFn (fun v=> matrixSymmetricPart (X v) i j) :=
  ((hp i j).add (hp j i)).smul _

theorem symmetricPart_integral_le (X : (Fin m→ Fin d→ℝ)→ Mat d)
    (hp : ∀i j, IsPolyFn (fun v=>X v i j)) :
    (∫v,frobInner (matrixSymmetricPart (X v)) (matrixSymmetricPart (X v)) ∂gaussianSample d m) ≤
      ∫v,frobInner (X v) (X v) ∂gaussianSample d m :=
  integral_mono_of_nonneg (.of_forall fun _=>frobInner_self_nonneg _) (integrable_frob hp)
    (.of_forall fun v=>symmetricPart_frob_le (X v))

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

end
