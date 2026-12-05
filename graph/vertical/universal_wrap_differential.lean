import graph.vertical.occupied_receiver_transfer
import graph.vertical.gram_column_number
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Universal wrap differential

This module collects the following parts, each in its own section:

- `constraint_column_bridge`
- `universal_wrap_differential`
-/

/-! ## `universal_wrap_differential` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy CompressedLiftGram WrapProductBridge WrapTelescope

variable {d m : ℕ}

noncomputable def rowOccupancyLinear (r : Fin m) : SamplePoly d m →ₗ[ℝ] SamplePoly d m :=
  (1/4 : ℝ) • rowNumberLinear r

theorem rowOccupancy_sourceLabel (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) (r : Fin m) :
    rowOccupancyLinear r (sourceLabelPolynomial τ s c)=
      if r∈Set.range s then sourceLabelPolynomial τ s c else 0 := by
  change (1/4 : ℝ) • rowNumberOperator r (sourceLabelPolynomial τ s c)=_
  rw [rowNumberOperator_sourceLabel_degreeFour r τ hτ]
  by_cases hr : r∈Set.range s <;> simp [hr,smul_smul]

noncomputable def plainRootRow (r : Fin m) (i j : Fin d) :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K:=MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*sourceConstraintRow r K
  map_add' K L:=by rw [map_add,mul_add]
  map_smul' c K:=by rw [map_smul,mul_smul_comm];rfl

noncomputable def offdiagConstraintPoly :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] PolyMat (Fin m × Fin d) d where
  toFun K:=fun i j=>if i=j then 0 else ∑r : Fin m,plainRootRow r i j K
  map_add' K L:=by
    apply Matrix.ext
    intro i j
    change (if i=j then 0 else ∑r : Fin m,plainRootRow r i j (K+L))=
      (if i=j then 0 else ∑r : Fin m,plainRootRow r i j K)+
        (if i=j then 0 else ∑r : Fin m,plainRootRow r i j L)
    by_cases hij : i=j <;> simp [hij,map_add,Finset.sum_add_distrib]
  map_smul' c K:=by
    apply Matrix.ext
    intro i j
    change (if i=j then 0 else ∑r : Fin m,plainRootRow r i j (c • K))=
      c • (if i=j then 0 else ∑r : Fin m,plainRootRow r i j K)
    by_cases hij : i=j <;> simp [hij,map_smul,Finset.smul_sum]

theorem offdiagConstraintPoly_eval (K : PolyMat (Fin m × Fin d) d)
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (offdiagConstraintPoly K)=
      offdiagLiftConstraint v (evalPolyMatrix (fun rc=>v rc.1 rc.2) K) := by
  rw [offdiagLiftConstraint_eq_comp,LinearMap.comp_apply]
  apply Matrix.ext
  intro i j
  change MvPolynomial.eval (fun rc=>v rc.1 rc.2)
    (if i=j then 0 else ∑r : Fin m,plainRootRow r i j K)=
      if i=j then 0 else (liftMap v (constraintMap v (evalPolyMatrix (fun rc=>v rc.1 rc.2) K))) i j
  by_cases hij : i=j
  · simp only [ite_eq_left hij,map_zero]
  · simp only [ite_eq_right hij,map_sum,plainRootRow,LinearMap.coe_mk,AddHom.coe_mk,map_mul,
      MvPolynomial.eval_X,sourceConstraintRow_eval,liftMap_apply,Matrix.sum_apply,Matrix.smul_apply,
      vecMulVec_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
