import graph.vertical.occupied_receiver_transfer

/-!
# Number

This module collects the following parts, each in its own section:

- `number_creation_energy`
- `number_matrix_chain`
-/

/-! ## `number_creation_energy` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy

variable {d m : ℕ}

theorem pderiv_rowNumberOperator (r : Fin m) (a : Fin d) (P : SamplePoly d m) :
    MvPolynomial.pderiv (r,a) (rowNumberOperator r P)=
      MvPolynomial.pderiv (r,a) P+rowNumberOperator r (MvPolynomial.pderiv (r,a) P) := by
  unfold rowNumberOperator
  rw [map_sum]
  calc
    _=∑b : Fin d,
      ((if a=b then MvPolynomial.pderiv (r,b) P else 0)+
        (MvPolynomial.X (r,b)*MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) P)-
          (d : ℝ)⁻¹ • MvPolynomial.pderiv (r,b)
            (MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) P)))) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [map_sub,Derivation.map_smul,MvPolynomial.pderiv_mul,
        pderiv_comm (r,a) (r,b) P,pderiv_comm (r,a) (r,b) (MvPolynomial.pderiv (r,b) P),
        pderiv_comm (r,a) (r,b) P,MvPolynomial.pderiv_X]
      by_cases hab : a=b
      · subst b
        simp only [Pi.single_apply,ite_true,one_mul]
        abel
      · have hba : (r,b)≠(r,a):=fun h=>hab (congrArg Prod.snd h).symm
        simp only [Pi.single_apply,ite_eq_right hba,zero_mul,zero_add,ite_eq_right hab]
    _=_:=by rw [Finset.sum_add_distrib];simp

theorem rowNumber_pderiv_eigenvector (r : Fin m) (P : SamplePoly d m) (k : ℝ)
    (hP : rowNumberOperator r P=k • P) (a : Fin d) :
    rowNumberOperator r (MvPolynomial.pderiv (r,a) P)=
      (k-1) • MvPolynomial.pderiv (r,a) P := by
  have h:=congrArg (fun Q=>MvPolynomial.pderiv (r,a) Q) hP
  rw [pderiv_rowNumberOperator,Derivation.map_smul] at h
  rw [sub_smul,one_smul]
  linear_combination (norm:=module) h

theorem gaussianCreation_smul (i : Fin m × Fin d) (c : ℝ) (P : SamplePoly d m) :
    gaussianCreation i (c • P)=c • gaussianCreation i P := by
  simp only [gaussianCreation,Derivation.map_smul,mul_smul_comm,smul_sub,smul_smul]
  rw [mul_comm (d : ℝ)⁻¹ c]

theorem gaussianCreation_add (i : Fin m × Fin d) (P Q : SamplePoly d m) :
    gaussianCreation i (P+Q)=gaussianCreation i P+gaussianCreation i Q := by
  simp only [gaussianCreation,map_add,mul_add,smul_add]
  abel

theorem gaussianCreation_zero (i : Fin m × Fin d) :
    gaussianCreation i (0 : SamplePoly d m)=0 := by
  simp only [gaussianCreation,mul_zero,map_zero,smul_zero,sub_zero]

noncomputable def doubleCreationRow (r : Fin m) :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K:=∑a : Fin d,∑b : Fin d,gaussianCreation (r,a) (gaussianCreation (r,b) (K a b))
  map_add' K L:=by
    simp only [Matrix.add_apply,gaussianCreation_add,Finset.sum_add_distrib]
  map_smul' c K:=by
    simp only [Matrix.smul_apply,gaussianCreation_smul,Finset.smul_sum,RingHom.id_apply]

theorem doubleCreationRow_single (r : Fin m) (i j : Fin d) (P : SamplePoly d m) :
    doubleCreationRow r (Matrix.single i j P)=gaussianCreation (r,i) (gaussianCreation (r,j) P) := by
  simp only [doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.single_apply,
    apply_ite,gaussianCreation_zero,ite_and]
  simp

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
