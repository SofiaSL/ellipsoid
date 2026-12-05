import graph.mp.forced_recurrence
import graph.mp.orthogonal_window_criterion
import graph.finite.gap_interleaving

/-!
# Divided difference square

This module collects the following parts, each in its own section:

- `finite_jacobi_monic_action`: The actual monic MP polynomials applied to the finite Jacobi root. The available matrix size is an explicit bound on the polynomial index.
- `finite_jacobi_moments`: A finite matrix realizes each polynomial MP moment exactly once its size contains the polynomial's actual monic-basis support. This will transfer honest spectral polynomial bounds to limiting square m
-/

/-! ## `finite_jacobi_monic_action` -/

section

/-! The actual monic MP polynomials applied to the finite Jacobi root.
The available matrix size is an explicit bound on the polynomial index. -/
open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

private theorem scalar_monic_recurrence (r γ x y z : ℝ) (n : ℕ) (hr : r^2=γ) :
    r^(n+1)*(r*x+(1+γ)*y+r*z)-(1+γ)*(r^(n+1)*y)-γ*(r^n*x)=
      r^(n+2)*z:=by
  rw [←hr]
  ring

theorem mpFiniteJacobi_monic_action (N n : ℕ) {γ : ℝ}
    (hγ : 0≤γ) (hn : n≤ N) :
    (aeval (mpFiniteJacobi N γ) (mpMonicOrthogonal γ n)).mulVec (mpFiniteUnit N 0)=
      (Real.sqrt γ)^n • mpFiniteUnit N n:=by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [mpMonicOrthogonal_one,map_sub,aeval_X,aeval_C,
      Algebra.algebraMap_eq_smul_one,one_smul,sub_mulVec,one_mulVec,
      mpFiniteJacobi_mulVec_unit_zero,pow_one]
    module
  | more n ih0 ih1 =>
    have hn0 : n≤ N:=by omega
    have hn1 : n+1≤ N:=by omega
    have hnN : n< N:=by omega
    rw [mpMonicOrthogonal_add_two]
    simp only [map_sub,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
    rw [sub_mulVec,←mulVec_mulVec,←mulVec_mulVec,ih1 hn1,ih0 hn0,
      mulVec_smul,sub_mulVec,smul_mulVec,one_mulVec,
      mpFiniteJacobi_mulVec_unit_succ N n hγ hnN,
      smul_mulVec,one_mulVec]
    ext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    convert scalar_monic_recurrence (Real.sqrt γ) γ
      (mpFiniteUnit N n i) (mpFiniteUnit N (n+1) i)
      (mpFiniteUnit N (n+2) i) n (Real.sq_sqrt hγ) using 1; ring

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `finite_jacobi_moments` -/

section

/-! A finite matrix realizes each polynomial MP moment exactly once its
size contains the polynomial's actual monic-basis support. This will
transfer honest spectral polynomial bounds to limiting square moments. -/
open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

theorem mpFiniteJacobi_root_moment (N : ℕ) {γ : ℝ} (hγ : 0≤γ) (p : ℝ[X])
    (hN : ∀n∈((mpMonicBasis γ).repr p).support,n≤ N) :
    mpFiniteUnit N 0 ⬝ᵥ (aeval (mpFiniteJacobi N γ) p).mulVec (mpFiniteUnit N 0)=
      mpMomentFunctional γ p:=by
  let c:=(mpMonicBasis γ).repr p
  have hp:=mpMonicBasis_expansion γ p
  calc
    _=mpFiniteUnit N 0 ⬝ᵥ
        (aeval (mpFiniteJacobi N γ) (∑i∈c.support,C (c i)*mpMonicOrthogonal γ i)).mulVec
          (mpFiniteUnit N 0):=congrArg
            (fun q : ℝ[X]=>mpFiniteUnit N 0 ⬝ᵥ
              (aeval (mpFiniteJacobi N γ) q).mulVec (mpFiniteUnit N 0)) hp.symm
    _=∑i∈c.support,c i*(if i=0 then 1 else 0):=by
      rw [map_sum,sum_mulVec,dotProduct_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,←mulVec_mulVec,
        mpFiniteJacobi_monic_action N i hγ (hN i hi),smul_mulVec,one_mulVec,
        dotProduct_smul,dotProduct_smul,mpFiniteUnit_dotProduct N 0 i (by omega)]
      by_cases hiz : i=0
      · simp [hiz]
      · simp [hiz,Ne.symm hiz]
    _=c 0:=by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi;simp [hi]
      · intro hi;simp [Finsupp.notMem_support_iff.mp hi]
    _=_:=rfl

theorem mpMomentFunctional_square_le_of_finite_jacobi_bound {γ B : ℝ}
    (hγ : 0≤γ) (p : ℝ[X])
    (hB : ∀N : ℕ,QFBound (aeval (mpFiniteJacobi N γ) (p^2)) B) :
    mpMomentFunctional γ (p^2)≤ B:=by
  let c:=(mpMonicBasis γ).repr (p^2)
  let N:=c.support.sup id
  have hN : ∀n∈((mpMonicBasis γ).repr (p^2)).support,n≤ N:=by
    intro n hn
    exact Finset.le_sup (f:=id) hn
  have hh:=(hB N).2 (mpFiniteUnit N 0)
  rw [mpFiniteJacobi_root_moment N hγ (p^2) hN,
    mpFiniteUnit_dotProduct N 0 0 (by omega),ite_eq_left rfl,mul_one] at hh
  exact (le_abs_self _).trans hh

end EllipsoidFitting.Graph.MPInverse

end
