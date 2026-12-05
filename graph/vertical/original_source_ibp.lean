import graph.horizontal.space_support
import graph.centered.semicircle_trace_copies
import graph.compressed.mp_inverse_identity
import graph.mp.weighted_binomial_bound
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import graph.product_gaussian_polynomial_ibp
import graph.centered.semicircle
import graph.offdiag.gram.trace.wick

/-!
# Original source ibp

This module collects the following parts, each in its own section:

- `matrix_polynomial_ibp`
- `sample_matrix_ibp`
- `original_source_ibp`
-/

/-! ## `matrix_polynomial_ibp` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianQuadratic

abbrev PolyMat (σ : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ)

noncomputable def evalPolyMatrix {σ : Type*} {n : ℕ} (z : σ → ℝ) : PolyMat σ n →ₐ[ℝ] Mat n :=
  (MvPolynomial.aeval z).mapMatrix

@[simp] theorem evalPolyMatrix_apply {σ : Type*} {n : ℕ} (z : σ → ℝ) (G : PolyMat σ n)
    (a b : Fin n) : evalPolyMatrix z G a b=MvPolynomial.eval z (G a b) := rfl

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `sample_matrix_ibp` -/

section

open Matrix Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP

variable {d m : ℕ}

private theorem integrable_sample_eval (P : MvPolynomial (Fin m × Fin d) ℝ) :
    Integrable (fun v : Fin m → Fin d → ℝ=>MvPolynomial.eval (fun x=>v x.1 x.2) P)
      (gaussianSample d m) :=
  IsPolyFn.integrable ⟨P,fun _=>rfl⟩

private theorem sample_eval_monomial (s : (Fin m × Fin d) →₀ ℕ) (a : ℝ)
    (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun x=>v x.1 x.2) (MvPolynomial.monomial s a)=
      a*∏x : Fin m × Fin d,v x.1 x.2^s x := by
  rw [MvPolynomial.eval_monomial]
  congr 1
  exact Finsupp.prod_fintype s (fun x n=>v x.1 x.2^n) (fun _=>pow_zero _)

private theorem integral_sample_eval_monomial (s : (Fin m × Fin d) →₀ ℕ) (a : ℝ) :
    (∫v : Fin m → Fin d → ℝ,
      MvPolynomial.eval (fun x=>v x.1 x.2) (MvPolynomial.monomial s a) ∂gaussianSample d m)=
      a*∏x : Fin m × Fin d,centeredGaussianMoment ((d : ℝ)⁻¹) (s x) := by
  simp only [sample_eval_monomial,integral_const_mul]
  congr 1
  simpa only [gaussianMonomialMoment,NNReal.coe_inv,NNReal.coe_natCast] using
    integral_sample_monomial s

private theorem centeredGaussianMoment_step (ν : ℝ) (n : ℕ) :
    centeredGaussianMoment ν (n+1)=ν*(n : ℝ)*centeredGaussianMoment ν (n-1) := by
  cases n with
  | zero => simp only [centeredGaussianMoment,Nat.cast_zero,mul_zero,zero_mul]
  | succ n => simp only [Nat.add_sub_cancel,centeredGaussianMoment]

/-- Coordinate integration by parts for the actual normalized sample law,
including its literal variance1/d and every original source coordinate. -/
theorem integral_sample_coordinate_mul_eval (i : Fin m × Fin d)
    (P : MvPolynomial (Fin m × Fin d) ℝ) :
    (∫v : Fin m → Fin d → ℝ,v i.1 i.2*MvPolynomial.eval (fun x=>v x.1 x.2) P
      ∂gaussianSample d m)=
      (d : ℝ)⁻¹*(∫v : Fin m → Fin d → ℝ,
        MvPolynomial.eval (fun x=>v x.1 x.2) (MvPolynomial.pderiv i P) ∂gaussianSample d m) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    have hm : (fun v : Fin m → Fin d → ℝ=>
        v i.1 i.2*MvPolynomial.eval (fun x=>v x.1 x.2) (MvPolynomial.monomial s a))=
        fun v=>MvPolynomial.eval (fun x=>v x.1 x.2)
          (MvPolynomial.monomial (s+Finsupp.single i 1) a) := by
      funext v
      simp only [sample_eval_monomial,Finsupp.add_apply,pow_add,Finset.prod_mul_distrib]
      have hs : (∏j : Fin m × Fin d,v j.1 j.2^(Finsupp.single i 1) j)=v i.1 i.2 := by
        simp [Finsupp.single_apply]
      rw [hs]
      ring
    rw [hm,integral_sample_eval_monomial,MvPolynomial.pderiv_monomial,
      integral_sample_eval_monomial]
    let sp : (Fin m × Fin d) →₀ ℕ:=s+Finsupp.single i 1
    let sm : (Fin m × Fin d) →₀ ℕ:=s-Finsupp.single i 1
    change a*(∏j : Fin m × Fin d,centeredGaussianMoment ((d : ℝ)⁻¹) (sp j))=
      (d : ℝ)⁻¹*((a*(s i : ℝ))*(∏j : Fin m × Fin d,centeredGaussianMoment ((d : ℝ)⁻¹) (sm j)))
    have ho : (∏j∈Finset.univ.erase i,centeredGaussianMoment ((d : ℝ)⁻¹) (sp j))=
        ∏j∈Finset.univ.erase i,centeredGaussianMoment ((d : ℝ)⁻¹) (sm j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j≠i:=(Finset.mem_erase.mp hj).1
      simp only [sp,sm,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
        ite_eq_right hji.symm,Nat.add_zero,Nat.sub_zero]
    rw [←Finset.mul_prod_erase Finset.univ
        (fun j : Fin m × Fin d=>centeredGaussianMoment ((d : ℝ)⁻¹) (sp j)) (Finset.mem_univ i),
      ←Finset.mul_prod_erase Finset.univ
        (fun j : Fin m × Fin d=>centeredGaussianMoment ((d : ℝ)⁻¹) (sm j)) (Finset.mem_univ i),ho]
    simp only [sp,sm,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same]
    rw [centeredGaussianMoment_step]
    ring
  | add P Q hP hQ =>
    have hleft (R : MvPolynomial (Fin m × Fin d) ℝ) :
        Integrable (fun v : Fin m → Fin d → ℝ=>
          v i.1 i.2*MvPolynomial.eval (fun x=>v x.1 x.2) R) (gaussianSample d m) :=
      (IsPolyFn.coord i.1 i.2).mul ⟨R,fun _=>rfl⟩ |>.integrable
    simp only [map_add,mul_add]
    rw [integral_add (hleft P) (hleft Q),
      integral_add (integrable_sample_eval (MvPolynomial.pderiv i P))
        (integrable_sample_eval (MvPolynomial.pderiv i Q)),hP,hQ,mul_add]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `original_source_ibp` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram ProperRecursion OriginalEstimatesProof

variable {d m : ℕ}

/-- The original offdiagonal feature Gram, as a literal coordinate polynomial. -/
noncomputable def offdiagGramPolynomial (d m : ℕ) : PolyMat (Fin m × Fin d) m :=
  fun s t=>∑a : Fin d,∑b : Fin d,if a=b then 0 else
    MvPolynomial.X (s,a)*MvPolynomial.X (s,b)*MvPolynomial.X (t,a)*MvPolynomial.X (t,b)

theorem offdiagGramPolynomial_eval (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun x=>v x.1 x.2) (offdiagGramPolynomial d m)=offdiagGram v := by
  apply Matrix.ext
  intro s t
  simp only [evalPolyMatrix_apply,offdiagGramPolynomial,map_sum,offdiagGram_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp only [map_zero,map_mul,MvPolynomial.eval_X]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
