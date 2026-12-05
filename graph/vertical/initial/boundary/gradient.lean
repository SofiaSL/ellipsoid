import graph.vertical.initial.derivative.divergence
import proof.vertical.long_single_initial_covariance_algebra
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Gradient

This module collects the following parts, each in its own section:

- `gradient_row`
- `gradient_tensor`
-/

/-! ## `gradient_tensor` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP HorizontalSpaceSupport
variable {d m : ℕ}

noncomputable def gradientFamily {A : Type*} (P : A→ SamplePoly d m) :
    (Fin m×Fin d)×A→ SamplePoly d m :=fun z=>MvPolynomial.pderiv z.1 (P z.2)

theorem hilbertEnergy_gradientFamily {A : Type*} [Fintype A] (P : A→ SamplePoly d m) :
    hilbertEnergyPolynomial (gradientFamily P)=gradientEnergyPolynomial P := by
  simp only [hilbertEnergyPolynomial,gradientFamily,gradientEnergyPolynomial]
  rw [Fintype.sum_prod_type,Finset.sum_comm]

theorem gradientFamily_mem_chaos {A : Type*} (D : ℕ) (P : A→ SamplePoly d m)
    (hP : ∀a,P a∈chaosSubmodule d D) (z : (Fin m×Fin d)×A) :
    gradientFamily P z∈chaosSubmodule d (D-1) :=
  pderiv_mem_chaosSubmodule d D (P z.2) (hP z.2) z.1

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP HorizontalSpaceSupport
variable {d m : ℕ}

theorem eq_C_eval_of_mem_chaos_zero {σ : Type*} [Fintype σ]
    (d : ℕ) (P : MvPolynomial σ ℝ) (hP : P∈chaosSubmodule d 0) (x : σ→ℝ) :
    P=MvPolynomial.C (MvPolynomial.eval x P) := by
  have hs : chaosSubmodule (σ:=σ) d 0≤(Algebra.linearMap ℝ (MvPolynomial σ ℝ)).range := by
    apply Submodule.span_le.mpr
    rintro Q ⟨n,hn,rfl⟩
    have hz (i : σ) : n i=0 := by
      have hh:=Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>Nat.zero_le (n j)) (Finset.mem_univ i)
      omega
    refine ⟨1,?_⟩
    simp only [hermiteTensorPolynomial,hz,sampleHermite_zero,map_one,Finset.prod_const_one,
      Algebra.linearMap_apply]
  obtain ⟨c,hc⟩:=hs hP
  change MvPolynomial.C c=P at hc
  rw [←hc,MvPolynomial.eval_C]

theorem rowNumberOperator_eq_sum_creation_pderiv (r : Fin m) (P : SamplePoly d m) :
    rowNumberOperator r P=∑a : Fin d,creationOperator d (r,a) (MvPolynomial.pderiv (r,a) P) := rfl

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
