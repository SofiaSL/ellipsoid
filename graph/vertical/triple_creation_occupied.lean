import graph.vertical.physical.pair_fiber_identity
import graph.offdiag.lift
import graph.vertical.finite.forcing
import Mathlib.Algebra.BigOperators.Intervals
import graph.vertical.normal.occupied_energy

/-!
# Triple creation occupied

This module collects the following parts, each in its own section:

- `positive_update_resolvent`
- `forcing_prefix_convolution`
- `triple_creation_occupied`
-/

/-! ## `forcing_prefix_convolution` -/

section

open Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open MPForcedRecurrence

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem signed_negative_forcing_primitive (S : ℕ → V) (n : ℕ) :
    (-1 : ℝ)^n • forcingPrimitive 0 (fun r => -S r) n =
      ∑r ∈ Finset.range n, (-1 : ℝ)^r • S r := by
  induction n with
  | zero => simp only [forcingPrimitive_zero, smul_zero, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [forcingPrimitive_succ, pow_succ, mul_neg_one, neg_smul, smul_sub, smul_neg,
      neg_sub, sub_neg_eq_add, ih, Finset.sum_range_succ]

/-- Taking the actual alternating primitive produces a prefix of complete
signed raw responses, rather than one raw response at the same cutoff.
No sign, constant mode or endpoint polynomial is discarded. -/
theorem polynomial_forcing_response_eq_raw_prefix (P : V →ₗ[ℝ] V)
    (p : ℕ → ℝ[X]) (S : ℕ → V) (N : ℕ) :
    (∑j ∈ Finset.range (N+2), (-1 : ℝ)^j •
      aeval P (p (N+1-j)) (forcingPrimitive 0 (fun r => -S r) j)) =
      ∑M ∈ Finset.range (N+1), ∑r ∈ Finset.range (M+1),
        (-1 : ℝ)^r • aeval P (p (M-r)) (S r) := by
  let f : ℕ → ℕ → V := fun r k => (-1 : ℝ)^r • aeval P (p k) (S r)
  have ht (j : ℕ) : (-1 : ℝ)^j •
      aeval P (p (N+1-j)) (forcingPrimitive 0 (fun r => -S r) j) =
        ∑r ∈ Finset.range j, f r (N+1-j) := by
    rw [←map_smul, signed_negative_forcing_primitive, map_sum]
    simp only [f, map_smul]
  calc
    _ = ∑j ∈ Finset.range (N+2), ∑r ∈ Finset.range j, f r (N+1-j) :=
      Finset.sum_congr rfl (fun j _ => ht j)
    _ = ∑j ∈ Finset.range (N+1), ∑r ∈ Finset.range (j+1), f r (N-j) := by
      rw [Finset.sum_range_succ']
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.add_sub_add_right]
    _ = ∑j ∈ Finset.range (N+1), ∑r ∈ Finset.range (j+1),
        (fun r k => f r (N-(r+k))) r (j-r) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro r hr
      have hrj : r ≤ j := by have h := Finset.mem_range.mp hr; omega
      change f r (N-j) = f r (N-(r+(j-r)))
      rw [Nat.add_sub_of_le hrj]
    _ = ∑r ∈ Finset.range (N+1), ∑k ∈ Finset.range (N+1-r),
        f r (N-(r+k)) := Finset.sum_range_diag_flip (N+1) (fun r k => f r (N-(r+k)))
    _ = ∑r ∈ Finset.range (N+1), ∑k ∈ Finset.range (N+1-r), f r k := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrN : r ≤ N := by have h := Finset.mem_range.mp hr; omega
      have hlen : N+1-r = (N-r)+1 := by omega
      rw [hlen]
      have he : ∀k, N-(r+k) = (N-r+1)-1-k := by omega
      simp only [he]
      exact Finset.sum_range_reflect (f r) (N-r+1)
    _ = ∑M ∈ Finset.range (N+1), ∑r ∈ Finset.range (M+1), f r (M-r) :=
      (Finset.sum_range_diag_flip (N+1) f).symm

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `triple_creation_occupied` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy
variable {d m : ℕ}

theorem gaussianCreation_sum {I : Type*} (i : Fin m × Fin d) (s : Finset I)
    (P : I → SamplePoly d m) :
    gaussianCreation i (∑a∈s,P a)=∑a∈s,gaussianCreation i (P a) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,gaussianCreation_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,gaussianCreation_add,ih,Finset.sum_insert ha]

theorem rowNumberOperator_eq_creation_sum (r : Fin m) (P : SamplePoly d m) :
    rowNumberOperator r P=∑a : Fin d,gaussianCreation (r,a) (MvPolynomial.pderiv (r,a) P) := rfl

/-- Exact normal-occupied source as three Gaussian creation contractions of
its OWN original source gradient. Same-row restrictions are literal indices;
no row is summed freely and no norm or collision remainder is assumed. -/
theorem normalOccupied_eq_triple_creation_gradient (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (r : Fin m) :
    (4 : ℝ) • sourceNormalOccupiedPolynomial (d:=d) τ r=
      ∑i : Fin d,∑j : Fin d,∑a : Fin d,
        gaussianCreation (r,i) (gaussianCreation (r,j) (gaussianCreation (r,a)
          (MvPolynomial.pderiv (r,a) (τ.toShape.matrixPolynomial d m i j)))) := by
  have h:=congrArg (doubleCreationRow (d:=d) r) (rowNumber_source_matrix (d:=d) τ hτ r)
  rw [map_smul,doubleCreationRow_occupied] at h
  rw [←h]
  simp only [doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk,rowNumberPolyMatrix_apply,
    rowNumberOperator_eq_creation_sum,gaussianCreation_sum]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
