import graph.mp.orthogonal_window_criterion
import graph.mp.divided_difference_square

/-!
# Divided difference mixed nodes

This module collects the following parts, each in its own section:

- `propagator_product_linearization`: Exact clean-segment product cancellation
- `propagator_clean_product_bound`: Polynomial attachment loss for arbitrary clean propagator products
-/

/-! ## `propagator_product_linearization` -/

section

/-! # Exact clean-segment product cancellation

The original shifted propagators have a positive finite product formula.
Applying the canonical MP functional retains the signs of its exact first
moments, allowing later attachment operators to pay polynomial degree losses.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

/-- The addition law keeps the original variance coefficient. -/
theorem mpOrthogonal_addition (γ : ℝ) (n m : ℕ) :
    mpOrthogonal γ (n+m+2)=mpOrthogonal γ (n+1)*mpOrthogonal γ (m+1)-
      C γ*mpOrthogonal γ n*mpOrthogonal γ m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [Nat.add_zero,mpOrthogonal_add_two]
    simp only [Nat.zero_add,mpOrthogonal_zero,mpOrthogonal_one,mul_one]
    ring
  | one =>
    rw [show n+1+2=(n+1)+2 by omega,mpOrthogonal_add_two γ (n+1),
      mpOrthogonal_add_two γ n,mpOrthogonal_add_two γ 0]
    simp only [Nat.zero_add,mpOrthogonal_zero,mpOrthogonal_one,mul_one]
    ring
  | more m ih0 ih1 =>
    rw [show n+(m+2)+2=(n+m+2)+2 by omega,mpOrthogonal_add_two γ (n+m+2),
      show n+m+2+1=n+(m+1)+2 by omega,ih1,ih0,
      mpOrthogonal_add_two γ (m+1),mpOrthogonal_add_two γ m]
    ring

/-- Each clean product is a finite sum of propagators with compensated
variance powers, without a baseline exponential coefficient bound. -/
theorem mpOrthogonal_mul_expand (γ : ℝ) (n m : ℕ) (hnm : n ≤ m) :
    mpOrthogonal γ n*mpOrthogonal γ m=
      ∑ j∈Finset.range (n+1),C (γ^j)*mpOrthogonal γ (n+m-2*j) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hm : n ≤ m := by omega
      have hadd := mpOrthogonal_addition γ n m
      have hprod : mpOrthogonal γ (n+1)*mpOrthogonal γ (m+1)=
          mpOrthogonal γ (n+m+2)+C γ*(mpOrthogonal γ n*mpOrthogonal γ m) := by
        rw [hadd];ring
      rw [hprod,ih m hm]
      conv_rhs => rw [Finset.sum_range_succ']
      have hterm : ∀ j∈Finset.range (n+1),
          C (γ^(j+1))*mpOrthogonal γ (n+1+(m+1)-2*(j+1))=
            C γ*(C (γ^j)*mpOrthogonal γ (n+m-2*j)) := by
        intro j hj
        have hjn := Finset.mem_range.mp hj
        rw [show n+1+(m+1)-2*(j+1)=n+m-2*j by omega,pow_succ,map_mul]
        ring
      rw [Finset.sum_congr rfl hterm,←Finset.mul_sum]
      simp only [mul_zero,Nat.sub_zero,pow_zero,map_one,one_mul]
      rw [show n+1+(m+1)=n+m+2 by omega]
      ring

/-- First moments of the shifted propagator alternate exactly. -/
@[simp] theorem mpMomentFunctional_propagator (γ : ℝ) (n : ℕ) :
    mpMomentFunctional γ (mpOrthogonal γ n)=(-γ)^n := by
  induction n with
  | zero =>
    simp only [mpOrthogonal_zero,pow_zero]
    simpa only [mpMonicOrthogonal_zero,ite_true] using mpMomentFunctional_basis γ 0
  | succ n ih =>
    have hh := mpMomentFunctional_basis γ (n+1)
    rw [mpMonicOrthogonal_eq_propagator,map_add,mpMomentFunctional_C_mul,ih] at hh
    simp only [show n+1≠0 by omega,ite_false] at hh
    rw [pow_succ]
    nlinarith only [hh]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `propagator_clean_product_bound` -/

section

/-! # Polynomial attachment loss for arbitrary clean propagator products

The proof follows the actual Clebsch--Gordan recursion. At every branch,
the variance power compensates exactly for the two lost degrees. Therefore
each attachment costs at most total degree plus one, while the full square
root variance decay is retained. No exponential coefficient bound is used.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

/-- The original positive product rule in symmetric degree form. -/
theorem mpOrthogonal_mul_expand_min (γ : ℝ) (n m : ℕ) :
    mpOrthogonal γ n*mpOrthogonal γ m=
      ∑ j∈Finset.range (min n m+1),C (γ^j)*mpOrthogonal γ (n+m-2*j) := by
  by_cases h : n ≤ m
  · simpa only [min_eq_left h] using mpOrthogonal_mul_expand γ n m h
  · have hm : m ≤ n := by omega
    rw [mul_comm]
    simpa only [min_eq_right hm,Nat.add_comm] using mpOrthogonal_mul_expand γ m n hm

private theorem clean_product_bound_aux (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ns : List ℕ) (m : ℕ) :
    |mpMomentFunctional γ
      (mpOrthogonal γ m*(ns.map (mpOrthogonal γ)).prod)| ≤ (((1+(m+ns.sum) : ℕ) : ℝ)^ns.length)*
        (Real.sqrt γ)^(m+ns.sum) := by
  let s := Real.sqrt γ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg γ
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hγ1
  have hsq : s^2=γ := Real.sq_sqrt hγ
  have hγs : γ ≤ s := by nlinarith
  induction ns generalizing m with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one,List.sum_nil,Nat.add_zero,
      List.length_nil,pow_zero,one_mul,mpMomentFunctional_propagator,abs_pow,abs_neg,
      abs_of_nonneg hγ]
    exact pow_le_pow_left₀ hγ hγs m
  | cons n ns ih =>
    let T := m+(n+ns.sum)
    have hT : m+n+ns.sum=T := by dsimp [T];omega
    simp only [List.map_cons,List.prod_cons,List.sum_cons,List.length_cons]
    change |mpMomentFunctional γ
      (mpOrthogonal γ m*(mpOrthogonal γ n*(ns.map (mpOrthogonal γ)).prod))| ≤ (((1+T : ℕ) : ℝ)^(ns.length+1))*s^T
    have hexpand :
        mpOrthogonal γ m*(mpOrthogonal γ n*(ns.map (mpOrthogonal γ)).prod)=
          ∑ j∈Finset.range (min m n+1),C (γ^j)*
            (mpOrthogonal γ (m+n-2*j)*(ns.map (mpOrthogonal γ)).prod) := by
      rw [←mul_assoc,mpOrthogonal_mul_expand_min,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc]
    have hterm (j : ℕ) (hj : j∈Finset.range (min m n+1)) :
        |γ^j*mpMomentFunctional γ
          (mpOrthogonal γ (m+n-2*j)*(ns.map (mpOrthogonal γ)).prod)| ≤ (((1+T : ℕ) : ℝ)^ns.length)*s^T := by
      have hjmin : j ≤ min m n := by have hh:=Finset.mem_range.mp hj;omega
      have hjm : j ≤ m := hjmin.trans (Nat.min_le_left _ _)
      have hjn : j ≤ n := hjmin.trans (Nat.min_le_right _ _)
      have hdegrees : 2*j+((m+n-2*j)+ns.sum)=T := by dsimp [T];omega
      have hrest : (m+n-2*j)+ns.sum ≤ T := by omega
      have hcompensate : γ^j*s^((m+n-2*j)+ns.sum)=s^T := by
        rw [←hsq,←pow_mul,←pow_add,hdegrees]
      have hbase : (((1+((m+n-2*j)+ns.sum) : ℕ) : ℝ)) ≤ ((1+T : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_left hrest 1
      have hp : (((1+((m+n-2*j)+ns.sum) : ℕ) : ℝ)^ns.length) ≤ (((1+T : ℕ) : ℝ)^ns.length) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
      rw [abs_mul,abs_of_nonneg (pow_nonneg hγ j)]
      calc
        _ ≤ γ^j*((((1+((m+n-2*j)+ns.sum) : ℕ) : ℝ)^ns.length)*
            s^((m+n-2*j)+ns.sum)) :=
          mul_le_mul_of_nonneg_left (ih (m+n-2*j)) (pow_nonneg hγ j)
        _=((((1+((m+n-2*j)+ns.sum) : ℕ) : ℝ)^ns.length))*
            (γ^j*s^((m+n-2*j)+ns.sum)) := by ring
        _=((((1+((m+n-2*j)+ns.sum) : ℕ) : ℝ)^ns.length))*s^T := by
          rw [hcompensate]
        _ ≤ _ := mul_le_mul_of_nonneg_right hp (pow_nonneg hs0 T)
    calc
      _=|∑ j∈Finset.range (min m n+1),γ^j*mpMomentFunctional γ
          (mpOrthogonal γ (m+n-2*j)*(ns.map (mpOrthogonal γ)).prod)| := by
        rw [hexpand,map_sum]
        simp only [mpMomentFunctional_C_mul]
      _ ≤ ∑ j∈Finset.range (min m n+1),|γ^j*mpMomentFunctional γ
          (mpOrthogonal γ (m+n-2*j)*(ns.map (mpOrthogonal γ)).prod)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j∈Finset.range (min m n+1),(((1+T : ℕ) : ℝ)^ns.length)*s^T :=
        Finset.sum_le_sum hterm
      _=((min m n+1 : ℕ) : ℝ)*((((1+T : ℕ) : ℝ)^ns.length)*s^T) := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      _ ≤ ((1+T : ℕ) : ℝ)*((((1+T : ℕ) : ℝ)^ns.length)*s^T) := by
        have hc : ((min m n+1 : ℕ) : ℝ) ≤ ((1+T : ℕ) : ℝ) := by
          have hh : min m n+1 ≤ 1+T := by
            have hm := Nat.min_le_left m n
            dsimp [T]
            omega
          exact_mod_cast hh
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      _=_ := by rw [pow_succ];ring

/-- Every finite clean product pays polynomial total degree per factor and
retains square-root variance decay in its entire degree. The assertion also
covers the empty list, zero degree factors, and zero variance. -/
theorem mpMomentFunctional_propagator_list_abs_le (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (ns : List ℕ) :
    |mpMomentFunctional γ ((ns.map (mpOrthogonal γ)).prod)| ≤ (((1+ns.sum : ℕ) : ℝ)^ns.length)*(Real.sqrt γ)^ns.sum := by
  simpa only [mpOrthogonal_zero,one_mul,Nat.zero_add] using
    clean_product_bound_aux γ hγ hγ1 ns 0

end EllipsoidFitting.Graph.MPInverse

end
