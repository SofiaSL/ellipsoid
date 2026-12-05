import graph.vertical.initial.mp_defect
import graph.vertical.initial.global.pairing

/-!
# Entry count

This module collects the following parts, each in its own section:

- `wick_normalization`: Exact shared Gaussian normalization of all initial collision sectors
- `entry_count`: Actual marked-entry moments as finite global Wick counts
-/

/-! ## `wick_normalization` -/

section

/-! # Exact shared Gaussian normalization of all initial collision sectors

Original factors, including zero-degree factors, retain their colors in a
product of actual marked terms. The two inverse-dimension coefficients make
the five sectors have exactly the same power of the dimension.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapHermite
open HorizontalSpaceSupport

def coefficientPower (k : Fin 5) : ℕ := if k = 2 ∨ k = 3 then 1 else 0

theorem coefficient_eq_inv_pow (d : ℕ) (k : Fin 5) :
    coefficient d k = (d : ℝ)⁻¹^(coefficientPower k) := by
  by_cases hk : k = 2 ∨ k = 3 <;> simp [coefficient,coefficientPower,hk,one_div]

abbrev ProductFactor {B : Type*} (τ : B → FramedShape) := Σ b : B,Factor (τ b)

def productDegree {B : Type*} (τ : B → FramedShape) (k : B → Fin 5) :
    ProductFactor τ → ℕ := fun x => degree (τ x.1) (k x.1) x.2

def productCoordinate {B : Type*} {d m : ℕ} (τ : B → FramedShape) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d) :
    ProductFactor τ → Fin m × Fin d :=
  fun x => coordinate (τ x.1) (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2

/-- A product of literal marked summands supplies its own global pairing
count on the original factor colors. Endpoints may already coincide. -/
theorem integral_product_termProduct_global {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B → FramedShape) (k : B → Fin 5) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      (∏ b : B,termProduct (τ b) (k b) v (a b) (s b) (c b) (i b) (j b))
        ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (productDegree τ k)
        (productCoordinate τ a s c i j)) : ℝ)*
        (d : ℝ)⁻¹^((∑ x : ProductFactor τ,productDegree τ k x)/2) := by
  have hprod (v : Fin m → Fin d → ℝ) :
      (∏ b : B,termProduct (τ b) (k b) v (a b) (s b) (c b) (i b) (j b))=
      ∏ x : ProductFactor τ,
        (sampleHermite d (productDegree τ k x)).eval
          (v (productCoordinate τ a s c i j x).1 (productCoordinate τ a s c i j x).2) :=
    (Fintype.prod_sigma' (fun b (x : Factor (τ b)) =>
      (sampleHermite d (degree (τ b) (k b) x)).eval
        (v (coordinate (τ b) (a b) (s b) (c b) (i b) (j b) x).1
          (coordinate (τ b) (a b) (s b) (c b) (i b) (j b) x).2))).symm
  simp_rw [hprod]
  exact integral_numeric_hermite_product_global _ _

theorem product_total_degree_with_coefficient_of_rows {B : Type*} [Fintype B]
    (τ : B → FramedShape) (hτ : ∀ b,(τ b).DegreeFourRows) (k : B → Fin 5) :
    (∑ x : ProductFactor τ,productDegree τ k x)+2*(∑ b : B,coefficientPower (k b))=
      4*(∑ b : B,((τ b).squares+1)) := by
  classical
  change (∑ x : Σ b : B,Factor (τ b),degree (τ x.1) (k x.1) x.2)+_=_
  rw [Fintype.sum_sigma,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simpa only [coefficientPower,mul_ite,mul_one,mul_zero] using
    total_degree_with_coefficient_of_rows (τ b) (hτ b) (k b)

/-- Including the explicit sector coefficient gives one common Gaussian
power, exactly two per old or new row. No probabilistic bound is assumed. -/
theorem coefficient_product_integral_normalized_of_rows {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B → FramedShape) (hτ : ∀ b,(τ b).DegreeFourRows) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d) :
    (∏ b : B,coefficient d (k b))*
      (∫ v : Fin m → Fin d → ℝ,
        (∏ b : B,termProduct (τ b) (k b) v (a b) (s b) (c b) (i b) (j b))
          ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (productDegree τ k)
        (productCoordinate τ a s c i j)) : ℝ)*
        (d : ℝ)⁻¹^(2*(∑ b : B,((τ b).squares+1))) := by
  classical
  have he : (∑ x : ProductFactor τ,productDegree τ k x)/2+
      (∑ b : B,coefficientPower (k b))=2*(∑ b : B,((τ b).squares+1)) := by
    have ht := product_total_degree_with_coefficient_of_rows τ hτ k
    omega
  rw [integral_product_termProduct_global]
  simp_rw [coefficient_eq_inv_pow]
  rw [Finset.prod_pow_eq_pow_sum]
  calc
    _ = (Nat.card (GlobalNumericPairing (productDegree τ k)
        (productCoordinate τ a s c i j)) : ℝ)*
          (d : ℝ)⁻¹^((∑ x : ProductFactor τ,productDegree τ k x)/2+
            (∑ b : B,coefficientPower (k b))) := by rw [pow_add];ring
    _ = _ := by rw [he]

theorem coefficient_product_integral_normalized {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B → FramedShape) (hτ : ∀ b,ProperHorizontalShape (τ b)) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d) :
    (∏ b : B,coefficient d (k b))*
      (∫ v : Fin m → Fin d → ℝ,
        (∏ b : B,termProduct (τ b) (k b) v (a b) (s b) (c b) (i b) (j b))
          ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (productDegree τ k)
        (productCoordinate τ a s c i j)) : ℝ)*
        (d : ℝ)⁻¹^(2*(∑ b : B,((τ b).squares+1))) :=
  coefficient_product_integral_normalized_of_rows τ (fun b => degreeFourRows_of_horizontalShape (hτ b)) k a s c i j

end EllipsoidFitting.Graph.InitialWrapHermite

end

/-! ## `entry_count` -/

section

/-! # Actual marked-entry moments as finite global Wick counts

This expands the implemented positive initial matrix, with its literal
injective source labelings, five sector choices, and nonzero entry condition.
No class loss, diagram count, or asymptotic estimate is an input.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapHermite
open HorizontalSpaceSupport

abbrev InitialAssignment (τ : FramedShape) (d m : ℕ) :=
  Fin m × ((Fin τ.squares ↪ Fin m) × ((Fin (τ.interior+2) ↪ Fin d) × Fin 5))

def ValidAssignment {d m : ℕ} (τ : FramedShape) (x : InitialAssignment τ d m)
    (i j : Fin d) : Prop :=
  i ≠ j ∧ Marked τ x.2.2.2 x.1 x.2.1 x.2.2.1 i j

noncomputable def assignmentTerm {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (x : InitialAssignment τ d m) (i j : Fin d) : ℝ :=
  if ValidAssignment τ x i j then
    coefficient d x.2.2.2 * termProduct τ x.2.2.2 v x.1 x.2.1 x.2.2.1 i j else 0

theorem positiveInitialSum_eq_assignments {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    positiveInitialSum τ v i j=∑ x : InitialAssignment τ d m,assignmentTerm τ v x i j := by
  classical
  by_cases hij : i=j
  · simp [positiveInitialSum,assignmentTerm,ValidAssignment,hij]
  · simp [positiveInitialSum,InitialAssignment,Fintype.sum_prod_type,
      assignmentTerm,ValidAssignment,hij]

private theorem termProduct_isPolyFn {d m : ℕ} (τ : FramedShape) (k : Fin 5)
    (a : Fin m) (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => termProduct τ k v a s c i j) := by
  unfold termProduct
  apply IsPolyFn.prod
  intro x _
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro n _
  exact ((IsPolyFn.coord (coordinate τ a s c i j x).1
    (coordinate τ a s c i j x).2).pow n).smul _

/-- All finite sums and products in the literal marked expansion are
integrable under the actual Gaussian sample. -/
theorem positiveInitialSum_isPolyFn {d m : ℕ} (τ : FramedShape) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => positiveInitialSum τ v i j) := by
  classical
  simp_rw [positiveInitialSum_eq_assignments]
  apply IsPolyFn.sum
  intro x _
  by_cases hx : ValidAssignment τ x i j
  · simp only [assignmentTerm,hx,ite_true]
    exact (termProduct_isPolyFn τ _ _ _ _ _ _).smul _
  · simpa only [assignmentTerm,hx,ite_false] using
      (IsPolyFn.const (d := d) (m := m) 0)

/-- The entrywise moment used by a trace cycle is an exact sum over literal
marked labelings and genuine global pairing counts, at the shared Gaussian
normalization. In particular root/source collisions remain in the count. -/
theorem integral_product_positiveInitialSum_eq_count {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B → FramedShape) (hτ : ∀ b,ProperHorizontalShape (τ b)) (i j : B → Fin d) :
    (∫ v : Fin m → Fin d → ℝ,(∏ b : B,positiveInitialSum (τ b) v (i b) (j b))
      ∂gaussianSample d m)=
      ∑ x : (∀ b,InitialAssignment (τ b) d m),
        if ∀ b,ValidAssignment (τ b) (x b) (i b) (j b) then
          (Nat.card (GlobalNumericPairing (productDegree τ (fun b => (x b).2.2.2))
            (productCoordinate τ (fun b => (x b).1) (fun b => (x b).2.1)
              (fun b => (x b).2.2.1) i j)) : ℝ)*
            (d : ℝ)⁻¹^(2*(∑ b : B,((τ b).squares+1))) else 0 := by
  classical
  have hp (v : Fin m → Fin d → ℝ) :
      (∏ b : B,positiveInitialSum (τ b) v (i b) (j b))=
      ∑ x : (∀ b,InitialAssignment (τ b) d m),
        if ∀ b,ValidAssignment (τ b) (x b) (i b) (j b) then
          (∏ b : B,coefficient d (x b).2.2.2)*
            (∏ b : B,termProduct (τ b) (x b).2.2.2 v
              (x b).1 (x b).2.1 (x b).2.2.1 (i b) (j b)) else 0 := by
    simp_rw [positiveInitialSum_eq_assignments]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [assignmentTerm,Fintype.prod_ite_zero,Finset.prod_mul_distrib]
  simp_rw [hp]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ∀ b,ValidAssignment (τ b) (x b) (i b) (j b)
    · simp only [ite_eq_left hx]
      rw [integral_const_mul]
      exact coefficient_product_integral_normalized τ hτ _ _ _ _ _ _
    · simp only [ite_eq_right hx,integral_zero]
  · intro x _
    by_cases hx : ∀ b,ValidAssignment (τ b) (x b) (i b) (j b)
    · simp only [ite_eq_left hx]
      exact ((IsPolyFn.prod Finset.univ (fun b _ =>
        termProduct_isPolyFn (τ b) _ _ _ _ _ _)).smul _).integrable
    · simp only [ite_eq_right hx]
      exact (IsPolyFn.const (d := d) (m := m) 0).integrable

end EllipsoidFitting.Graph.InitialWrapHermite

end
