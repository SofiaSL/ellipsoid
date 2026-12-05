import graph.unrestricted_wick_pairing_count
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import graph.vertical.mp_collision_recurrence
import graph.horizontal.space_support
import graph.coarse.compression_entropy
import graph.cactus_separator
import graph.trace.overlap
import random_matrix.hermite_wick

/-!
# Hermite wick

This module collects the following parts, each in its own section:

- `hermite_terms`: Literal marked Hermite terms of the compensated initial wrap
- `hermite_wick`: Exact numerical-coordinate Wick inputs for initial collision terms
-/

/-! ## `hermite_terms` -/

section

/-!
# Literal marked Hermite terms of the compensated initial wrap

The original source labels stay injective.  The five positive sectors are
one repeated sample row, the three higher-Hermite pair terms, and the other
fresh-row coordinate collisions.  No within-block injectivity is asserted
for the new root together with the source: that is precisely the recorded
collision. The deterministic used-row correction is retained separately.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.InitialWrapHermite

open WrapProductBridge SeedFirstWrapContractions FreshBoundaryPairContractions
  VerticalMPCollision HorizontalSpaceSupport

abbrev Factor (τ : FramedShape) :=
  (Fin τ.squares × Fin (τ.interior + 2)) ⊕ Fin 4

/-- Sectors 0 and 4 retain the four new first-Hermite factors. Sectors
1, 2, 3 are respectively h₂h₂, h₂/d, and its reverse orientation. -/
def extraDegree (k : Fin 5) (u : Fin 4) : ℕ :=
  if k = 0 ∨ k = 4 then 1 else
  if k = 1 then if u.val < 2 then 2 else 0 else
  if k = 2 then if u = 0 then 2 else 0 else
  if u = 1 then 2 else 0

def degree (τ : FramedShape) (k : Fin 5) : Factor τ → ℕ :=
  Sum.elim (fun x => τ.edge x.1 x.2) (extraDegree k)

def extraCoordinate {d m : ℕ} (τ : FramedShape) (a : Fin m)
    (c : Fin (τ.interior + 2) ↪ Fin d) (i j : Fin d) : Fin 4 → Fin m × Fin d :=
  ![(a,i),(a,j),(a,c τ.toShape.left),(a,c τ.toShape.right)]

def coordinate {d m : ℕ} (τ : FramedShape) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) : Factor τ → Fin m × Fin d :=
  Sum.elim (fun x => (s x.1,c x.2)) (extraCoordinate τ a c i j)

noncomputable def termProduct {d m : ℕ} (τ : FramedShape) (k : Fin 5)
    (v : Fin m → Fin d → ℝ) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) : ℝ :=
  ∏ x : Factor τ, (sampleHermite d (degree τ k x)).eval
    (v (coordinate τ a s c i j x).1 (coordinate τ a s c i j x).2)

theorem termProduct_factor {d m : ℕ} (τ : FramedShape) (k : Fin 5)
    (v : Fin m → Fin d → ℝ) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) :
    termProduct τ k v a s c i j =
      τ.toShape.labelingWeight v s c *
        ∏ u : Fin 4, (sampleHermite d (extraDegree k u)).eval
          (v (extraCoordinate τ a c i j u).1 (extraCoordinate τ a c i j u).2) := by
  unfold termProduct
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

/-- The marker is literal source-label equality, a retained positive Hermite
factor, or a fresh-row coordinate collision other than the two leading pairs. -/
def Marked {d m : ℕ} (τ : FramedShape) (k : Fin 5) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) : Prop :=
  if k = 0 then a ∈ Set.range s else
  if k = 4 then a ∉ Set.range s ∧ (i ∈ Set.range c ∨ j ∈ Set.range c) ∧
    ¬boundaryPairMatch τ c i j else
  a ∉ Set.range s ∧ boundaryPairMatch τ c i j

noncomputable def coefficient (d : ℕ) (k : Fin 5) : ℝ :=
  if k = 2 ∨ k = 3 then 1 / (d : ℝ) else 1

/-- A fixed source labeling contributes exactly the five positive sectors. -/
theorem sum_marked_terms {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) :
    (∑ k : Fin 5, if Marked τ k a s c i j then
      coefficient d k * termProduct τ k v a s c i j else 0) =
      (if a ∈ Set.range s then interaction τ v a s c i j else 0) +
      (if a ∉ Set.range s ∧ boundaryPairMatch τ c i j then
        PairLinearization.pairRemainder d (v a i) (v a j) *
          τ.toShape.labelingWeight v s c else 0) +
      (if a ∉ Set.range s ∧ (i ∈ Set.range c ∨ j ∈ Set.range c) ∧
          ¬boundaryPairMatch τ c i j then interaction τ v a s c i j else 0) := by
  simp_rw [termProduct_factor]
  by_cases ha : a ∈ Set.range s <;>
    by_cases hp : boundaryPairMatch τ c i j <;>
    by_cases hc : i ∈ Set.range c ∨ j ∈ Set.range c <;>
    norm_num [Fin.sum_univ_succ, Marked, coefficient, extraDegree, extraCoordinate,
      Fin.prod_univ_four, ha, hp, hc, interaction, PairLinearization.pairRemainder] <;> ring_nf

noncomputable def positiveInitialSum {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        ∑ k : Fin 5, if Marked τ k a s c i j then
          coefficient d k * termProduct τ k v a s c i j else 0

private theorem sum_fresh_labels {n m : ℕ} (s : Fin n ↪ Fin m) (F : Fin m → ℝ) :
    (∑ a ∈ (Finset.univ.map s)ᶜ, F a) =
      ∑ a : Fin m, if a ∉ Set.range s then F a else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext a
  simp [Set.mem_range]

theorem boundaryPairRemainder_apply {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    boundaryPairRemainder τ v i j =
      ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
        ∑ c : Fin (τ.interior + 2) ↪ Fin d,
          if a ∉ Set.range s ∧ boundaryPairMatch τ c i j then
            PairLinearization.pairRemainder d (v a i) (v a j) *
              τ.toShape.labelingWeight v s c else 0 := by
  simp only [boundaryPairRemainder, ite_eq_right hij]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hp : boundaryPairMatch τ c i j
  · simp only [hp, ite_true, and_true]
    rw [Finset.sum_mul, sum_fresh_labels]
  · simp [hp]

/-- Exact finite marked Hermite expansion of the actual compensated matrix. -/
theorem compensatedWrapCollision_eq_marked_terms {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    compensatedWrapCollision τ v = positiveInitialSum τ v -
      ((τ.squares : ℝ) / (d : ℝ) ^ 2) •
        (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [compensatedWrapCollision, positiveInitialSum, repeatedSampleCollision,
      boundaryPairRemainder, otherFreshCoordinateCollision, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, ite_true,
      FramedShape.matrix_diag_eq_zero, add_zero, smul_zero, sub_zero]
  · simp only [compensatedWrapCollision, positiveInitialSum, repeatedSampleCollision,
      otherFreshCoordinateCollision, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.transpose_apply, ite_eq_right hij]
    rw [boundaryPairRemainder_apply τ v i j hij]
    simp_rw [sum_marked_terms]
    simp only [Finset.sum_add_distrib]

/-- The grammar supplies the actual four slots on every old source row. -/
theorem degreeFourRows_of_horizontalShape {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) : τ.DegreeFourRows := by
  obtain ⟨j, hj, ts, hp, rfl⟩ := hτ
  apply FramedShape.chain_degreeFourRows
  intro σ hσ
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hσ
  exact Cactus.encode_degreeFourRows _

/-- The two h₂/d sectors lose exactly two slots and retain one explicit
inverse-dimension factor. Every sector therefore has the same homogeneous
Gaussian normalization as a single additional sample row. -/
theorem total_degree_with_coefficient_of_rows (τ : FramedShape)
    (hrows : τ.DegreeFourRows) (k : Fin 5) :
    (∑ x : Factor τ, degree τ k x) +
      (if k = 2 ∨ k = 3 then 2 else 0) = 4 * (τ.squares + 1) := by
  have hrow (b : Fin τ.squares) :
      (∑ c : Fin (τ.interior + 2), τ.edge b c) = 4 := hrows b b.isLt
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change ((∑ b : Fin τ.squares, ∑ c : Fin (τ.interior + 2), τ.edge b c) +
    ∑ u : Fin 4, extraDegree k u) + _ = _
  simp_rw [hrow]
  fin_cases k <;> norm_num [extraDegree, Fin.sum_univ_succ] <;> omega

end EllipsoidFitting.Graph.InitialWrapHermite

end

/-! ## `hermite_wick` -/

section

/-!
# Exact numerical-coordinate Wick inputs for initial collision terms

Every original source factor and every retained root factor has its own
Hermite color.  Pairings are genuine colored involutions on the original
slots; numerical coordinate equality is imposed without assuming any
additional independence or any unproved collision count.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.InitialWrapHermite

/-- Restrict a literal factor's degree to its actual numeric coordinate. -/
def numericDegree {F : Type*} (r : F → ℕ) {d m : ℕ}
    (label : F → Fin m × Fin d) (q : Fin m × Fin d) (x : F) : ℕ :=
  if label x = q then r x else 0

abbrev NumericSlots {F : Type*} (r : F → ℕ) {d m : ℕ}
    (label : F → Fin m × Fin d) (q : Fin m × Fin d) :=
  Σ x : F, Fin (numericDegree r label q x)

abbrev NumericPairing {F : Type*} (r : F → ℕ) {d m : ℕ}
    (label : F → Fin m × Fin d) (q : Fin m × Fin d) :=
  Wick.Pairing (fun x : NumericSlots r label q => x.1)

/-- Exact Wick formula for the actual coordinate array of finite Hermite
factors, allowing all recorded collisions between those coordinates. -/
theorem integral_numeric_hermite_product {F : Type*} [Fintype F]
    {d m : ℕ} (r : F → ℕ) (label : F → Fin m × Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      (∏ x : F, (sampleHermite d (r x)).eval (v (label x).1 (label x).2))
        ∂gaussianSample d m) =
    ∏ q : Fin m × Fin d,
      (Nat.card (NumericPairing r label q) : ℝ) *
        (d : ℝ)⁻¹ ^ ((∑ x : F, numericDegree r label q x) / 2) := by
  rw [TraceWords.integral_labeled_product label
    (fun x z => (sampleHermite d (r x)).eval z)]
  apply Finset.prod_congr rfl
  intro q _
  have hprod (x : ℝ) :
      (∏ f : F, if label f = q then (sampleHermite d (r f)).eval x else 1) =
        ∏ f : F, (sampleHermite d (numericDegree r label q f)).eval x := by
    apply Finset.prod_congr rfl
    intro f _
    by_cases hf : label f = q <;> simp [numericDegree, hf]
  simp_rw [hprod]
  exact Wick.hermite_product_wick_expansion_fintype d (numericDegree r label q)

end EllipsoidFitting.Graph.InitialWrapHermite

end
