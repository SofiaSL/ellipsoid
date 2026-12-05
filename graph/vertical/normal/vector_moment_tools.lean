import graph.vertical.normal.occupied
import graph.vertical.signed_normal_occupied_high_moment
import graph.horizontal.stem_proper_expansion
import graph.vertical.finite.forcing_eventual

/-!
# Vector moment tools

This module collects the following parts, each in its own section:

- `source_transport`
- `source_hilbert_moment`
- `vector_moment_tools`
-/

/-! ## `source_transport` -/

section

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  HorizontalSpaceSupport HorizontalStemExpansion HomogeneousSourceSlices
  MPInsertion.GaussianIBP GaussianGraphChaos GaussianMehler GaussianPolynomialEnergy

variable {d m : ℕ}

def sourceDepthCost : Option ℕ → ℕ
  | none => 0
  | some r => r + 1

def sourceShape : Option ℕ → FramedShape → FramedShape
  | none, τ => τ
  | some r, τ => FramedShape.stem r τ.wrap

noncomputable def sourceMap (H : FramedCombination) (depth : Option ℕ) : FramedCombination :=
  Finsupp.mapDomain (sourceShape depth) H

noncomputable def normalSourceLinear (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    FramedCombination →ₗ[ℝ] (Fin m → ℝ) :=
  Finsupp.linearCombination ℝ (fun τ => normalOccupiedSampleWeight (sourceShape depth τ) v)

theorem normalSourceLinear_map (H : FramedCombination) (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    normalSourceLinear v depth H = signedNormalOccupiedSampleWeight (sourceMap H depth) v := by
  rw [signedNormalWeight_eq_sum]
  change _ = Finsupp.linearCombination ℝ (fun τ => normalOccupiedSampleWeight τ v) (sourceMap H depth)
  rw [sourceMap, Finsupp.linearCombination_mapDomain]
  rfl

@[simp] theorem normalSourceLinear_none (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    normalSourceLinear v none H = signedNormalOccupiedSampleWeight H v := by
  rw [signedNormalWeight_eq_sum]
  rfl

@[simp] theorem normalSourceLinear_some (H : FramedCombination) (v : Fin m → Fin d → ℝ) (r : ℕ) :
    normalSourceLinear v (some r) H = normalStemSampleWeight H v r := rfl

@[simp] theorem sourceMap_none (H : FramedCombination) : sourceMap H none = H := by
  change Finsupp.mapDomain id H = H
  exact Finsupp.mapDomain_id

theorem evaluate_sourceMap_some (H : FramedCombination) (v : Fin m → Fin d → ℝ) (r : ℕ) :
    evaluateFramed v (sourceMap H (some r)) = horizontalStem H v r := by
  unfold sourceMap evaluateFramed
  rw [Finsupp.linearCombination_mapDomain]
  rfl

theorem sourceMap_degreeFourRows (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (depth : Option ℕ) :
    ∀ σ ∈ (sourceMap H depth).support, σ.DegreeFourRows := by
  intro σ hσ
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
  have hh := InitialWrapHermite.degreeFourRows_of_horizontalShape (hH τ hτ)
  cases depth with
  | none => exact hh
  | some r => exact FramedShape.stem_degreeFourRows r (FramedShape.wrap_degreeFourRows hh)

theorem sourceMap_squares (H : FramedCombination) (n : ℕ)
    (hH : ∀ τ ∈ H.support, τ.squares = n) (depth : Option ℕ) :
    ∀ σ ∈ (sourceMap H depth).support, σ.squares = n + sourceDepthCost depth := by
  intro σ hσ
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
  have hh := hH τ hτ
  cases depth with
  | none => simpa only [sourceShape, sourceDepthCost, Nat.add_zero] using hh
  | some r =>
    change (FramedShape.stem r τ.wrap).squares = n + (r + 1)
    rw [FramedShape.stem_squares]
    change r + (τ.squares + 1) = _
    omega

theorem framedPolynomial_mem_chaos_of_rows_squares (H : FramedCombination)
    (hrow : ∀ τ ∈ H.support, τ.DegreeFourRows) (n : ℕ)
    (hsq : ∀ τ ∈ H.support, τ.squares = n) (i j : Fin d) :
    framedPolynomial d m H i j ∈ chaosSubmodule d (4 * n) := by
  simp only [framedPolynomial, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply]
  apply Submodule.sum_mem
  intro τ hτ
  apply Submodule.smul_mem
  have hh := matrixPolynomial_mem_chaosSubmodule τ.toShape d m i j
  rw [degreeFourRows_graphChaosDegree τ (hrow τ hτ), hsq τ hτ] at hh
  exact hh

theorem sourceMap_squareSlice_chaos (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (n : ℕ) (depth : Option ℕ) (i j : Fin d) :
    framedPolynomial d m (sourceMap (framedSquareSlice H n) depth) i j ∈
      chaosSubmodule d (4 * (n + sourceDepthCost depth)) := by
  apply framedPolynomial_mem_chaos_of_rows_squares
  · exact sourceMap_degreeFourRows _
      (fun τ hτ => hH τ (framedSquareSlice_support_subset H n hτ)) depth
  · apply sourceMap_squares
    intro τ hτ
    exact (Finset.mem_filter.mp hτ).2

theorem normalSourceLinear_sum_slices (H : FramedCombination) (S : ℕ)
    (hS : ∀ τ ∈ H.support, τ.squares ≤ S)
    (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    normalSourceLinear v depth H =
      ∑ n ∈ Finset.range (S + 1), normalSourceLinear v depth (framedSquareSlice H n) := by
  rw [← map_sum, sum_framedSquareSlice H S hS]

theorem sourceMap_normal_moment_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ)
    (n : ℕ) (depth : Option ℕ) (hd : 0 < d) (q : ℕ) :
    (∫ v : Fin m → Fin d → ℝ,
      (normalSourceLinear v depth (framedSquareSlice H n) ⬝ᵥ
        normalSourceLinear v depth (framedSquareSlice H n)) ^ q ∂gaussianSample d m) ≤
      (128 * (q : ℝ) ^ 3 * (4 * (n + sourceDepthCost depth : ℕ) + 3 : ℝ) ^ 4 / (d : ℝ) ^ 2) ^ q *
        ∫ v : Fin m → Fin d → ℝ,
          frobInner (evaluateFramed v (sourceMap (framedSquareSlice H n) depth))
            (evaluateFramed v (sourceMap (framedSquareSlice H n) depth)) ^ q ∂gaussianSample d m := by
  have hrow := sourceMap_degreeFourRows (framedSquareSlice H n)
    (fun τ hτ => hH τ (framedSquareSlice_support_subset H n hτ)) depth
  have hh := signedNormalOccupied_energy_moment_le (m := m) (sourceMap (framedSquareSlice H n) depth)
    hrow (4 * (n + sourceDepthCost depth))
    (fun i j => sourceMap_squareSlice_chaos (m := m) H hH n depth i j) hd q
  simpa only [normalSourceLinear_map, expectation, LinearMap.coe_mk, AddHom.coe_mk,
    map_pow, map_sum, map_mul, signedNormalOccupiedEnergyPolynomial,
    signedNormalOccupiedPolynomial, signedNormalOccupiedSampleWeight, normalOccupiedSampleWeight,
    MvPolynomial.smul_eval, smul_eq_mul, dotProduct, frobInner_eq_sum,
    framedPolynomial_eval, pow_two, Nat.cast_mul, Nat.cast_ofNat] using hh

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `vector_moment_tools` -/

section

open Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied

variable {m : ℕ}

theorem vector_sum_energy_le {I : Type*} (s : Finset I) (w : I → Fin m → ℝ) :
    (∑ i ∈ s, w i) ⬝ᵥ (∑ i ∈ s, w i) ≤
      (s.card : ℝ) * ∑ i ∈ s, w i ⬝ᵥ w i := by
  have hp (r : Fin m) : (∑ i ∈ s, w i r) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (w i r) ^ 2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => w i r) (fun _ => (1 : ℝ))
    simpa only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm] using hh
  calc
    _ = ∑ r : Fin m, (∑ i ∈ s, w i r) ^ 2 := by simp only [dotProduct, Finset.sum_apply, pow_two]
    _ ≤ ∑ r : Fin m, (s.card : ℝ) * ∑ i ∈ s, (w i r) ^ 2 := Finset.sum_le_sum (fun r _ => hp r)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [dotProduct, pow_two]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
