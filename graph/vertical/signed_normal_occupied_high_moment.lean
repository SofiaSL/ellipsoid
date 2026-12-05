import graph.vertical.graph.chaos_membership
import graph.centered.semicircle
import graph.horizontal.initial_collision_decomposition
import graph.vertical.gaussian.pair_collision_probability
import graph.original.estimates_budgets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import graph.vertical.normal.occupied_high_moment
import graph.vertical.initial.hermite_wick

/-!
# Signed normal occupied high moment

This module collects the following parts, each in its own section:

- `framed_degree_chaos`
- `framed_slice_symmetry`
- `leverage_probability_scales`
- `rh_slow_rate_envelope`
- `signed_normal_occupied_high_moment`
-/

/-! ## `framed_degree_chaos` -/

section

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HomogeneousSourceSlices
open Quantitative ProperRecursion HorizontalSpaceSupport GaussianGraphChaos GaussianMehler
open OriginalEstimatesProof

@[simp] theorem framedSquareSlice_support (H : FramedCombination) (n : ℕ) :
    (framedSquareSlice H n).support=H.support.filter (fun τ=>τ.squares=n) := rfl

theorem framedSquareSlice_support_subset (H : FramedCombination) (n : ℕ) :
    (framedSquareSlice H n).support⊆H.support := Finset.filter_subset _ _

theorem sum_framedSquareSlice (H : FramedCombination) (S : ℕ)
    (hS : ∀τ∈H.support,τ.squares≤ S) :
    (∑n∈Finset.range (S+1),framedSquareSlice H n)=H := by
  ext τ
  change (Finsupp.applyAddHom τ) (∑n∈Finset.range (S+1),framedSquareSlice H n)=H τ
  rw [map_sum]
  change (∑n∈Finset.range (S+1),framedSquareSlice H n τ)=H τ
  simp only [framedSquareSlice,Finsupp.filter_apply]
  by_cases hτ : τ∈H.support
  · have h:=hS τ hτ
    simp [Finset.mem_range,h,eq_comm]
  · simp only [Finsupp.notMem_support_iff.mp hτ,ite_self,Finset.sum_const_zero]

end EllipsoidFitting.Graph.HomogeneousSourceSlices

end

/-! ## `framed_slice_symmetry` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HomogeneousSourceSlices
open Quantitative HorizontalSourceMoments ProperRecursion

/-- Selecting a homogeneous sector is exactly a bounded scalar weight on
its original framed coefficients. -/
theorem framedSquareSlice_eq_weightedSourceCombination (H : FramedCombination) (n : ℕ) :
    framedSquareSlice H n=
      weightedSourceCombination (fun τ=>if τ.squares=n then 1 else 0) H := by
  unfold framedSquareSlice weightedSourceCombination
  rw [Finsupp.filter_eq_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro τ hτ
  by_cases h : τ.squares=n <;> simp [h]

end EllipsoidFitting.Graph.HomogeneousSourceSlices

end

/-! ## `signed_normal_occupied_high_moment` -/

section

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianCreationMoment GaussianGraphChaos GaussianMehler
open Quantitative ProperRecursion OriginalEstimatesProof HomogeneousSourceSlices HorizontalSpaceSupport

variable {d m : ℕ}

/-- A linear contraction of the entire original matrix source, before any
coefficient is replaced by its absolute value. -/
noncomputable def tripleRowGradient (r : Fin m) :
    (Fin d × Fin d → SamplePoly d m) →ₗ[ℝ] SamplePoly d m where
  toFun K := divergencePolynomial d (rowThirdField K) (r, PUnit.unit)
  map_add' K L := by
    simp only [rowThirdField_divergence, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c K := by
    simp only [rowThirdField_divergence, Pi.smul_apply, Derivation.map_smul,
      map_smul, Finset.smul_sum, RingHom.id_apply]

noncomputable def signedNormalOccupiedPolynomial (H : FramedCombination) (r : Fin m) : SamplePoly d m :=
  ∑ τ ∈ H.support, H τ • sourceNormalOccupiedPolynomial τ r

noncomputable def signedNormalOccupiedEnergyPolynomial (H : FramedCombination) : SamplePoly d m :=
  ∑ r : Fin m, signedNormalOccupiedPolynomial H r ^ 2

noncomputable def signedNormalOccupiedSampleWeight (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  fun r => ∑ τ ∈ H.support, H τ * normalOccupiedSampleWeight τ v r

theorem framedPolynomial_as_sum (H : FramedCombination) :
    (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2) =
      ∑ τ ∈ H.support, H τ • (fun ij : Fin d × Fin d => τ.toShape.matrixPolynomial d m ij.1 ij.2) := by
  funext ij
  simp only [framedPolynomial, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply]

/-- The exact occupied identity is summed linearly over the original signed
source. This retains all same-degree cancellations in the input matrix. -/
theorem signedNormalOccupied_eq_tripleRowGradient (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, τ.DegreeFourRows) (r : Fin m) :
    tripleRowGradient (d := d) r
      (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2) =
      (4 : ℝ) • signedNormalOccupiedPolynomial H r := by
  rw [framedPolynomial_as_sum, map_sum]
  simp only [map_smul]
  calc
    _ = ∑ τ ∈ H.support, H τ • ((4 : ℝ) • sourceNormalOccupiedPolynomial τ r) := by
      apply Finset.sum_congr rfl
      intro τ hτ
      congr 1
      change divergencePolynomial d
        (rowThirdField (fun ij : Fin d × Fin d => τ.toShape.matrixPolynomial d m ij.1 ij.2))
        (r, PUnit.unit) = _
      rw [rowThirdField_divergence]
      exact (normalOccupied_eq_triple_creation_gradient τ (hH τ hτ) r).symm
    _ = _ := by
      simp only [signedNormalOccupiedPolynomial, Finset.smul_sum, smul_smul, mul_comm]

theorem rowThirdField_energy_eq_signedNormalOccupied (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, τ.DegreeFourRows) :
    divergenceEnergyPolynomial d
      (rowThirdField (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2)) =
      (16 : ℝ) • signedNormalOccupiedEnergyPolynomial (d := d) (m := m) H := by
  simp only [divergenceEnergyPolynomial, Fintype.sum_prod_type, Fintype.sum_unique,
    signedNormalOccupiedEnergyPolynomial, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  change (tripleRowGradient r (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2)) ^ 2 = _
  rw [signedNormalOccupied_eq_tripleRowGradient H hH r]
  norm_num [_root_.smul_pow]

/-- Any genuinely homogeneous signed original source satisfies the occupied
high-moment bound in terms of its complete signed matrix, not its L1 norm. -/
theorem signedNormalOccupied_energy_moment_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, τ.DegreeFourRows) (D : ℕ)
    (hchaos : ∀ i j : Fin d, framedPolynomial d m H i j ∈ chaosSubmodule d D)
    (hd : 0 < d) (q : ℕ) :
    expectation d m (signedNormalOccupiedEnergyPolynomial H ^ q) ≤
      (128 * (q : ℝ) ^ 3 * (D + 3 : ℝ) ^ 4 / (d : ℝ) ^ 2) ^ q *
        expectation d m ((∑ i : Fin d, ∑ j : Fin d, framedPolynomial d m H i j ^ 2) ^ q) := by
  let K : Fin d × Fin d → SamplePoly d m := fun ij => framedPolynomial d m H ij.1 ij.2
  have hh := rowTripleCreation_gradient_moment_le hd D K (fun ij => hchaos ij.1 ij.2) q
  rw [show divergenceEnergyPolynomial d (rowThirdField K) =
      (16 : ℝ) • signedNormalOccupiedEnergyPolynomial (d := d) (m := m) H from
      rowThirdField_energy_eq_signedNormalOccupied H hH, _root_.smul_pow, map_smul] at hh
  simp only [smul_eq_mul] at hh
  have hcoef : 2048 * (q : ℝ) ^ 3 * (D + 3 : ℝ) ^ 4 / (d : ℝ) ^ 2 =
      16 * (128 * (q : ℝ) ^ 3 * (D + 3 : ℝ) ^ 4 / (d : ℝ) ^ 2) := by ring
  simp only [hilbertEnergyPolynomial, Fintype.sum_prod_type, K] at hh
  rw [hcoef, mul_pow, mul_assoc] at hh
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 16 ^ q)).mp hh

theorem integrable_signedNormalOccupied_energy_pow (H : FramedCombination) (q : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      (signedNormalOccupiedSampleWeight H v ⬝ᵥ signedNormalOccupiedSampleWeight H v) ^ q)
      (gaussianSample d m) := by
  apply IsPolyFn.integrable
  refine ⟨signedNormalOccupiedEnergyPolynomial (d := d) (m := m) H ^ q, fun v => ?_⟩
  simp only [signedNormalOccupiedEnergyPolynomial, signedNormalOccupiedPolynomial,
    signedNormalOccupiedSampleWeight, normalOccupiedSampleWeight, map_pow, map_sum,
    map_mul, MvPolynomial.smul_eval, dotProduct, pow_two]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
