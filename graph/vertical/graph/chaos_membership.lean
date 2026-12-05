import graph.overlap.dimension_bound
import graph.overlap.rough_count
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.horizontal.stem_proper_expansion
import graph.variance.seminorm
import graph.vertical.gaussian.chaos_closure
import random_matrix.gaussian
import graph.hermite_geometry

/-!
# Chaos membership

This module collects the following parts, each in its own section:

- `degree_slices`
- `chaos_membership`
-/

/-! ## `degree_slices` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HomogeneousSourceSlices
open Quantitative ProperRecursion Cactus IsomorphismReduction HorizontalStemExpansion HorizontalSpaceSupport

/-- The actual original source slice is indexed by its square count.
For a proper horizontal source that is one quarter of its Fourier degree. -/
noncomputable def framedSquareSlice (H : FramedCombination) (n : ℕ) : FramedCombination :=
  by classical exact H.filter (fun τ=>τ.squares=n)

end EllipsoidFitting.Graph.HomogeneousSourceSlices

end

/-! ## `chaos_membership` -/

section

open Polynomial Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.GaussianGraphChaos
open GaussianMehler Quantitative

/-- The original graph degrees, extended by zero at every unused actual
sample-coordinate label. Injectivity preserves each occupied degree. -/
noncomputable def extendDegree {I σ : Type*} (label : I ↪ σ) (n : I → ℕ) : σ → ℕ :=
  Function.extend label n (fun _ => 0)

@[simp] theorem extendDegree_apply {I σ : Type*} (label : I ↪ σ) (n : I → ℕ) (i : I) :
    extendDegree label n (label i) = n i := label.injective.extend_apply n (fun _ => 0) i

theorem extendDegree_of_notMem_range {I σ : Type*} (label : I ↪ σ) (n : I → ℕ)
    (i : σ) (hi : i ∉ Set.range label) : extendDegree label n i = 0 :=
  Function.extend_apply' n (fun _ => 0) i hi

theorem extendDegree_sum {I σ : Type*} [Fintype I] [Fintype σ]
    (label : I ↪ σ) (n : I → ℕ) :
    (∑ i : σ, extendDegree label n i) = ∑ i : I, n i := by
  have hz (i : σ) (_hi : i ∈ (Finset.univ : Finset σ))
      (hnot : i ∉ (Finset.univ : Finset I).map label) : extendDegree label n i = 0 := by
    apply extendDegree_of_notMem_range
    rintro ⟨a, ha⟩
    exact hnot (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)
  calc
    _ = ∑ i ∈ (Finset.univ : Finset I).map label, extendDegree label n i :=
      (Finset.sum_subset (Finset.subset_univ _) hz).symm
    _ = _ := by rw [Finset.sum_map]; simp only [extendDegree_apply]

/-- The tensor on all actual coordinates is exactly the original
injectively labeled Hermite product; unused coordinates contribute 1. -/
theorem hermiteTensorPolynomial_extendDegree {I σ : Type*} [Fintype I] [Fintype σ]
    (d : ℕ) (label : I ↪ σ) (n : I → ℕ) :
    hermiteTensorPolynomial d (extendDegree label n) =
      ∏ i : I, aeval (MvPolynomial.X (label i) : MvPolynomial σ ℝ) (sampleHermite d (n i)) := by
  have hz (i : σ) (_hi : i ∈ (Finset.univ : Finset σ))
      (hnot : i ∉ (Finset.univ : Finset I).map label) :
      aeval (MvPolynomial.X i : MvPolynomial σ ℝ)
        (sampleHermite d (extendDegree label n i)) = 1 := by
    have hi : i ∉ Set.range label := by
      rintro ⟨a, ha⟩
      exact hnot (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)
    rw [extendDegree_of_notMem_range label n i hi, sampleHermite_zero, map_one]
  unfold hermiteTensorPolynomial
  calc
    _ = ∏ i ∈ (Finset.univ : Finset I).map label,
        aeval (MvPolynomial.X i : MvPolynomial σ ℝ)
          (sampleHermite d (extendDegree label n i)) :=
      (Finset.prod_subset (Finset.subset_univ _) hz).symm
    _ = _ := by rw [Finset.prod_map]; simp only [extendDegree_apply]

theorem injective_hermite_product_mem_chaosSubmodule
    {I σ : Type*} [Fintype I] [Fintype σ]
    (d : ℕ) (label : I ↪ σ) (n : I → ℕ) :
    (∏ i : I, aeval (MvPolynomial.X (label i) : MvPolynomial σ ℝ) (sampleHermite d (n i))) ∈
      chaosSubmodule d (∑ i : I, n i) := by
  rw [← hermiteTensorPolynomial_extendDegree d label n]
  simpa only [extendDegree_sum] using hermiteTensor_mem_chaosSubmodule d (extendDegree label n)

/-- Literal natural Fourier degree of the original graph, with no
regularity or proper-source assumption. -/
noncomputable def graphChaosDegree (τ : BipartiteShape) : ℕ :=
  ∑ a : Fin τ.squares, ∑ b : Fin τ.circles, τ.index a b

theorem labelingPolynomial_mem_chaosSubmodule (τ : BipartiteShape) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    (∏ a : Fin τ.squares, ∏ b : Fin τ.circles,
      aeval (MvPolynomial.X (s a, c b) : MvPolynomial (Fin m × Fin d) ℝ)
        (sampleHermite d (τ.index a b))) ∈ chaosSubmodule d (graphChaosDegree τ) := by
  let label : (Fin τ.squares × Fin τ.circles) ↪ (Fin m × Fin d) :=
    ⟨fun x => (s x.1, c x.2), fun x y h =>
      Prod.ext (s.injective (congrArg Prod.fst h)) (c.injective (congrArg Prod.snd h))⟩
  have hlabel (a : Fin τ.squares) (b : Fin τ.circles) : label (a, b) = (s a, c b) := rfl
  have h := injective_hermite_product_mem_chaosSubmodule d label (fun x => τ.index x.1 x.2)
  simpa only [Fintype.prod_prod_type, Fintype.sum_prod_type, graphChaosDegree, hlabel] using h

/-- Every actual graph matrix entry belongs to its exact finite Gaussian
chaos. All original injective row/coordinate labels are retained. -/
theorem matrixPolynomial_mem_chaosSubmodule (τ : BipartiteShape) (d m : ℕ) (i j : Fin d) :
    τ.matrixPolynomial d m i j ∈ chaosSubmodule d (graphChaosDegree τ) := by
  unfold BipartiteShape.matrixPolynomial
  apply Submodule.sum_mem
  intro s _
  apply Submodule.sum_mem
  intro c _
  split_ifs
  · exact labelingPolynomial_mem_chaosSubmodule τ s c
  · exact Submodule.zero_mem _

end EllipsoidFitting.Graph.GaussianGraphChaos

end
