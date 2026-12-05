import graph.horizontal.varying_chain_moment_domination
import graph.norm.backtrack
import graph.overlap.dimension_bound
import graph.overlap.rough_count
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.native_mirrored_literal_mark
import graph.actual.wick_finite_label_realization
import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.block.peak_existence
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.trace.overlap
import graph.exact_covariance
import graph.coefficient_contraction
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.core.prefix_supported_streams
import graph.cycle_ownership
import graph.square.endpoint_balance
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.unrestricted_wick_pairing_count
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.cut.partition
import graph.finite.exceptional_count
import graph.partial_matching_contraction
import graph.regular.wick_partition
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import graph.core.square
import graph.core.circle
import graph.core.exceptional_encoding
import Mathlib.Data.Fintype.Vector
import graph.variance.seminorm
import Mathlib.Data.Finset.Sort
import graph.counting
import Mathlib.Algebra.Order.Chebyshev
import graph.proper.correction
import graph.sparse
import graph.critical.repeated_circle_completion
import graph.critical.zero_circle_root
import graph.parent_pairs
import Mathlib.Algebra.CharP.Two
import graph.block.closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import graph.defect_port_cut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import graph.exceptional.square_excess
import graph.minimal
import graph.critical.boundary

/-!
# Weighted tail

Variance-preserving moment comparison for the weighted norm tails
-/

/-! ## `weighted_tail_trace` -/

section

/-!
# Variance-preserving moment comparison for the weighted norm tails

The exact depletion coefficient is bounded before taking absolute values of
the tail coefficients.  Signed coefficients are first collected by graph
isomorphism.  Injective horizontal-chain labelings are then a subset of the
ordinary original-factor matrix-product labelings.  The resulting bound uses
one genuine base-matrix trace moment at the total original-factor order; it
does not pay the coefficient L1 norm once per tail factor.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalChainMoments

open Quantitative ProperRecursion OriginalEstimatesProof

theorem finite_sum_pow_eq_words {I : Type*} [Fintype I] {d : ℕ}
    (a : I → ℝ) (A : I → Mat d) (k : ℕ) :
    (∑ t, a t • A t)^k =
      ∑ word : Fin k → I, (∏ i, a (word i)) • (List.ofFn (fun i => A (word i))).prod := by
  classical
  have hp : (∑ t, a t • A t)^k =
      (List.ofFn (fun _ : Fin k => ∑ t, a t • A t)).prod := by
    simp only [List.ofFn_const, List.prod_replicate]
  have hsum := matrixProduct_sum (fun _ : Fin k => I)
    (fun _ t => a t • A t)
  rw [hp, hsum]
  simp_rw [matrixProduct_smul]

theorem integral_finite_sum_trace_pow_eq_words {I : Type*} [Fintype I] {d m : ℕ}
    (a : I → ℝ) (A : I → (Fin m → Fin d → ℝ) → Mat d)
    (hA : ∀ t i j, IsPolyFn (fun v => A t v i j)) (k : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, ((∑ t, a t • A t v)^k).trace ∂gaussianSample d m) =
      ∑ word : Fin k → I, (∏ i, a (word i)) *
        ∫ v : Fin m → Fin d → ℝ,
          (List.ofFn (fun i => A (word i) v)).prod.trace ∂gaussianSample d m := by
  simp_rw [finite_sum_pow_eq_words, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro word _
    exact ((matrixProduct_trace_isPolyFn (fun i => A (word i))
      (fun i => hA (word i))).smul _).integrable

theorem integral_graphProduct_trace_nonneg {d m k : ℕ} (τ : Fin k → BipartiteShape) :
    0 ≤ ∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i => (τ i).matrix v)).prod.trace ∂gaussianSample d m := by
  by_cases hk : k = 0
  · subst k
    simp
  · rw [integral_matrixProduct_trace_overlap τ (Nat.pos_of_ne_zero hk)]
    exact Finset.sum_nonneg (fun p _ => overlapWeight_nonneg d m p)

end HorizontalChainMoments

namespace HorizontalJoin

open Quantitative ProperRecursion FramedShape IsomorphismReduction HorizontalChainMoments

noncomputable def weightedHorizontalWord {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (weight : FramedShape → ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  wordSum f (fun ts => weight (chain (ts.map Cactus.encode)) •
    (chain (ts.map Cactus.encode)).toShape.matrix v) s

theorem weightedHorizontalWord_eq_sum {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (weight : FramedShape → ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) :
    weightedHorizontalWord f weight s v =
      ∑ tail : Fin s → f.support,
        ((∏ i, f (tail i).val) * weight (chain (List.ofFn (fun i => Cactus.encode (tail i).val)))) •
          (chain (List.ofFn (fun i => Cactus.encode (tail i).val))).toShape.matrix v := by
  simp only [weightedHorizontalWord, wordSum_eq_tuple, List.map_ofFn,
    Function.comp_def, mul_smul]

end HorizontalJoin
end EllipsoidFitting.Graph

end
