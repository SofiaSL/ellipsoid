import graph.positive.rank_one_inverse_error
import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.block.peak_existence
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.coefficient_contraction
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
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
import graph.oriented.supported_word_equiv
import graph.horizontal.varying_chain_moment_domination

/-!
# Wick finite label realization

This module collects the following parts, each in its own section:

- `collision_level_product`: Actual signed collision-level products retain their native word expansion
- `wick_finite_label_realization`: A nonzero true Wick label factor has an actual finite labeling
-/

/-! ## `collision_level_product` -/

section

/-! # Actual signed collision-level products retain their native word expansion -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision
open Quantitative HorizontalChainMoments
open _root_.EllipsoidFitting.Graph.HorizontalJoin

theorem orientedMatrix_smul {d : ℕ} (A : Mat d) (a : ℝ) (flip : Bool) :
    orientedMatrix (a • A) flip = a • orientedMatrix A flip := by
  cases flip <;> simp only [orientedMatrix,Bool.false_eq_true,ite_true,ite_false,Matrix.transpose_smul]

theorem orientedMatrix_sum {ι : Type*} {d : ℕ} (s : Finset ι) (A : ι → Mat d) (flip : Bool) :
    orientedMatrix (∑ i ∈ s,A i) flip = ∑ i ∈ s,orientedMatrix (A i) flip := by
  cases flip <;> simp only [orientedMatrix,Bool.false_eq_true,ite_true,ite_false,Matrix.transpose_sum]

theorem native_oriented_sector_isPolyFn {c n d m : ℕ}
    (word : Fin c → Fin (n+2) → DerivationTree) (centered flip : Fin c → Bool)
    (a : Fin c) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      orientedMatrix (headCollisionSectorMatrix (Cactus.encode (word a 0))
        (fun b => Cactus.encode (word a b.succ)) (centered a) v) (flip a) i j) := by
  cases hf : flip a <;> simp only [orientedMatrix,Bool.false_eq_true,ite_true,ite_false,Matrix.transpose_apply]
  · exact encoded_headCollisionSectorMatrix_isPolyFn _ _ _ _ _
  · exact encoded_headCollisionSectorMatrix_isPolyFn _ _ _ _ _

/-- The signed supported word coefficient is kept intact until all actual
native sector products have been integrated. -/
theorem integral_trace_randomCollisionLevel_product {c n d m : ℕ}
    (f : DerivationTree →₀ ℝ) (centered flip : Fin c → Bool) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i : Fin c => orientedMatrix (randomCollisionLevel f n (centered i) v) (flip i))).prod.trace
        ∂gaussianSample d m) =
      ∑ word : Fin c → Fin (n+2) → f.support,
        (∏ i,∏ j,f (word i j).val) *
          (∫ v : Fin m → Fin d → ℝ,
            (List.ofFn (fun i : Fin c => orientedMatrix
              (headCollisionSectorMatrix (Cactus.encode (word i 0).val)
                (fun a => Cactus.encode (word i a.succ).val) (centered i) v) (flip i))).prod.trace
              ∂gaussianSample d m) := by
  have hexp (v : Fin m → Fin d → ℝ) :
      (List.ofFn (fun i : Fin c => orientedMatrix (randomCollisionLevel f n (centered i) v) (flip i))).prod.trace =
      ∑ word : Fin c → Fin (n+2) → f.support,
        (∏ i,∏ j,f (word i j).val) *
          (List.ofFn (fun i : Fin c => orientedMatrix
            (headCollisionSectorMatrix (Cactus.encode (word i 0).val)
              (fun a => Cactus.encode (word i a.succ).val) (centered i) v) (flip i))).prod.trace := by
    simp_rw [randomCollisionLevel_eq_supported_words,orientedMatrix_sum,orientedMatrix_smul]
    rw [matrixProduct_sum,Matrix.trace_sum]
    simp only [matrixProduct_smul,Matrix.trace_smul,smul_eq_mul]
  simp_rw [hexp]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro word _
    exact integral_const_mul _ _
  · intro word _
    exact ((matrixProduct_trace_isPolyFn _
      (native_oriented_sector_isPolyFn (fun i j => (word i j).val) centered flip)).integrable).const_mul _

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision

end

/-! ## `wick_finite_label_realization` -/

section

/-! # A nonzero true Wick label factor has an actual finite labeling -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The exact descending factorials construct the actual label pools.
Patterns with too many classes contribute zero and require no geometry. -/
theorem exists_actual_labeling_of_wick_label_factor_ne_zero {k d m : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (h : actualWickLabelFactor ts d m p ≠ 0) :
    ∃ l : TraceOccurrenceLabeling (Shapes ts) d m,l.pattern=p := by
  classical
  unfold actualWickLabelFactor at h
  have hab := (mul_ne_zero_iff.mp h).1
  have hsR := (mul_ne_zero_iff.mp hab).1
  have hcR := (mul_ne_zero_iff.mp hab).2
  have hsN : m.descFactorial (Nat.card (Quotient p.square)) ≠ 0 := by exact_mod_cast hsR
  have hcN : d.descFactorial (Nat.card (Quotient p.circle)) ≠ 0 := by exact_mod_cast hcR
  let : Fintype (Quotient p.square) := Fintype.ofFinite _
  let : Fintype (Quotient p.circle) := Fintype.ofFinite _
  let : Fintype (Quotient p.square ↪ Fin m) := Fintype.ofFinite _
  let : Fintype (Quotient p.circle ↪ Fin d) := Fintype.ofFinite _
  have hs : Fintype.card (Quotient p.square ↪ Fin m) ≠ 0 := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin]
    simpa only [Nat.card_eq_fintype_card] using hsN
  have hc : Fintype.card (Quotient p.circle ↪ Fin d) ≠ 0 := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin]
    simpa only [Nat.card_eq_fintype_card] using hcN
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hs)
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hc)
  exact ⟨p.ofClassLabels s c,p.ofClassLabels_pattern s c⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
