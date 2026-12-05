import graph.actual.wick_finite_label_realization
import graph.recovered
import graph.supported_wick_deficit_partition
import Mathlib.Data.List.OfFn
import graph.oriented.sector_eventual_mass

/-!
# Collision

This module collects the following parts, each in its own section:

- `collision_level_wick_bound`: Actual collision-level products transfer to the counted original Wick inputs
- `collision_norm_trace`: Alternating actual collision copies dominate their operator norm moment
-/

/-! ## `collision_level_wick_bound` -/

section

/-! # Actual collision-level products transfer to the counted original Wick inputs -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision
open Quantitative CorePhysical
open _root_.EllipsoidFitting.Graph.HorizontalJoin

/-- The actual reversed copies are a bijection of the entire supported
word before any absolute coefficient or pattern estimate is used. -/
theorem integral_trace_randomCollisionLevel_product_eq_original_words {c n d m : ℕ}
    (f : DerivationTree →₀ ℝ) (centered flip : Fin c → Bool) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i : Fin c => orientedMatrix (randomCollisionLevel f n (centered i) v) (flip i))).prod.trace
        ∂gaussianSample d m) =
      ∑ word : Fin (c*(n+2)) → f.support, (∏ j,f (word j).val) *
        (∫ v : Fin m → Fin d → ℝ,
          (List.ofFn (fun i : Fin c => orientedMatrix
            (headCollisionSectorMatrix (Cactus.encode (recoveredSource (fun a => (word a).val) flip i))
              (fun a => Cactus.encode (recoveredTail (fun a => (word a).val) flip i a))
                (centered i) v) (flip i))).prod.trace ∂gaussianSample d m) := by
  rw [integral_trace_randomCollisionLevel_product]
  apply Fintype.sum_equiv (orientedWordEquiv flip)
  intro word
  change (∏ i,∏ j,f (word i j).val)*_ = (∏ a,f (flattenOriented flip word a).val)*_
  rw [prod_flattenOriented flip word (fun a => f a.val)]
  congr 1
  have hrec (i : Fin c) (j : Fin (n+2)) :
      unflattenOriented flip (fun a => (flattenOriented flip word a).val) i j=(word i j).val := by
    change (flattenOriented flip word (finProdFinEquiv (i,if flip i then j.rev else j))).val=(word i j).val
    rw [flattenOriented_place]
    cases hf : flip i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev]
  simp only [orientedWordEquiv,Equiv.coe_fn_mk,recoveredSource,recoveredTail,hrec]

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision

end

/-! ## `collision_norm_trace` -/

section

/-! # Alternating actual collision copies dominate their operator norm moment -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision
open Quantitative HorizontalChainMoments

def alternatingFlip (r : ℕ) (i : Fin (2*r)) : Bool := decide (i.val % 2 = 1)

theorem product_alternatingMatrix {d : ℕ} (A : Mat d) (r : ℕ) :
    (List.ofFn (fun i : Fin (2*r) => orientedMatrix A (alternatingFlip r i))).prod =
      (A*A.transpose)^r := by
  rw [List.ofFn_mul',List.prod_flatten,List.map_ofFn]
  have he (i : Fin r) :
      (List.ofFn (fun j : Fin 2 => orientedMatrix A
        (alternatingFlip r ⟨2*i.val+j.val,by omega⟩))).prod = A*A.transpose := by
    simp [List.ofFn_succ,orientedMatrix,alternatingFlip,Nat.add_mod]
  simp only [Function.comp_def,he,List.ofFn_const,List.prod_replicate]

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision

end
