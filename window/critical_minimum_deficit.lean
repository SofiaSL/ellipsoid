import window.critical_horizontal_short_first
import graph.critical.zero_circle_root
import graph.core.circle
import graph.core.square
import graph.block.closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import graph.exceptional.zero
import graph.cut.partition
import graph.cycle_ownership
import graph.regular.wick_partition
import graph.square.endpoint_balance
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.core.exceptional_encoding
import graph.critical.repeated_circle_completion

/-!
# Critical minimum deficit

Two signed sums at the first random collision
-/

/-! ## `critical_first_deficits` -/

section

/-! # Two signed sums at the first random collision

At even trace order 2q, every surviving diagram has dimension deficit at least
q. Once its excess pays the counting cost, its absolute contribution has a
summable bound. The two other contributions retain the signs from the actual
calibrated coefficients and the centering restrictions. -/

open MeasureTheory Matrix Filter Topology
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof CorePhysical
  HorizontalJoin ActualMixedCollision HorizontalChainMoments

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- One term in the actual Gaussian expansion at trace order 2q. -/
noncomputable def signedCollisionTerm {q n : ℕ} (d m : ℕ) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2))) : ℝ :=
  let flip := alternatingFlip q
  if recoveredPatternSector X.trees C flip X.pattern ∧
    Disjoint (uniformBlockMarks (fun i => if C i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) X.witness)
  then (∏ i, f (X.trees i))*actualWickLabelFactor X.trees d m X.pattern else 0

private theorem deficit_of_nonzero {q n d m : ℕ} (hd : 0< d) (f : DerivationTree →₀ ℝ)
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (h : signedCollisionTerm d m C X ≠ 0) : (q:ℤ) ≤ dimensionDeficit X.trees X.pattern := by
  dsimp only [signedCollisionTerm] at h
  split_ifs at h with hs
  · exact survivor_deficit hd f X C (alternatingFlip q) hs.1 hs.2 (right_ne_zero_of_mul h)
  · exact False.elim (h rfl)

end EllipsoidFitting.Window.ShortCollision

end
