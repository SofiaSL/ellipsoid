import graph.exceptional.zero
import graph.coefficient_contraction
import graph.block.peak_existence
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.adjacent.deletion
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds

/-!
# Partial matching contraction

Actual partner propagation along nonexceptional coordinate edges
-/

/-! ## `partner_propagation` -/

section

/-!
# Actual partner propagation along nonexceptional coordinate edges

A nonzero scalar overlap repeats every active coordinate in a second block.
If both endpoint classes have only two block appearances, this common second
block is their unique partner. Thus their appearance-block sets coincide.
No partner map or decoder consistency is assumed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance partner_propagationFintype0 {ι : Type*} [Finite ι] (r : Setoid ι) :
    Fintype (Quotient r) := Fintype.ofFinite _

/-- Membership in the actual appearance set is witnessed by an occurrence
of that quotient class in the specified block. -/
theorem mem_appearanceBlocks_iff {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) (C : Quotient r) (i : Fin k) :
    i ∈ appearanceBlocks r block C ↔ ∃ a, block a = i ∧ Quotient.mk r a = C := by
  classical
  simp only [appearanceBlocks, Finset.mem_filter, Finset.mem_univ, true_and]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
