import graph.seeded_quartic_row_map_count
import graph.matching.fiber_uncut_row_label
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Paired cover code injective

This module collects the following parts, each in its own section:

- `matching_row_extension`: Whole quartic-row extension in the original slot space
- `paired_cover_frontier`: The literal physical-circle frontier of visited rows
-/

/-! ## `matching_row_extension` -/

section

/-! # Whole quartic-row extension in the original slot space

Only the two selected physical fibers have four slots. Every other row,
including genuine six/eight-slot roots, remains arbitrary. The fiber map
is computed from the actual involution and actual row charts.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
variable {X R : Type*}

noncomputable def quarticRowPortShift (p : QuarticRowPort) : Equiv.Perm QuarticRowPort:=
  Equiv.prodCongr (Equiv.swap (0 : Fin 2) p.1) (Equiv.swap (0 : Fin 2) p.2)

@[simp] theorem quarticRowPortShift_zero (p : QuarticRowPort) : quarticRowPortShift p (0,0)=p:=by
  simp [quarticRowPortShift]

theorem quarticRowPortShift_flip (p u : QuarticRowPort) :
    quarticRowPortShift p (quarticRowPortFlip u)=quarticRowPortFlip (quarticRowPortShift p u):=by
  rcases p with ⟨a,b⟩
  rcases u with ⟨c,d⟩
  apply Prod.ext
  · rfl
  · fin_cases b <;> fin_cases d <;> simp [quarticRowPortShift,quarticRowPortFlip]

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `paired_cover_frontier` -/

section

/-! # The literal physical-circle frontier of visited rows

The exploration uses the full original circle matching, including ports
meeting recorded bad rows. An empty frontier means each physical row
component is either entirely visited or entirely unvisited.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber FiniteIncidence
variable {X R : Type*} [Fintype X] [Fintype R]

noncomputable local instance pairedCoverImageQuotientFintype (r : Setoid R) : Fintype (Quotient r):=
  Fintype.ofFinite _

end EllipsoidFitting.Graph.MatchingEdges

end
