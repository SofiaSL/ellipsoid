import graph.cactus_separator
import graph.square.tree
import graph.local_group_support_code
import graph.embedded_chain

/-!
# Cycle ownership

The actual two-plus-two Fourier-slot partition at a cactus square
-/

/-! ## `fourier_row_partition` -/

section

/-!
# The actual two-plus-two Fourier-slot partition at a cactus square

The parent side of a square contains exactly two distinct index-one
incidences. The descendant side contains two Fourier slots as well, including
the two distinct slots of a repeated index-two incidence. Thus the local star
counts in `four_slot_count` apply to the actual slot partition once a cut
isomorphism is known to preserve it. No such global preservation is assumed or
asserted here.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BipartiteShape

/-- Distinct Fourier half-edge slots incident to one square vertex. -/
abbrev RowSlot (τ : BipartiteShape) (a : Fin τ.squares) :=
  Σ c : Fin τ.circles, Fin (τ.index a c)

end EllipsoidFitting.Graph.BipartiteShape

end
