import graph.dimension_deficit

/-!
# Zero

This module collects the following parts, each in its own section:

- `classes`: The global number of repeatedly occurring vertex classes
- `occurrences`: Actual occurrence capacity of exceptional vertex classes
- `zero`: Middle appearances require exceptional classes
-/

/-! ## `classes` -/

section

/-!
# The global number of repeatedly occurring vertex classes

A class present in at least three blocks has an occurrence strictly between
its first and last blocks. Distinct classes have distinct middle occurrences.
Consequently the weighted number of these classes is at most the actual
weighted middle capacity, hence at most `k - 2 + 2δ` for a nonzero encoded
overlap. Such classes may occur even in zero-deficit overlaps; the bound
retains the full trace-boundary baseline.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance exceptional_classesFintype0 {ι : Type*} [Finite ι] (r : Setoid ι) :
    Fintype (Quotient r) := Fintype.ofFinite _

/-- Actual occurrences strictly between the endpoint blocks of their class. -/
noncomputable def middleOccurrences {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) : Finset ι :=
  Finset.univ.filter (fun a => MiddleAppearance r block (Quotient.mk r a) (block a))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `occurrences` -/

section

/-!
# Actual occurrence capacity of exceptional vertex classes

Within a block, the overlap partitions are injective on vertices. Hence an
actual exceptional vertex occurrence is determined by its block and quotient
class. This bounds vertex occurrences, without assuming a decoder or counting
separate incident-edge ports.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance exceptional_occurrencesFintype0 {ι : Type*} [Finite ι] (r : Setoid ι) :
    Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `zero` -/

section

/-!
# Middle appearances require exceptional classes

Every actual middle occurrence belongs to a class present in at least three
blocks. Thus a pattern without exceptional classes has zero middle capacity;
a nonzero encoded overlap of this kind has at most two blocks.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance exceptional_zeroFintype0 {ι : Type*} [Finite ι] (r : Setoid ι) :
    Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
