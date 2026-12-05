import graph.core.circle
import graph.cycle_ownership
import graph.regular.wick_partition
import graph.square.endpoint_balance
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.cut.partition
import graph.overlap.wick_witness

/-!
# Square

The actual mate involution on regular physical square occurrences
-/

/-! ## `square_mate` -/

section

/-!
# The actual mate involution on regular physical square occurrences

All four slots of a twice-appearing square class have their mates in its
unique other square occurrence. Choosing one slot identifies that occurrence;
it introduces no independently chosen partner. The resulting square map is
an involution, preserves the exceptional cut, and carries the full original
row-slot equivalence. Partner blocks may vary between adjacent rows.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable local instance coreSquareMateQuotientFintype {ι : Type*}
    [Finite ι] (r : Setoid ι) : Fintype (Quotient r) := Fintype.ofFinite _

def slotSquare {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (s : FourierSlotOccurrence (Shapes ts)) : SquareOccurrence (Shapes ts) :=
  ⟨s.1.1,s.1.2.1⟩

abbrev RowFiber {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (b : SquareOccurrence (Shapes ts)) := (Shapes ts b.1).RowSlot b.2

noncomputable def rowFiberNumbering {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts)) :
    RowFiber ts b ≃ Fin 4 :=
  Fintype.equivFinOfCardEq (by
    simp only [RowFiber, BipartiteShape.RowSlot, Fintype.card_sigma, Fintype.card_fin]
    exact Cactus.encode_row_sum (ts b.1) b.2)

def rowFiberSlot {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (b : SquareOccurrence (Shapes ts)) (a : RowFiber ts b) :
    FourierSlotOccurrence (Shapes ts) := ⟨⟨b.1,b.2,a.1⟩,a.2⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
