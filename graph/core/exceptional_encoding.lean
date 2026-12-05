import graph.core.square
import graph.core.circle
import graph.cut.partition
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.finite.exceptional_count

/-!
# Exceptional encoding

Exact sizes of the actual physical source alphabets
-/

/-! ## `ambient_count` -/

section

/-!
# Exact sizes of the actual physical source alphabets

Each encoded square has four Fourier slots and each trace-glued physical
circle has two. Double-counting the same original slots gives exactly two
physical circle nodes per square, including the empty trace.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def rowSlotTotalEquiv {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    (Σ b : SquareOccurrence (Shapes ts), RowFiber ts b) ≃
      FourierSlotOccurrence (Shapes ts) where
  toFun a := rowFiberSlot ts a.1 a.2
  invFun a := ⟨slotSquare ts a, ⟨a.1.2.2, a.2⟩⟩
  left_inv := by rintro ⟨⟨i, b⟩, ⟨c, n⟩⟩; rfl
  right_inv := by rintro ⟨⟨i, b, c⟩, n⟩; rfl

theorem original_slot_card_eq_four_square_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    Nat.card (FourierSlotOccurrence (Shapes ts)) =
      4 * Nat.card (SquareOccurrence (Shapes ts)) := by
  rw [← Nat.card_congr (rowSlotTotalEquiv ts), Nat.card_sigma]
  have hrow (b : SquareOccurrence (Shapes ts)) : Nat.card (RowFiber ts b) = 4 := by
    rw [Nat.card_congr (rowFiberNumbering ts b), Nat.card_fin]
  simp only [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

theorem square_occurrence_card_eq_total_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    Nat.card (SquareOccurrence (Shapes ts)) = ∑ i, (ts i).cost := by
  simp only [SquareOccurrence, Nat.card_sigma, Nat.card_fin, Shapes,
    FramedShape.toShape_squares, Cactus.encode_squares]

theorem original_slot_card_eq_four_total_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    Nat.card (FourierSlotOccurrence (Shapes ts)) = 4 * ∑ i, (ts i).cost := by
  rw [original_slot_card_eq_four_square_card, square_occurrence_card_eq_total_cost]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
