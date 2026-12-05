import graph.core.physical_circle
import graph.overlap.wick_witness
import graph.exceptional.zero

/-!
# Circle

The two actual Fourier slots at a physical circle node
-/

/-! ## `circle_slots` -/

section

/-!
# The two actual Fourier slots at a physical circle node

An internal physical node consists of one degree-two column. An outgoing
trace node consists of its right boundary and its successor's left boundary,
each of degree one. The resulting fibers are actual original Fourier slots;
neither the overlap pattern nor its Wick witness changes this partition.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev ColumnSlot {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (a : CircleOccurrence (Shapes ts)) :=
  Σ b : Fin (Shapes ts a.1).squares, Fin ((Shapes ts a.1).index b a.2)

def slotCircle {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (s : FourierSlotOccurrence (Shapes ts)) : CircleOccurrence (Shapes ts) :=
  ⟨s.1.1, s.1.2.2⟩

theorem columnSlot_card {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (a : CircleOccurrence (Shapes ts)) :
    Nat.card (ColumnSlot ts a) =
      if a.2 = (Shapes ts a.1).left ∨ a.2 = (Shapes ts a.1).right then 1 else 2 := by
  classical
  rcases a with ⟨i, c⟩
  have hc : c.val < (Cactus.encode (ts i)).interior + 2 := c.isLt
  have hboundary : c.val < 2 ↔ c = (Shapes ts i).left ∨ c = (Shapes ts i).right := by
    constructor
    · intro hh
      have he : c.val = 0 ∨ c.val = 1 := by omega
      rcases he with he | he
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Fin.ext he)
    · rintro (he | he)
      · rw [he]
        change (0 : ℕ) < 2
        omega
      · rw [he]
        change (1 : ℕ) < 2
        omega
  have hcolumn : (∑ b : Fin (Shapes ts i).squares, (Shapes ts i).index b c) =
      (Cactus.encode (ts i)).column c.val := by
    unfold FramedShape.column
    apply Finset.sum_congr rfl
    intro b _
    have hb : b.val < (Cactus.encode (ts i)).squares := b.isLt
    change (Cactus.encode (ts i)).edge b c = _
    simp only [FramedShape.value, hb, hc, and_self, ite_true]
  calc
    _ = ∑ b : Fin (Shapes ts i).squares, (Shapes ts i).index b c := by
      simp only [ColumnSlot, Nat.card_sigma, Nat.card_fin]
    _ = _ := hcolumn
    _ = _ := by
      rw [Cactus.encode_regularColumns (ts i)]
      simp only [hc, ite_true, hboundary]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
