import graph.block.peak_existence

/-!
# Deletion

Retained F/R status under order-preserving peak deletion
-/

/-! ## `deletion_steps` -/

section

/-!
# Retained F/R status under order-preserving peak deletion

Only the returned circle class can meet both a removed block and a retained
block. Its successor occurrence is a left boundary and its predecessor
occurrence is a right boundary, exactly the roles excluded from F and R.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private theorem firstAppearance_eq_iff_minimal {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) (a : ι) :
    firstAppearance r block (Quotient.mk r a) = block a ↔
      ∀ b, r.r b a → (block a).val ≤ (block b).val := by
  classical
  constructor
  · intro heq b hba
    have hh := firstAppearance_le r block b
    rw [Quotient.sound hba, heq] at hh
    exact hh
  · intro hmin
    apply le_antisymm (firstAppearance_le r block a)
    have hm := Finset.min'_mem (appearanceBlocks r block (Quotient.mk r a))
      (appearanceBlocks_nonempty r block (Quotient.mk r a))
    obtain ⟨_, b, hb, hba⟩ := Finset.mem_filter.mp hm
    have hh := hmin b (Quotient.exact hba)
    change (block a).val ≤ (firstAppearance r block (Quotient.mk r a)).val
    simpa only [hb, firstAppearance] using hh

private theorem lastAppearance_eq_iff_maximal {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) (a : ι) :
    lastAppearance r block (Quotient.mk r a) = block a ↔
      ∀ b, r.r b a → (block b).val ≤ (block a).val := by
  classical
  constructor
  · intro heq b hba
    have hh := le_lastAppearance r block b
    rw [Quotient.sound hba, heq] at hh
    exact hh
  · intro hmax
    apply le_antisymm _ (le_lastAppearance r block a)
    have hm := Finset.max'_mem (appearanceBlocks r block (Quotient.mk r a))
      (appearanceBlocks_nonempty r block (Quotient.mk r a))
    obtain ⟨_, b, hb, hba⟩ := Finset.mem_filter.mp hm
    have hh := hmax b (Quotient.exact hba)
    change (lastAppearance r block (Quotient.mk r a)).val ≤ (block a).val
    simpa only [hb, lastAppearance] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
