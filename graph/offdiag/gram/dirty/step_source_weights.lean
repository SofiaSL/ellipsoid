import graph.offdiag.gram.dirty.primitive_metadata
import graph.offdiag.gram.dirty.source_state_segments

/-!
# Step source weights

The actual dirty primitive keeps the covered count. Through the dirty step kind
(`gramDirtyStepKind`), this gives the source counts of the dirty primitive at any numeric label and of
the dynamic dirty step.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- The dirty primitive keeps the covered count: source and target readers both do. -/
theorem gramDirtyLastPrimitiveEquiv_covered_card {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) :
    (gramIntrinsicCoveredEdges (gramDirtyLastPrimitiveEquiv n u).val.1.1).card=
      (gramIntrinsicCoveredEdges u.2.val.1.1).card := by
  let count : GramActualTaggedLastRootConfiguration (n+1)→ℕ :=
    fun Z=>(gramIntrinsicCoveredEdges Z.1.1).card
  by_cases h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0
  · exact (congrArg count (gramDirtyLastPrimitive_source_state u h)).symm.trans
      (gramDirtyLastSourceStateReader_covered_card u.2.val u.2.property.2.1 u.2.property.2.2 u.1)
  · exact (congrArg count (gramDirtyLastPrimitive_target_state u h)).symm.trans
      (gramDirtyLastStateReader_covered_card u.2.val u.2.property.2.1 u.2.property.2.2 u.1)

end EllipsoidFitting.Graph.CompressedLiftGram
