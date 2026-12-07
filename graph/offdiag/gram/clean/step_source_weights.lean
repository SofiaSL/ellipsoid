import graph.offdiag.gram.actual.strip_source_counts
import graph.offdiag.gram.clean.last_writer_tags

/-!
# Step source weights

The actual clean reader adds two covered original edges. Through the clean step kind
(`gramCleanStepKind`), this gives the source counts of the clean primitive at any numeric label and of
the dynamic clean step.
-/

/-! ## `last_reader_source_counts` -/

section

/-! # Actual original source counts through the complete clean reader

The true insertion adds two covered original edges and retains every
dirty edge. Computed normalization and canonical minimum casts preserve
both counts, including all actual labels in the numeric reader.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section Canonical
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
local notation "a" => (Subtype.mk (gramIntrinsicTaggedCorePort_original z) hc :
  GramCleanIncidencePort (gramMinimalPattern W))
local notation "B" => gramCleanIncidencePortBlock (gramMinimalPattern W) a
local notation "S" => gramSampleEndpointClass (gramMinimalPattern W) (Subtype.val a)
local notation "A" => gramCleanIncidencePortBoundary (gramMinimalPattern W) a
local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "U" => gramCorePathInsertedPairing p W B S A π
local notation "T" => gramCorePathTaggedPortEquiv p W B S A π
  (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S))
local notation "i" => Prod.fst (gramIntrinsicTaggedCorePort_original (T z))
local notation "r" => gramSingletonRotation i

theorem gramCanonicalCleanLastReader_covered_card :
    (gramIntrinsicCoveredEdges (gramCanonicalCleanLastReader p W z hfull hc π).1.1).card=
      (gramIntrinsicCoveredEdges (gramMinimalPattern W)).card+2:=by
  change (gramIntrinsicCoveredEdges ((Q).cyclicReindex r)).card=_
  rw [gramIntrinsicCoveredEdges_card_cyclic Q r (gramSingletonRotation_next i),gramCorePathCoveredEdges_card]

end Canonical

section Actual
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern X.1.2.val),
    GramIntrinsicBridgeCore (gramMinimalPattern X.1.2.val) v)
  (hc : (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot X)).1∈
    gramIntrinsicCoveredEdges (gramMinimalPattern X.1.2.val))
  (π : Equiv.Perm (Fin 2))

theorem gramCleanLastStateReader_covered_card :
    (gramIntrinsicCoveredEdges (gramCleanLastStateReader X hfull hc π).1.1).card=
      (gramIntrinsicCoveredEdges X.1.1).card+2:=
  (gramCanonicalCleanLastReader_covered_card X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π).trans
      (congrArg (fun p : GramWickPattern (n+1)=>(gramIntrinsicCoveredEdges p).card+2) X.1.2.property)

end Actual

end EllipsoidFitting.Graph.CompressedLiftGram

end
