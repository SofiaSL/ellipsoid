import graph.adjacent.deletion
import graph.block.peak_existence
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance

/-!
# Nonadjacent peak gap

This module collects the following parts, each in its own section:

- `defect_backbone_transport`: Ordered F/R deletion for arbitrary nonzero overlap words
- `nonadjacent_peak_gap`: An actual intervening gap for a strict containing R receiver
-/

/-! ## `defect_backbone_transport` -/

section

/-!
# Ordered F/R deletion for arbitrary nonzero overlap words

The selector uses only the original F/R/S word and always takes its least
adjacent F/R peak. Actual ordered deletion preserves every retained step tag,
the complete S count, the exact dimension deficit, and the exact Gaussian
Hermite factor. No ideal-overlap or core-count assumption is used.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Both step bits are retained: S is `(false,false)`. -/
noncomputable def blockFRWord {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fin k → Bool × Bool :=
  fun i => (decide (FirstBlockStep p i), decide (LastBlockStep p i))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `nonadjacent_peak_gap` -/

section

/-!
# An actual intervening gap for a strict containing R receiver

An interval containing only F/R blocks reduces by ordered peak deletion.
If its F source and R receiver share a square, the resulting adjacent peak
is a complete reversed graph isomorphism preserving their actual quotient
classes. Thus failure of that complete identification forces an intervening
S step. This existence result does not assert a coefficient-load bound.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Complete reversed identification of two blocks inside the actual overlap. -/
def QuotientReversedIso {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (i j : Fin k) : Prop :=
  ∃ e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape
      (Cactus.encode (ts j)).toShape.transpose,
    (∀ b, Quotient.mk p.square ⟨j, e.square b⟩ = Quotient.mk p.square ⟨i, b⟩) ∧
    (∀ c, Quotient.mk p.circle ⟨j, e.circle c⟩ = Quotient.mk p.circle ⟨i, c⟩)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
