import graph.vertical.root.pair.free.interval_chronology
import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.pointed_label_gluing
import graph.wick.copy_partition
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.fresh.sample_restriction
import graph.offdiag.gram.opened
import graph.vertical.root.pair.generated.continuation_ledger
import graph.offdiag.gram.zero.deficit_minimal

/-!
# Interval label coordinates

The actual shared-root sample labels of a mixed interval graft
-/

/-! ## `interval_row_labels` -/

section

/-! # The actual shared-root sample labels of a mixed interval graft

The retained source quotient and local sample quotient meet at exactly
one declared root in the candidate label domain. Every actual raw mate
preserves this label; the reverse generated-kernel statement is separate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
variable {B : Type*} [Fintype B] {t : ℕ}
namespace FreeInterval

def localRowRoot (g : GramWickPattern t) (ht : 0< t) : Quotient g.sample := Quotient.mk _ ⟨0,ht⟩

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
