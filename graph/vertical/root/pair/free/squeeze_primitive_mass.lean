import graph.offdiag.gram.rooted.local_word_family
import graph.vertical.root.pair.free.interval_label_coordinates
import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.vertical.root.pair.generated.continuation_ledger
import Mathlib.Data.Fintype.EquivFin
import graph.pointed_label_gluing
import graph.wick.copy_partition
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.one_edge_loop
import graph.offdiag.gram.fresh.sample_restriction
import graph.vertical.initial.structural_inflation
import graph.vertical.initial.root.skeleton_sample
import graph.vertical.initial.source.row_pruning
import graph.vertical.initial.local.source
import graph.core.physical_circle
import graph.vertical.initial.rooted.mate_directions
import Mathlib.GroupTheory.Perm.ViaEmbedding
import graph.stationary.source_singleton_circle_kernel
import graph.vertical.root.pair.free.interval_local_pattern
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.gram.opened

/-!
# Squeeze primitive mass

Literal positive consecutive interval sites in any actual mixed word. The lower length and insertion position are computed from its two original walk positions. Site erasure uses the genuine closed-in
-/

/-! ## `interval_sites` -/

section

/-! Literal positive consecutive interval sites in any actual mixed word.
The lower length and insertion position are computed from its two original
walk positions. Site erasure uses the genuine closed-interval decoder,
retaining only a shorter proper word and an actual leading decoration. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval

abbrev LinearSite (l : B → ℕ) :=
  Σ b : B,{az : Fin (l b+1) × Fin (l b+1) // az.1.val < az.2.val}

namespace LinearSite
variable {l : B → ℕ}

def start (I : LinearSite l) : ℕ := I.2.val.1.val
def stop (I : LinearSite l) : ℕ := I.2.val.2.val
def length (I : LinearSite l) : ℕ := I.stop-I.start

omit [Fintype B] in
theorem length_pos (I : LinearSite l) : 0 < I.length := by
  have h := I.2.property
  dsimp [length,start,stop]
  omega

omit [Fintype B] in
theorem length_le (I : LinearSite l) : I.length ≤ l I.1 := by
  have h := I.2.val.2.isLt
  dsimp [length,start,stop]
  omega

end LinearSite

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
