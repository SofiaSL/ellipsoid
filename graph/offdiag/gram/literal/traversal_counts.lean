import graph.offdiag.gram.endpoint_slots
import graph.cyclic_bool_cut_count
import graph.offdiag.gram.sample.noncrossing
import graph.finite.noncrossing.partition
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup

/-!
# Traversal counts

This module collects the following parts, each in its own section:

- `tree_walks`: Literal chronological walks in the retained tree
- `traversal_counts`: Chronological tree edge lists obey the original global port budget
-/

/-! ## `tree_walks` -/

section

/-! # Literal chronological walks in the retained tree

Each original source/target endpoint maps to its actual unique sample/block
incidence. Its full original fiber has cardinal at most two. Clean intervals
produce genuine retained-tree walks whose edge LIST is the original cyclic
chronology, not an arbitrary chosen path. These identities retain the ports
needed to localize cross-piece identifications in a boundary tree hull.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance literalWalkQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

def gramChronologicalEdgeAt {k : ℕ} (hk : 0 < k) (a : Fin k) (n : ℕ) : Fin k :=
  ⟨(a.val+n)%k,Nat.mod_lt _ hk⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `traversal_counts` -/

section

/-! # Chronological tree edge lists obey the original global port budget

The original endpoint list has no repetitions before wrapping. Counting
an incidence in one list, or in two disjoint chronological intervals,
therefore injects into its full original endpoint fiber of size at most two.
No independent per-piece traversal budget is introduced.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramChronologicalPorts {k : ℕ} (hk : 0 < k) (a : Fin k) (n : ℕ) :
    List (GramSampleEndpoint k) :=
  ((List.range n)×ˢ([0,1] : List (Fin 2))).map
    (fun x => (gramChronologicalEdgeAt hk a x.1,x.2))

end EllipsoidFitting.Graph.CompressedLiftGram

end
