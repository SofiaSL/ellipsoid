import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic
import graph.adjacent.deletion
import graph.finite.allocation_composition_count

/-!
# Coefficient contraction

This module collects the following parts, each in its own section:

- `simple_graph_acyclic_disjoint_paths`: Two edge-disjoint subgraphs of a forest cannot connect the same pair of distinct vertices. The proof compares actual simple paths.
- `simple_unit_step_sequence`: A simple nearest-neighbor depth sequence is one literal interval
-/

/-! ## `simple_graph_acyclic_disjoint_paths` -/

section

/-! Two edge-disjoint subgraphs of a forest cannot connect the same
pair of distinct vertices. The proof compares actual simple paths. -/

namespace SimpleGraph

theorem IsAcyclic.eq_of_reachable_edge_disjoint {V : Type*}
    {G H J : SimpleGraph V} (hG : G.IsAcyclic) (hH : H ≤ G) (hJ : J ≤ G)
    (hdis : ∀ u v, H.Adj u v → J.Adj u v → False)
    {x y : V} (hx : H.Reachable x y) (hy : J.Reachable x y) : x = y := by
  classical
  by_contra hne
  obtain ⟨p,hp⟩ := hx.exists_isPath
  obtain ⟨q,hq⟩ := hy.exists_isPath
  have heq : (p.mapLe hH).edges = (q.mapLe hJ).edges :=
    congrArg Walk.edges (congrArg Subtype.val
      (hG.subsingleton_path x y |>.elim ⟨p.mapLe hH,hp.mapLe hH⟩
        ⟨q.mapLe hJ,hq.mapLe hJ⟩))
  simp only [Walk.edges_mapLe_eq_edges] at heq
  have hn : ¬p.Nil := fun h => hne h.eq
  have he : s(x,p.snd) ∈ q.edges := heq ▸ Walk.mk_start_snd_mem_edges hn
  exact hdis x p.snd (p.adj_snd hn) (q.adj_of_mem_edges he)

end SimpleGraph

end

/-! ## `simple_unit_step_sequence` -/

section

/-! # A simple nearest-neighbor depth sequence is one literal interval

Injectivity forbids a reversal at any interior point. The finite sequence
therefore has one global orientation. This elementary fact is used after
actual Wick incidence transport has established the unit-step property.
-/

namespace EllipsoidFitting.Graph.RootedStemPayload

/-- No depth or independent orientation choices occur inside a simple run. -/
theorem injective_unit_step_sequence (f : ℕ→ℕ) (N : ℕ)
    (hinj : ∀a,N>a→∀b,N>b→ f a=f b→ a=b)
    (hstep : ∀t,t+1< N→ f t+1=f (t+1) ∨ f (t+1)+1=f t) :
    (∀t,t< N→ f t=f 0+t) ∨ (∀t,t< N→ f t+t=f 0) := by
  by_cases hN : N≤1
  · left
    intro t ht
    have ht0 : t=0:=by omega
    subst t
    omega
  · have h01:=hstep 0 (by omega)
    change f 0+1=f 1 ∨ f 1+1=f 0 at h01
    rcases h01 with h01|h01
    · left
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih=>
        intro ht
        by_cases ht0 : t=0
        · subst t;omega
        by_cases ht1 : t=1
        · subst t;omega
        have hp:=ih (t-1) (by omega) (by omega)
        have hpp:=ih (t-2) (by omega) (by omega)
        have hs:=hstep (t-1) (by omega)
        have he : t-1+1=t:=by omega
        rw [he] at hs
        rcases hs with hs|hs
        · omega
        · have hback : f t=f (t-2):=by omega
          have hh:=hinj t ht (t-2) (by omega) hback
          omega
    · right
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih=>
        intro ht
        by_cases ht0 : t=0
        · subst t;omega
        by_cases ht1 : t=1
        · subst t;omega
        have hp:=ih (t-1) (by omega) (by omega)
        have hpp:=ih (t-2) (by omega) (by omega)
        have hs:=hstep (t-1) (by omega)
        have he : t-1+1=t:=by omega
        rw [he] at hs
        rcases hs with hs|hs
        · have hback : f t=f (t-2):=by omega
          have hh:=hinj t ht (t-2) (by omega) hback
          omega
        · omega

end EllipsoidFitting.Graph.RootedStemPayload

end
