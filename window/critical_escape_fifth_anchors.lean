import window.critical_escape_paired_rows

/-! # Exceptional head–tail boundary columns at deficit five

The two exterior columns of a one-tree head share a root square. When all
rows are regular the same partner therefore occupies both columns. Two
adjacent heads whose head–tail joins are both regular force a single
column containing both heads and their two tails. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins
open private traceJoin traceJoin_neighbors successor_last_copy from window.critical_escape_boundary_incidence
open private group_at from graph.polynomial.horizontal.chain_factorials
open private slot_groups from graph.polynomial.horizontal.chain_pairs

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} {C flip : Fin 4 → Bool}
variable {p : TraceOverlapPattern (Shapes ts)}

private abbrev leftClass (p : TraceOverlapPattern (Shapes ts)) (k : Fin (4*(n+2))) : Quotient p.circle :=
  Quotient.mk p.circle ⟨k,(Shapes ts k).left⟩

/-- The original trace class where the single head meets the first oriented
tail factor, as seen from the head. -/
noncomputable def tailInnerJoin (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) (i : Fin 4) :
    Quotient p.circle :=
  if flip i then leftClass p (finProdFinEquiv (i,Fin.last (n+1)))
  else traceJoin p (finProdFinEquiv (i,(0 : Fin (n+2))))

theorem tailInnerJoin_groups (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) (i : Fin 4) :
    (i,true) ∈ nativeColGroups flip (tailInnerJoin p flip i) ∧
    (i,false) ∈ nativeColGroups flip (tailInnerJoin p flip i) := by
  cases hi : flip i with
  | false =>
    let j : Fin (n+2) := 0
    have h := traceJoin_neighbors p flip (finProdFinEquiv (i,j))
    rw [successor_in_copy i j (by dsimp [j]; omega),group_at,group_at] at h
    simpa [tailInnerJoin,hi,j] using h
  | true =>
    let j : Fin (n+2) := ⟨n,by omega⟩
    let k := finProdFinEquiv (i,j)
    have hn : nextIndex k = finProdFinEquiv (i,Fin.last (n+1)) := successor_in_copy i j (by dsimp [j]; omega)
    have h := traceJoin_neighbors p flip k
    have he : traceJoin p k = leftClass p (nextIndex k) := Quotient.sound (p.trace_boundary k)
    rw [he,hn] at h
    dsimp only [k] at h
    rw [group_at,group_at] at h
    simpa [tailInnerJoin,hi,j] using h.symm

private theorem regular_partner {G : Finset ProfileGroup} {u v t : ProfileGroup}
    (hreg : G.card ≤ 2) (hu : u ∈ G) (ht : t ∈ G) (hut : u ≠ t) (hv : v ∈ G) (hvu : v ≠ u) : v=t := by
  have he : ({u,t} : Finset ProfileGroup) = G := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr ht)) (by simpa [hut] using hreg)
  rw [←he,Finset.mem_insert,Finset.mem_singleton] at hv
  exact hv.resolve_left hvu

end EllipsoidFitting.Graph.OriginalEstimatesProof
