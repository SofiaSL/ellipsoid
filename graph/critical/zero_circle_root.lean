import graph.middle.gap_budget
import graph.core.circle
import graph.core.square
import graph.block.closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import graph.exceptional.zero
import graph.cut.partition
import graph.cycle_ownership
import graph.regular.wick_partition
import graph.square.endpoint_balance
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.core.exceptional_encoding

/-!
# Zero circle root

The actual root square at a zero-circle S step
-/

/-! ## `zero_circle_root` -/

section

/-!
# The actual root square at a zero-circle S step

The first and final blocks are automatically F and R. Thus an S block has
an earlier incoming and later outgoing trace occurrence. Both boundary
edges meet the encoded root square. If there are no middle circles, this
square can be neither first nor last, so it is an actual middle square.
At a critical S step it is the unique middle square.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open BipartiteShape FramedShape

theorem firstBlockStep_of_val_zero {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (hi : i.val=0) : FirstBlockStep p i := by
  constructor
  · intro b
    apply le_antisymm (firstAppearance_le p.square Sigma.fst ⟨i,b⟩)
    change i.val  ≤  (squareFirst p ⟨i,b⟩).val
    omega
  · intro c _
    apply le_antisymm (firstAppearance_le p.circle Sigma.fst ⟨i,c⟩)
    change i.val  ≤  (circleFirst p ⟨i,c⟩).val
    omega

theorem lastBlockStep_of_val_succ_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (hi : i.val+1=k) : LastBlockStep p i := by
  constructor
  · intro b
    apply le_antisymm _ (le_lastAppearance p.square Sigma.fst ⟨i,b⟩)
    have hh := (squareLast p ⟨i,b⟩).isLt
    change (squareLast p ⟨i,b⟩).val  ≤  i.val
    omega
  · intro c _
    apply le_antisymm _ (le_lastAppearance p.circle Sigma.fst ⟨i,c⟩)
    have hh := (circleLast p ⟨i,c⟩).isLt
    change (circleLast p ⟨i,c⟩).val  ≤  i.val
    omega

theorem middleBlockStep_interior {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (hi : MiddleBlockStep p i) :
    0 < i.val ∧ i.val+1 < k := by
  constructor
  · by_contra hn
    have hz : i.val=0 := by omega
    exact hi.1 (firstBlockStep_of_val_zero p i hz)
  · by_contra hn
    have hz : i.val+1=k := by have := i.isLt; omega
    exact hi.2 (lastBlockStep_of_val_succ_eq p i hz)

noncomputable def encodedRootRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k) : Fin (Shapes ts i).squares :=
  ⟨0,by
    change 0 < (Cactus.encode (ts i)).squares
    rw [Cactus.encode_squares]
    exact (ts i).cost_pos⟩

theorem S_boundary_circle_past_future {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (hS : MiddleBlockStep p i) :
    circleFirst p ⟨i,(Shapes ts i).left⟩ < i ∧
      i < circleLast p ⟨i,(Shapes ts i).right⟩ := by
  obtain ⟨hi0,hik⟩ := middleBlockStep_interior p i hS
  let prev : Fin k := ⟨i.val-1,by have := i.isLt; omega⟩
  let nxt : Fin k := ⟨i.val+1,hik⟩
  have hp : nextIndex prev=i := by
    apply Fin.ext
    change (prev.val+1)%k=i.val
    have hv : prev.val+1=i.val := by dsimp only [prev]; omega
    rw [hv,Nat.mod_eq_of_lt i.isLt]
  have hn : nextIndex i=nxt := by
    apply Fin.ext
    change (i.val+1)%k=i.val+1
    exact Nat.mod_eq_of_lt hik
  have hprev : Quotient.mk p.circle ⟨prev,(Shapes ts prev).right⟩=
      Quotient.mk p.circle ⟨i,(Shapes ts i).left⟩ := by
    have hh := Quotient.sound (p.trace_boundary prev)
    have he := congrArg (fun x : Fin k => 
      (⟨x,(Shapes ts x).left⟩ : CircleOccurrence (Shapes ts))) hp
    exact hh.trans (congrArg (Quotient.mk p.circle) he)
  have hnext : Quotient.mk p.circle ⟨i,(Shapes ts i).right⟩=
      Quotient.mk p.circle ⟨nxt,(Shapes ts nxt).left⟩ := by
    have hh := Quotient.sound (p.trace_boundary i)
    have he := congrArg (fun x : Fin k => 
      (⟨x,(Shapes ts x).left⟩ : CircleOccurrence (Shapes ts))) hn
    exact hh.trans (congrArg (Quotient.mk p.circle) he)
  have hfp : circleFirst p ⟨prev,(Shapes ts prev).right⟩=
      circleFirst p ⟨i,(Shapes ts i).left⟩ :=
    congrArg (firstAppearance p.circle Sigma.fst) hprev
  have hln : circleLast p ⟨i,(Shapes ts i).right⟩=
      circleLast p ⟨nxt,(Shapes ts nxt).left⟩ :=
    congrArg (lastAppearance p.circle Sigma.fst) hnext
  constructor
  · have hh := firstAppearance_le p.circle Sigma.fst ⟨prev,(Shapes ts prev).right⟩
    change circleFirst p ⟨prev,(Shapes ts prev).right⟩ ≤ prev at hh
    rw [hfp] at hh
    exact hh.trans_lt (by change i.val-1 < i.val; omega)
  · have hh := le_lastAppearance p.circle Sigma.fst ⟨nxt,(Shapes ts nxt).left⟩
    change nxt ≤ circleLast p ⟨nxt,(Shapes ts nxt).left⟩ at hh
    rw [← hln] at hh
    exact (show i < nxt by change i.val < i.val+1; omega).trans_le hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
