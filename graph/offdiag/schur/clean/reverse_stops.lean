import graph.offdiag.schur.two.walk_clean_pendant_components
import graph.offdiag.schur.open.clean_pendant_mate

/-!
# Reverse stops

Literal selected-neighbor transport. Inserting the fresh cell at a selected endpoint moves the old continuation to the fresh outer end. No raw pairing, numerical label, or row-kernel premise is requir
-/

/-! ## `neighbor_transport` -/

section

/-! Literal selected-neighbor transport. Inserting the fresh cell at a
selected endpoint moves the old continuation to the fresh outer end.
No raw pairing, numerical label, or row-kernel premise is required. -/
open scoped Classical
namespace EllipsoidFitting.Graph
namespace StationaryTwoWalkSource
theorem endpointNeighbor_after_insert {n : ℕ} (e d : Fin n) (t : Fin 2)
    (h : if t=0 then d.val+1=e.val else d.val=e.val+1) :
    if t=0 then ((endpointIndex e t).succAbove d).val+1=(endpointIndex e t).val
      else ((endpointIndex e t).succAbove d).val=(endpointIndex e t).val+1:=by
  by_cases ht : t=0
  · rw [ite_eq_left ht] at h ⊢
    have hd : d< e:=by change d.val< e.val;omega
    simp only [endpointIndex,ite_eq_left ht,Fin.succAbove_castSucc_of_lt e d hd,Fin.val_castSucc]
    exact h
  · rw [ite_eq_right ht] at h ⊢
    have hd : e< d:=by change e.val< d.val;omega
    simp only [endpointIndex,ite_eq_right ht,Fin.succAbove_succ_of_lt e d hd,Fin.val_succ]
    omega

end StationaryTwoWalkSource
namespace FiniteOpenDoubleGap.Boundary
theorem endpointNeighbor_after_insert {n : ℕ} (B : Boundary n) (j : Fin 2) (d : Fin n)
    (hgap : B.layout.leftGap≠B.layout.rightGap)
    (h : if B.side j=0 then d.val+1=(B.endpoint j).1.val else d.val=(B.endpoint j).1.val+1) :
    if B.side j=0 then (old B.layout d).val+1=(edgeEquiv B.layout (.inr j)).val
      else (old B.layout d).val=(edgeEquiv B.layout (.inr j)).val+1:=by
  have hlt : B.layout.leftGap.val< B.layout.rightGap.val:=by
    have hle:=B.layout.ordered
    have hn : B.layout.leftGap.val≠B.layout.rightGap.val:=fun hv=>hgap (Fin.ext hv)
    change B.layout.leftGap.val≤ B.layout.rightGap.val at hle
    omega
  have haddr : if B.side j=0 then d.val+1=(endpointIndex (B.endpoint j)).val
      else d.val=(endpointIndex (B.endpoint j)).val:=by
    have he:=endpointIndex_val (B.endpoint j)
    change (endpointIndex (B.endpoint j)).val=(B.endpoint j).1.val+(B.side j).val at he
    by_cases ht : B.side j=0
    · rw [ite_eq_left ht] at h ⊢
      have hv : (B.side j).val=0:=congrArg (fun z : Fin 2=>z.val) ht
      omega
    · rw [ite_eq_right ht] at h ⊢
      have hv : (B.side j).val=1:=by
        have hn : (B.side j).val≠0:=fun hv=>ht (Fin.ext hv)
        have hb:=(B.side j).isLt
        omega
      omega
  by_cases hj : j=0
  · rw [hj,edgeEquiv_left]
    rw [hj] at haddr
    change (if B.side 0=0 then d.val+1=B.layout.leftGap.val
      else d.val=B.layout.leftGap.val) at haddr
    simp only [left_val,old_val,oldValue]
    split_ifs at haddr ⊢ <;> omega
  · have hj1 : j=1:=by
      apply Fin.ext
      have hn : j.val≠0:=fun hv=>hj (Fin.ext hv)
      have hb:=j.isLt
      change j.val=1
      omega
    rw [hj1,edgeEquiv_right]
    rw [hj1] at haddr
    change (if B.side 1=0 then d.val+1=B.layout.rightGap.val
      else d.val=B.layout.rightGap.val) at haddr
    simp only [right_val,old_val,oldValue]
    split_ifs at haddr ⊢ <;> omega

end FiniteOpenDoubleGap.Boundary
namespace CompressedLiftGram.SchurSourcePhysical
theorem gramChronologicalNeighbor_of_address {I : Type} (l : I→ℕ)
    (a d : OriginalGramEdge l) (t : Fin 2) (hc : d.1=a.1)
    (hi : if t=0 then d.2.val+1=a.2.val else d.2.val=a.2.val+1) :
    gramChronologicalNeighbor l a t=some d:=by
  rcases a with ⟨b,a⟩
  rcases d with ⟨c,d⟩
  change c=b at hc
  subst c
  change (if t=0 then d.val+1=a.val else d.val=a.val+1) at hi
  by_cases ht : t=0
  · rw [ite_eq_left ht] at hi
    have hp : 0< a.val:=by omega
    simp only [gramChronologicalNeighbor,ite_eq_left ht,dite_eq_left hp]
    congr 1
    exact congrArg (Sigma.mk b) (Fin.ext (by change a.val-1=d.val;omega))
  · rw [ite_eq_right ht] at hi
    have hp : a.val+1< l b:=by have hd:=d.isLt;omega
    simp only [gramChronologicalNeighbor,ite_eq_right ht,dite_eq_left hp]
    congr 1
    exact congrArg (Sigma.mk b) (Fin.ext hi.symm)
namespace TwoWalk
variable {I : Type} [Fintype I] {n k : ℕ}
omit [Fintype I] in
theorem clean_selected_neighbor_fresh_old (l : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (j : Fin 2)
    (d : OriginalGramEdge (setLengths l b c n k))
    (hn : gramChronologicalNeighbor (setLengths l b c n k)
      (cleanSelectedOriginalEdge l b c hbc e f j) (side j)=some d) :
    gramChronologicalNeighbor (setLengths l b c (n+1) (k+1))
      (cleanFreshEdge l b c hbc (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) j) (side j)=
      some (cleanOldEdge l b c hbc (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) d):=by
  have hs:=gramChronologicalNeighbor_spec _ _ _ _ hn
  by_cases hj : j=0
  · rw [hj] at hn ⊢
    rw [hj,cleanSelectedOriginalEdge_zero] at hs
    rcases d with ⟨i,g⟩
    have hc : i=b:=hs.1
    subst i
    let g0 : Fin n:=⟨g.val,by simpa only [setLengths_left l b c hbc] using g.isLt⟩
    have hg : (⟨b,g⟩ : OriginalGramEdge (setLengths l b c n k))=
      ⟨b,⟨g0.val,by simpa only [setLengths_left l b c hbc] using g0.isLt⟩⟩:=rfl
    have hi : if side 0=0 then g0.val+1=e.val else g0.val=e.val+1:=hs.2
    rw [cleanFreshEdge_zero,hg,cleanOldEdge_left]
    refine gramChronologicalNeighbor_of_address _ _ _ _ ?_ ?_
    · rfl
    · exact StationaryTwoWalkSource.endpointNeighbor_after_insert e g0 (side 0) hi
  · have hj1 : j=1:=by
      apply Fin.ext
      have hn : j.val≠0:=fun hv=>hj (Fin.ext hv)
      have hb:=j.isLt
      change j.val=1
      omega
    rw [hj1] at hn ⊢
    rw [hj1,cleanSelectedOriginalEdge_one] at hs
    rcases d with ⟨i,g⟩
    have hc : i=c:=hs.1
    subst i
    let g0 : Fin k:=⟨g.val,by simpa only [setLengths_right] using g.isLt⟩
    have hg : (⟨c,g⟩ : OriginalGramEdge (setLengths l b c n k))=
      ⟨c,⟨g0.val,by simpa only [setLengths_right] using g0.isLt⟩⟩:=rfl
    have hi : if side 1=0 then g0.val+1=f.val else g0.val=f.val+1:=hs.2
    rw [cleanFreshEdge_one,hg,cleanOldEdge_right]
    refine gramChronologicalNeighbor_of_address _ _ _ _ ?_ ?_
    · rfl
    · exact StationaryTwoWalkSource.endpointNeighbor_after_insert f g0 (side 1) hi
end TwoWalk
namespace Stationary
variable {I : Type} [Fintype I] {n : ℕ}
omit [Fintype I] in
theorem openClean_selected_neighbor_fresh_old (l : I→ℕ) (b : I)
    (B : FiniteOpenDoubleGap.Boundary n) (j : Fin 2)
    (hgap : B.layout.leftGap≠B.layout.rightGap)
    (d : OriginalGramEdge (setLength l b n))
    (hn : gramChronologicalNeighbor (setLength l b n)
      (openCleanSelectedOriginalEdge l b B j) (B.side j)=some d) :
    gramChronologicalNeighbor (setLength l b (n+2)) (openCleanFreshEdge l b B.layout j) (B.side j)=
      some (openCleanOldEdge l b B.layout d):=by
  have hs:=gramChronologicalNeighbor_spec _ _ _ _ hn
  rw [openCleanSelectedOriginalEdge] at hs
  rcases d with ⟨i,g⟩
  have hc : i=b:=hs.1
  subst i
  let g0 : Fin n:=⟨g.val,by simpa only [setLength_same] using g.isLt⟩
  have hg : (⟨b,g⟩ : OriginalGramEdge (setLength l b n))=
    ⟨b,⟨g0.val,by simpa only [setLength_same] using g0.isLt⟩⟩:=rfl
  have hi : if B.side j=0 then g0.val+1=(B.endpoint j).1.val else g0.val=(B.endpoint j).1.val+1:=hs.2
  rw [openCleanFreshEdge,hg,openCleanOldEdge_selected]
  refine gramChronologicalNeighbor_of_address _ _ _ _ ?_ ?_
  · rfl
  · exact B.endpointNeighbor_after_insert j g0 hgap hi
end Stationary
end CompressedLiftGram.SchurSourcePhysical
end EllipsoidFitting.Graph

end
