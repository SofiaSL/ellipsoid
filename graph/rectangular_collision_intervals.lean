import graph.coarse.compression_entropy
import graph.horizontal.oriented_refined_tail_tags

/-!
# Rectangular collision intervals

Literal forward and mirrored intervals in a rectangular trace word
-/

/-! ## `rectangular_collision_intervals` -/

section

/-! # Literal forward and mirrored intervals in a rectangular trace word -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.RectangularCollision
open HorizontalInterval TraceReflection

variable {c n : ℕ}

def start (i : Fin c) : ℕ := i.val*(n+2)

theorem end_lt (i : Fin c) : start (n := n) i+n+1 < c*(n+2) := by
  have h := Nat.mul_lt_mul_of_pos_right i.isLt (by omega : 0 < n+2)
  have he : (i.val+1)*(n+2) ≤ c*(n+2) :=
    Nat.mul_le_mul_right (n+2) (Nat.succ_le_of_lt i.isLt)
  unfold start
  nlinarith

def lo (i : Fin c) : Fin (c*(n+2)) := finProdFinEquiv (i,0)
def hi (i : Fin c) : Fin (c*(n+2)) := finProdFinEquiv (i,Fin.last (n+1))
def copy (a : Fin (c*(n+2))) : Fin c := (finProdFinEquiv.symm a).1

theorem source_eq_lo (i : Fin c) : sourceBlock (start (n := n) i) n (end_lt i)=lo i := by
  apply Fin.ext
  change i.val*(n+2)=0+(n+2)*i.val
  ring

theorem tail_eq (i : Fin c) (t : Fin (n+1)) :
    tailBlock (start (n := n) i) n (end_lt i) t=finProdFinEquiv (i,t.succ) := by
  apply Fin.ext
  change i.val*(n+2)+1+t.val=(t.val+1)+(n+2)*i.val
  ring

theorem last_eq_hi (i : Fin c) : lastBlock (start (n := n) i) n (end_lt i)=hi i := by
  apply Fin.ext
  change i.val*(n+2)+1+n=(n+1)+(n+2)*i.val
  ring

theorem lo_le_hi (i : Fin c) : lo (n := n) i ≤ hi i := by
  rw [← source_eq_lo,← last_eq_hi]
  exact (source_lt_tail _ _ _ 0).le.trans (tail_le_last _ _ _ 0)

theorem hi_width (i : Fin c) : (hi (n := n) i).val ≤ (lo (n := n) i).val+(n+1) := by
  change (n+1)+(n+2)*i.val ≤ 0+(n+2)*i.val+(n+1)
  omega

theorem source_mirror_eq_hi (i : Fin c) :
    (sourceBlock (start (n := n) i.rev) n (end_lt i.rev)).rev=hi i := by
  apply Fin.ext
  change c*(n+2)-(i.rev.val*(n+2)+1)=(n+1)+(n+2)*i.val
  have he : i.rev.val+i.val+1=c := by simp only [Fin.val_rev];have := i.isLt;omega
  have hprod : i.rev.val*(n+2)+(n+2)*i.val+(n+2)=c*(n+2) := by
    calc
      _ = (i.rev.val+i.val+1)*(n+2) := by ring
      _ = _ := congrArg (fun x => x*(n+2)) he
  omega

theorem last_mirror_eq_lo (i : Fin c) :
    (lastBlock (start (n := n) i.rev) n (end_lt i.rev)).rev=lo i := by
  apply Fin.ext
  change c*(n+2)-(i.rev.val*(n+2)+1+n+1)=0+(n+2)*i.val
  have he : i.rev.val+i.val+1=c := by simp only [Fin.val_rev];have := i.isLt;omega
  have hprod : i.rev.val*(n+2)+(n+2)*i.val+(n+2)=c*(n+2) := by
    calc
      _ = (i.rev.val+i.val+1)*(n+2) := by ring
      _ = _ := congrArg (fun x => x*(n+2)) he
  omega

theorem mirrored_tail_eq (i : Fin c) (t : Fin (n+1)) :
    mirroredTailBlock (start (n := n) i.rev) n (end_lt i.rev) t=finProdFinEquiv (i,t.castSucc) := by
  apply Fin.ext
  change c*(n+2)-(i.rev.val*(n+2)+1+t.rev.val+1)=t.val+(n+2)*i.val
  have he : i.rev.val+i.val+1=c := by simp only [Fin.val_rev];have := i.isLt;omega
  have ht : t.rev.val+t.val=n := by simp only [Fin.val_rev];have := t.isLt;omega
  have hprod : i.rev.val*(n+2)+(n+2)*i.val+(n+2)=c*(n+2) := by
    calc
      _ = (i.rev.val+i.val+1)*(n+2) := by ring
      _ = _ := congrArg (fun x => x*(n+2)) he
  omega

/-- Every native interval has one fixed copy address, including its source. -/
theorem copy_of_between (i : Fin c) (a : Fin (c*(n+2)))
    (hl : lo i ≤ a) (hh : a ≤ hi i) : copy a=i := by
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective a
  have hplace : copy (finProdFinEquiv (j,b))=j := by
    unfold copy
    rw [Equiv.symm_apply_apply]
  rw [hplace]
  apply Fin.ext
  have hb := b.isLt
  change 0+(n+2)*i.val ≤ b.val+(n+2)*j.val at hl
  change b.val+(n+2)*j.val ≤ (n+1)+(n+2)*i.val at hh
  by_contra he
  rcases lt_or_gt_of_ne he with hj | hj
  · have hm := Nat.mul_le_mul_right (n+2) (Nat.succ_le_of_lt hj)
    nlinarith
  · have hm := Nat.mul_le_mul_right (n+2) (Nat.succ_le_of_lt hj)
    nlinarith

end EllipsoidFitting.Graph.OriginalEstimatesProof.RectangularCollision

end
