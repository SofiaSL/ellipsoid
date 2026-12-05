import window.critical_escape_fifth_anchors
import window.critical_boundary_columns

/-! # Fourier degree of the physical column at a head–tail join

The right endpoint of an oriented head is the left endpoint of its entire
tail. In the tail's physical Fourier table that column has degree one. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion ActualMixedCollision CorePhysical HorizontalPins _root_.EllipsoidFitting.Graph.HorizontalJoin
  HorizontalChainMoments BipartiteShape FramedShape
open private placed_column_total regular_column_total from window.critical_boundary_columns

variable {n d m : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool}

noncomputable abbrev orientedHeadRight {ts : Fin (4*(n+2)) → DerivationTree}
    (flip : Fin 4 → Bool) (i : Fin 4) : HorizontalCopyCircle ts flip i :=
  ⟨0,(horizontalSourceShape ts flip i).toShape.right⟩

/-- Express the physical head-to-tail join using the original chronological labels. -/
theorem labeled_tail_join_value (l : HorizontalLabeledSector (n:=n) f C flip d m) (i : Fin 4) :
    let z := (labeledSectorGroups l i).2
    z.2.2 (wordShape z.1).left = l.2.val.circle
      (horizontalCopyCircleEquiv (fun a => (l.1 a).val) flip ⟨i,orientedHeadRight flip i⟩) := by
  let ts := fun a => (l.1 a).val
  let P := recoveredGroupPair l.2 i
  let a := orientedHeadRight (ts:=ts) flip i
  change P.rightCircle _ = _
  apply P.glue.symm.trans
  have h := nativeLabels_circle_value ts (horizontalSourceShape ts flip) (horizontalTailShapes ts flip)
    flip (recoveredFactorIso ts flip) i l.2.val a
  rw [←recoveredGroupPair_original] at h
  exact h

/-- The observed tail table has column degree one at the oriented join. -/
theorem labeled_tail_join_unit (l : HorizontalLabeledSector (n:=n) f C flip d m) (i : Fin 4) :
    let x := l.2.val.circle (horizontalCopyCircleEquiv (fun a => (l.1 a).val) flip ⟨i,orientedHeadRight flip i⟩)
    (∑r,((recoveredSectorTables l (i,false)) r x).val) = 1 := by
  let z := (labeledSectorGroups l i).2
  let w := z.1
  let A := chain (List.ofFn (fun j => Cactus.encode (w j).val))
  have hreg : A.RegularColumns := chain_regularColumns (by
    intro he
    have := congrArg List.length he
    simp at this) (by intro v hv; obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hv; exact Cactus.encode_regularColumns _)
  have he := labeled_tail_join_value l i
  dsimp only at he ⊢
  rw [←he]
  change (∑r,((wordShape w).placedIndex (TerminalChain.word_fourier_geometry (Nat.succ_pos n) w).1 z.2.1 z.2.2 r (z.2.2 A.toShape.left)).val) = 1
  exact (placed_column_total A.toShape (TerminalChain.word_fourier_geometry (Nat.succ_pos n) w).1
    z.2.1 z.2.2 A.toShape.left).trans ((regular_column_total A hreg A.toShape.left).trans (by rfl))

open private orientedCircleEquiv_block orientedCircleEquiv_val sigma_fin_eq from graph.recovered

theorem inner_join_eq_oriented_head {ts : Fin (4*(n+2)) → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (flip : Fin 4 → Bool) (i : Fin 4) :
    tailInnerJoin p flip i = Quotient.mk p.circle
      (horizontalCopyCircleEquiv ts flip ⟨i,orientedHeadRight flip i⟩) := by
  let a := orientedHeadRight (ts:=ts) flip i
  have hb : (horizontalCopyCircleEquiv ts flip ⟨i,a⟩).1 = finProdFinEquiv (i,if flip i then Fin.last (n+1) else 0) := by
    change finProdFinEquiv (i,((orientedCircleEquiv _ (flip i)) a).1) = _
    rw [orientedCircleEquiv_block]
    cases hi : flip i <;> simp [a]
  have hv : (horizontalCopyCircleEquiv ts flip ⟨i,a⟩).2.val = if flip i then 0 else 1 := by
    change ((recoveredFactorIso ts flip i _).circle ((orientedCircleEquiv _ (flip i)) a).2).val = _
    rw [recoveredFactorIso_circle_val,orientedCircleEquiv_val]
    cases hi : flip i <;> rfl
  cases hi : flip i
  · simp only [tailInnerJoin,hi,Bool.false_eq_true,ite_false]
    apply congrArg (Quotient.mk p.circle)
    simp only [hi,Bool.false_eq_true,ite_false] at hb hv
    exact sigma_fin_eq hb.symm hv.symm
  · simp only [tailInnerJoin,hi,ite_true]
    apply congrArg (Quotient.mk p.circle)
    simp only [hi,ite_true] at hb hv
    exact sigma_fin_eq hb.symm hv.symm

/-- The actual quotient label at the head–tail join is a unit-degree column
of the tail after recovering its two physical labeling injections. -/
theorem physical_tail_join_unit (w : Fin (4*(n+2)) → f.support)
    {p : TraceOverlapPattern (Shapes (fun a => (w a).val))}
    (h : recoveredPatternSector (fun a => (w a).val) C flip p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) (i : Fin 4) :
    (∑ r, ((physicalTable h (i,false) rs cs) r (cs (tailInnerJoin p flip i))).val) = 1 := by
  rw [inner_join_eq_oriented_head]
  have H := labeled_tail_join_unit (sectorFromClassLabels w h rs cs) i
  dsimp only at H
  rw [recoveredSectorTables_eq_physical] at H
  exact H

end EllipsoidFitting.Graph.OriginalEstimatesProof
