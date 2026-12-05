import graph.multi.walk.two.walk_clean_pendant_mate
import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.clean.stopped_last
import graph.multi.walk.clean.active_pair

/-!
# Walk

This module collects the following parts, each in its own section:

- `walk_clean_pendant_extrema`: Actual component and all-label metadata of the genuine clean unit. This is the literal retained-source port of the checked generator proof.
- `walk_clean_pendant_units`: The actual ALL-label map preserves every source/target copy and increments exactly the selected real component's excess-cell unit.
- `walk_raw_index_naturality`: Proved copy and width equalities reindex the literal two-walk clean insertion. No endpoint side or raw component is supplied as a codec field.
-/

/-! ## `walk_clean_pendant_extrema` -/

section

/-! Actual component and all-label metadata of the genuine clean unit.
This is the literal retained-source port of the checked generator proof. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left
  cleanOldEdge cleanOldEdge_left cleanFreshEdge cleanFreshEdge_zero
  cleanSelectedOriginalEdge cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I] {n k : ℕ}
section Extrema
variable (ρ : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree ρ l b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree ρ l b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv ρ l b c hbc n k P
local notation "Q" => rawInsert ρ l b c hbc p q side π P₀
local notation "E" => cleanEdgeCarrierEquiv ρ l b c hbc p q side π P₀
variable (anchor : Fin 2→ CleanEdge ρ (setLengths l b c n k)
    (rawPairingEquiv ρ l b c hbc n k P))
  (ha : ∀j,(anchor j).val=cleanSelectedOriginalEdge l b c hbc e f j)
  (hstop : ∀j (d : CleanEdge ρ (setLengths l b c n k)
      (rawPairingEquiv ρ l b c hbc n k P)),
    ¬(CleanGoodEnd ρ α (setLengths l b c n k)
        (rawPairingEquiv ρ l b c hbc n k P) (anchor j,side j) ∧
      gramChronologicalNeighbor (setLengths l b c n k) (anchor j).val (side j)=some d.val))
variable (a : CleanEdge ρ (setLengths l b c n k)
    (rawPairingEquiv ρ l b c hbc n k P))
  (hprimary : anchor 0=(cleanStrandLast ρ α (setLengths l b c n k)
    (rawPairingEquiv ρ l b c hbc n k P) a).val)
  (hside : side 0=1)
include π hP ha hstop hprimary hside

omit π hP ha hstop hprimary in
private theorem primary_pivot : p=e.succ := by
  simp only [StationaryTwoWalkSource.endpointIndex,hside,show (1 : Fin 2)≠0 by decide,ite_false]

omit [Fintype I] hP ha hstop hprimary in
private theorem primary_fresh_position : (E (.inr 0)).val.2.val=e.val+1 := by
  change (cleanFreshEdge l b c hbc p q 0).2.val=e.val+1
  rw [cleanFreshEdge_zero,primary_pivot e side hside]
  rfl

omit hP hstop in
private theorem old_primary_component_image_lt (d : CleanEdge ρ low P₀)
    (hd : (cleanStrandSetoid ρ α low P₀).r (anchor 0) d) :
    (E (.inl d)).val.2.val<(E (.inr 0)).val.2.val := by
  have hc:=cleanStrand_related_copy ρ α low P₀ hd
  rw [ha 0,cleanSelectedOriginalEdge_zero] at hc
  have hda : (cleanStrandSetoid ρ α low P₀).r a d:=
    (cleanStrandSetoid ρ α low P₀).trans
      (by rw [hprimary];exact (cleanStrandLast ρ α low P₀ a).property) hd
  have hp:=cleanStrand_position_le_last ρ α low P₀ a ⟨d,hda⟩
  rw [←hprimary,ha 0,cleanSelectedOriginalEdge_zero] at hp
  rcases d with ⟨⟨i,d⟩,hdc⟩
  change b=i at hc
  subst i
  let d0 : Fin n:=⟨d.val,by simpa only [setLengths_left l b c hbc n k] using d.isLt⟩
  change (cleanOldEdge l b c hbc p q (⟨b,d⟩ : Edge low)).2.val<_
  have he : (⟨b,d⟩ : Edge low)=
      ⟨b,⟨d0.val,by simpa only [setLengths_left l b c hbc n k] using d0.isLt⟩⟩:=rfl
  rw [primary_fresh_position ρ l b c hbc e f side π P hside,
    he,cleanOldEdge_left,primary_pivot e side hside]
  have hde : d0≤ e:=hp
  rw [Fin.succAbove_succ_of_le e d0 hde]
  change d0.val< e.val+1
  exact Nat.lt_succ_of_le hp

/-- The genuine upper last cell is exactly the fresh primary original
edge. This is the canonical writer address recovered by the reader. -/
theorem clean_pendant_actual_last :
    (cleanStrandLast ρ α up Q (E (.inl (anchor 0)))).val=E (.inr 0) := by
  have hnew : (cleanStrandSetoid ρ α up Q).r (E (.inl (anchor 0))) (E (.inr 0)):=
    Relation.EqvGen.rel _ _
      ((clean_pendant_fresh_old_step_iff ρ α l b c hbc e f side π P hP anchor ha hstop 0 (anchor 0)).mpr rfl).symm
  let z : CleanStrandComponent ρ α up Q (E (.inl (anchor 0))):=⟨E (.inr 0),hnew⟩
  have hmax (y : CleanStrandComponent ρ α up Q (E (.inl (anchor 0)))) :
      y.val.val.2.val≤(E (.inr 0)).val.2.val := by
    obtain ⟨x,hx⟩:=(E).surjective y.val
    have hr : (PendantComponent.upperSetoid (CleanStrandStep ρ α low P₀) anchor).r (.inl (anchor 0)) x:=
      (clean_pendant_related_iff ρ α l b c hbc e f side π P hP anchor ha hstop _ _).mp
        (by
          change Relation.EqvGen (CleanStrandStep ρ α up Q) (E (.inl (anchor 0))) (E x)
          rw [hx]
          exact y.property)
    have hl:=PendantComponent.upper_le_collapse (CleanStrandStep ρ α low P₀) anchor hr
    change (cleanStrandSetoid ρ α low P₀).r (anchor 0) (PendantComponent.collapse anchor x) at hl
    rw [←hx]
    cases x with
    | inl d=>exact (old_primary_component_image_lt ρ α l b c hbc e f side π P anchor ha a hprimary hside d hl).le
    | inr j=>
      fin_cases j
      · exact le_refl _
      · have hc:=cleanStrand_related_copy ρ α low P₀ hl
        change (anchor 0).val.1=(anchor 1).val.1 at hc
        rw [ha 0,ha 1] at hc
        change (cleanSelectedOriginalEdge l b c hbc e f 0).1=(cleanSelectedOriginalEdge l b c hbc e f 1).1 at hc
        rw [cleanSelectedOriginalEdge_zero,cleanSelectedOriginalEdge_one] at hc
        exact (hbc hc).elim
  have hpos : cleanStrandPosition ρ up Q (cleanStrandLast ρ α up Q (E (.inl (anchor 0)))).val=
      cleanStrandPosition ρ up Q z.val:=
    Nat.le_antisymm (hmax _) (cleanStrand_position_le_last ρ α up Q (E (.inl (anchor 0))) z)
  exact congrArg Subtype.val (cleanStrandPosition_component_injective ρ α up Q (E (.inl (anchor 0))) hpos)

end Extrema
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_clean_pendant_units` -/

section

/-! The actual ALL-label map preserves every source/target copy and
increments exactly the selected real component's excess-cell unit. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths cleanOldEdge
  cleanSelectedOriginalEdge cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I] {n k : ℕ}
section Units
variable (ρ : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree ρ l b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree ρ l b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv ρ l b c hbc n k P
local notation "Q" => rawInsert ρ l b c hbc p q side π P₀
local notation "E" => cleanEdgeCarrierEquiv ρ l b c hbc p q side π P₀
variable (anchor : Fin 2→ CleanEdge ρ (setLengths l b c n k)
    (rawPairingEquiv ρ l b c hbc n k P))
  (ha : ∀j,(anchor j).val=cleanSelectedOriginalEdge l b c hbc e f j)
  (hstop : ∀j (d : CleanEdge ρ (setLengths l b c n k)
      (rawPairingEquiv ρ l b c hbc n k P)),
    ¬(CleanGoodEnd ρ α (setLengths l b c n k)
        (rawPairingEquiv ρ l b c hbc n k P) (anchor j,side j) ∧
      gramChronologicalNeighbor (setLengths l b c n k) (anchor j).val (side j)=some d.val))
include hP ha hstop
local notation "C" => cleanPendantStrandEquiv ρ α l b c hbc e f side π P hP anchor ha hstop

variable {N : ℕ} (A : CleanRunLabels ρ α (setLengths l b c n k)
  (rawPairingEquiv ρ l b c hbc n k P) N)
local notation "Aup" => cleanPendantRunLabelsEquiv ρ α l b c hbc e f side π P hP anchor ha hstop N A

theorem clean_pendant_labeledStrand (j : Fin N) (t : Fin 2) :
    C (cleanLabeledStrand ρ α up Q Aup j t)=cleanLabeledStrand ρ α low P₀ A j t:=by
  apply A.val.injective
  have he:=cleanPendantRunLabelsEquiv_apply ρ α l b c hbc e f side π P hP anchor ha hstop
    A (cleanLabeledStrand ρ α up Q Aup j t)
  exact he.symm.trans ((Aup).val.apply_symm_apply (j,t) |>.trans (A.val.apply_symm_apply (j,t)).symm)

theorem cleanPendantStrandEquiv_copy (z : CleanStrandClass ρ α up Q) :
    cleanStrandCopy ρ α up Q z=cleanStrandCopy ρ α low P₀ (C z):=by
  refine Quotient.inductionOn z ?_
  intro a
  obtain ⟨x,rfl⟩:=(E).surjective a
  cases x with
  | inl a=>
    rw [cleanPendantStrandEquiv_old]
    change (cleanOldEdge l b c hbc p q a.val).1=a.val.1
    rfl
  | inr j=>
    rw [cleanPendantStrandEquiv_fresh]
    fin_cases j
    · change b=(anchor 0).val.1
      have hh:=congrArg (fun a : Edge low=>a.1) (ha 0)
      simpa only [cleanSelectedOriginalEdge_zero] using hh.symm
    · change c=(anchor 1).val.1
      have hh:=congrArg (fun a : Edge low=>a.1) (ha 1)
      simpa only [cleanSelectedOriginalEdge_one] using hh.symm

theorem cleanPendantRunLabelsEquiv_source (j : Fin N) :
    cleanRunSource ρ α up Q Aup j=cleanRunSource ρ α low P₀ A j:=
  (cleanPendantStrandEquiv_copy ρ α l b c hbc e f side π P hP anchor ha hstop
    (cleanLabeledStrand ρ α up Q Aup j 0)).trans
      (congrArg (cleanStrandCopy ρ α low P₀)
        (clean_pendant_labeledStrand ρ α l b c hbc e f side π P hP anchor ha hstop A j 0))

theorem cleanPendantRunLabelsEquiv_target (j : Fin N) :
    cleanRunTarget ρ α up Q Aup j=cleanRunTarget ρ α low P₀ A j:=
  (cleanPendantStrandEquiv_copy ρ α l b c hbc e f side π P hP anchor ha hstop
    (cleanLabeledStrand ρ α up Q Aup j 1)).trans
      (congrArg (cleanStrandCopy ρ α low P₀)
        (clean_pendant_labeledStrand ρ α l b c hbc e f side π P hP anchor ha hstop A j 1))

variable (i : Fin N) (hlabels : ∀t,A.val (Quotient.mk _ (anchor t))=(i,t))

omit hP ha hstop in
include hlabels in
private theorem anchor_related_iff (a : CleanEdge ρ low P₀) (j : Fin N)
    (hA : A.val (Quotient.mk _ a)=(j,0)) (t : Fin 2) :
    (cleanStrandSetoid ρ α low P₀).r a (anchor t)↔i=j ∧t=0:=by
  constructor
  · intro h
    have he : (j,(0 : Fin 2))=(i,t):=
      hA.symm.trans ((congrArg A.val (Quotient.sound h)).trans (hlabels t))
    exact ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
  · rintro ⟨hij,ht⟩
    apply Quotient.exact
    apply A.val.injective
    exact hA.trans ((Prod.ext hij.symm ht.symm).trans (hlabels t).symm)

omit hP ha hstop in
include hlabels in
private theorem eligible_anchor_card (a : CleanEdge ρ low P₀) (j : Fin N)
    (hA : A.val (Quotient.mk _ a)=(j,0)) :
    Nat.card {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}=
      if i=j then 1 else 0:=by
  by_cases hij : i=j
  · let : Unique {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}:={
      default:=⟨0,(anchor_related_iff ρ α l b c hbc P anchor A i hlabels a j hA 0).mpr ⟨hij,rfl⟩⟩
      uniq:=fun t=>Subtype.ext ((anchor_related_iff ρ α l b c hbc P anchor A i hlabels a j hA t.val).mp t.property).2 }
    rw [ite_eq_left hij]
    exact Nat.card_unique
  · let : IsEmpty {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}:=
      ⟨fun t=>hij ((anchor_related_iff ρ α l b c hbc P anchor A i hlabels a j hA t.val).mp t.property).1⟩
    simp [hij]

include hlabels in
theorem cleanPendantRunLabelsEquiv_units (j : Fin N) :
    cleanRunUnits ρ α up Q Aup j=cleanRunUnits ρ α low P₀ A j+if i=j then 1 else 0:=by
  let a:=cleanLabeledRepresentative ρ α low P₀ A j 0
  have hA : A.val (Quotient.mk _ a)=(j,0):=by
    rw [cleanLabeledRepresentative_class]
    exact A.val.apply_symm_apply _
  have hOldLabel : (Aup).val (Quotient.mk _ (E (.inl a)))=(j,0):=
    (cleanPendantRunLabelsEquiv_apply ρ α l b c hbc e f side π P hP anchor ha hstop A _).trans
      ((congrArg A.val (cleanPendantStrandEquiv_old ρ α l b c hbc e f side π P hP anchor ha hstop a)).trans hA)
  have hUpper : cleanLabeledStrand ρ α up Q Aup j 0=Quotient.mk _ (E (.inl a)):=
    (Aup).val.injective (((Aup).val.apply_symm_apply (j,0)).trans hOldLabel.symm)
  have hUpLen : cleanStrandClassLength ρ α up Q (cleanLabeledStrand ρ α up Q Aup j 0)=
      cleanStrandLength ρ α up Q (E (.inl a)):=
    (congrArg (cleanStrandClassLength ρ α up Q) hUpper).trans
      (cleanStrandClassLength_mk ρ α up Q (E (.inl a)))
  have hLowLen : cleanStrandClassLength ρ α low P₀ (cleanLabeledStrand ρ α low P₀ A j 0)=
      cleanStrandLength ρ α low P₀ a:=
    (congrArg (cleanStrandClassLength ρ α low P₀)
      (cleanLabeledRepresentative_class ρ α low P₀ A j 0).symm).trans
        (cleanStrandClassLength_mk ρ α low P₀ a)
  have hc:=clean_pendant_component_card ρ α l b c hbc e f side π P hP anchor ha hstop a
  rw [eligible_anchor_card ρ α l b c hbc P anchor A i hlabels a j hA] at hc
  have hp:=cleanStrandLength_pos ρ α low P₀ a
  change cleanStrandClassLength ρ α up Q (cleanLabeledStrand ρ α up Q Aup j 0)-1=
    cleanStrandClassLength ρ α low P₀ (cleanLabeledStrand ρ α low P₀ A j 0)-1+if i=j then 1 else 0
  rw [hUpLen,hLowLen]
  omega
end Units
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_raw_index_naturality` -/

section

/-! Proved copy and width equalities reindex the literal two-walk clean
insertion. No endpoint side or raw component is supplied as a codec field. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {F I : Type} [Fintype I] {n k m h : ℕ}

omit [Fintype I] in
theorem rawInsert_index_natural (r : F→ℕ) (l l' : I→ℕ) (b c b' c' : I)
    (hbc : b≠c) (hbc' : b'≠c') (hb : b=b') (hc : c=c') (hn : n=m) (hk : k=h)
    (p : Fin (n+1)) (q : Fin (k+1))
    (hlow : setLengths l b c n k=setLengths l' b' c' m h)
    (hup : setLengths l b c (n+1) (k+1)=setLengths l' b' c' (m+1) (h+1))
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r (setLengths l b c n k)) :
    rawLengthCast r hup (rawInsert r l b c hbc p q side π P)=
      rawInsert r l' b' c' hbc' (Fin.cast (congrArg (fun z : ℕ=>z+1) hn) p)
        (Fin.cast (congrArg (fun z : ℕ=>z+1) hk) q) side π (rawLengthCast r hlow P):=by
  cases hb
  cases hc
  cases hn
  cases hk
  exact rawInsert_lengthCast r l l' b c hbc p q side π hlow hup P

omit [Fintype I] in
/-- Literal retained-edge naturality also carries the proved copy and width equalities. -/
theorem cleanOldEdge_index_cast (l l' : I→ℕ) (b c b' c' : I)
    (hbc : b≠c) (hbc' : b'≠c') (hb : b=b') (hc : c=c') (hn : n=m) (hk : k=h)
    (p : Fin (n+1)) (q : Fin (k+1))
    (hlow : setLengths l b c n k=setLengths l' b' c' m h)
    (hup : setLengths l b c (n+1) (k+1)=setLengths l' b' c' (m+1) (h+1))
    (a : Edge (setLengths l b c n k)) :
    edgeLengthCast hup (CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge l b c hbc p q a)=
      CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge l' b' c' hbc'
        (Fin.cast (congrArg (fun z : ℕ=>z+1) hn) p)
        (Fin.cast (congrArg (fun z : ℕ=>z+1) hk) q) (edgeLengthCast hlow a):=by
  cases hb
  cases hc
  cases hn
  cases hk
  exact cleanOldEdge_lengthCast l l' b c hbc p q hlow hup a
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end
