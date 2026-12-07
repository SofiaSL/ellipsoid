import graph.multi.walk.source_model
import graph.multi.walk.selected.general
import graph.offdiag.schur.two.walk_clean
import graph.stationary.two_walk_clean_row_fibers

/-!
# Two walk

The selection of two distinct walks `b` and `c` of a multi-walk source: the instance of
`Selection` for the decomposition `walkSplit b c` of the walks into `b`, `c` and the others, with
the two-walk stationary model identified with the multi-walk model over `Fin 2`.

- `two_walk_chart`: the factor and slot charts. Every source factor and every factor of an
  unselected walk is retained with its original color.
- `two_walk_rows`: the row chart. Every source attachment and every unselected walk position is
  retained, and the generated row relations correspond.
-/

/-! ## `two_walk_chart` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right setLengths_other setLengths_restore)
variable {F I : Type}

abbrev RetainedFactor (l : I→ℕ) (b c : I):=MultiWalkSource.Factor F I (setLengths l b c 0 0)
noncomputable def retainedDegree (r : F→ℕ) (l : I→ℕ) (b c : I) :
    RetainedFactor (F:=F) l b c→ℕ:=MultiWalkSource.degree r (setLengths l b c 0 0)

/-- Classify a walk as `b`, `c` or another walk. -/
noncomputable def walkClass (b c : I) (i : I) : {j : I // j≠b ∧ j≠c}⊕Fin 2 :=
  if hb : i=b then .inr 0 else if hc : i=c then .inr 1 else .inl ⟨i,hb,hc⟩

/-- The walks `b`, `c` and the other walks. -/
noncomputable def walkSplit (b c : I) (hbc : b≠c) : {j : I // j≠b ∧ j≠c}⊕Fin 2≃I where
  toFun
    | .inl j=>j.val
    | .inr k=>if k=0 then b else c
  invFun:=walkClass b c
  left_inv:=by
    rintro (⟨j,hb,hc⟩|k)
    · simp [walkClass,hb,hc]
    · fin_cases k <;> simp [walkClass,Ne.symm hbc]
  right_inv i:=by
    unfold walkClass
    split_ifs with hb hc <;> simp [*]

theorem walkLengths (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    Selection.Lengths (walkSplit b c hbc) (setLengths l b c n m) (setLengths l b c 0 0) ![n,m]
      (fun j=>l j.val) where
  sel k:=by fin_cases k <;> simp [walkSplit,setLengths_left l b c hbc,setLengths_right]
  zero k:=by fin_cases k <;> simp [walkSplit,setLengths_left l b c hbc,setLengths_right]
  kept j:=by simp [walkSplit,setLengths_other l b c j.val _ _ j.property.1 j.property.2]
  row j:=by simp [walkSplit,setLengths_other l b c j.val _ _ j.property.1 j.property.2]

/-- The two-walk stationary model is the multi-walk model over `Fin 2`. -/
def twoFactorEquiv (G : Type) (n m : ℕ) :
    StationaryTwoWalkSource.Factor G n m≃MultiWalkSource.Factor G (Fin 2) ![n,m] where
  toFun
    | .inl g=>.inl g
    | .inr (.inl e,u)=>.inr ⟨0,(e,u)⟩
    | .inr (.inr e,u)=>.inr ⟨1,(e,u)⟩
  invFun
    | .inl g=>.inl g
    | .inr ⟨j,(e,u)⟩=>match j,e with
      | 0,e=>.inr (.inl e,u)
      | 1,e=>.inr (.inr e,u)
  left_inv:=by rintro (g|⟨e|e,u⟩) <;> rfl
  right_inv:=by
    rintro (g|⟨j,e,u⟩)
    · rfl
    · fin_cases j <;> rfl

noncomputable def factorEquiv (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.Factor (RetainedFactor (F:=F) l b c) n m≃
      MultiWalkSource.Factor F I (setLengths l b c n m):=
  (twoFactorEquiv _ n m).trans (Selection.factorEquiv (walkLengths l b c hbc n m))

noncomputable def factorForward (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.Factor (RetainedFactor (F:=F) l b c) n m→
      MultiWalkSource.Factor F I (setLengths l b c n m) := factorEquiv l b c hbc n m

/-- A factor of another walk keeps its walk and its position. -/
theorem factorForward_other (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) {j : I}
    (e : Fin (setLengths l b c 0 0 j)) (u : Fin 4) :
    factorForward (F:=F) l b c hbc n m (.inl (.inr ⟨j,(e,u)⟩))=
      .inr ⟨j,(⟨e.val,(walkLengths l b c hbc n m).lt_of_retained e.isLt⟩,u)⟩ := rfl

theorem factorEquiv_degree (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (x : StationaryTwoWalkSource.Factor (RetainedFactor (F:=F) l b c) n m) :
    MultiWalkSource.degree r (setLengths l b c n m) (factorEquiv l b c hbc n m x)=
      StationaryTwoWalkSource.degree (retainedDegree r l b c) n m x:=by
  rcases x with (x|x)|⟨e|e,u⟩ <;> rfl

noncomputable def slotEquiv (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n m)≃
      GlobalSlots (MultiWalkSource.degree r (setLengths l b c n m)):=
  OriginalColorChart.slotEquiv _ _ (factorEquiv l b c hbc n m) (factorEquiv_degree r l b c hbc n m)

theorem slotEquiv_factor (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n m)) :
    (slotEquiv r l b c hbc n m z).1=factorEquiv l b c hbc n m z.1:=rfl

@[simp] theorem slotEquiv_source (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (f : F) (u : Fin (r f)) :
    slotEquiv r l b c hbc n m ⟨.inl (.inl f),u⟩=⟨.inl f,u⟩:=rfl

noncomputable def rawPairingEquiv (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n m≃
      MultiWalkSource.RawPairing r (setLengths l b c n m):=
  OriginalColorChart.rawPairingEquiv _ _ (factorEquiv l b c hbc n m) (factorEquiv_degree r l b c hbc n m)

theorem rawPairingEquiv_mate (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n m)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n m)) :
    (rawPairingEquiv r l b c hbc n m P).val (slotEquiv r l b c hbc n m z)=
      slotEquiv r l b c hbc n m (P.val z):=
  OriginalColorChart.rawPairingEquiv_mate _ _ (factorEquiv l b c hbc n m)
    (factorEquiv_degree r l b c hbc n m) P z
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `two_walk_rows` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right setLengths_other)
variable {F R I : Type}

abbrev RetainedRow (l : I→ℕ) (b c : I) := R ⊕ EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk.OtherWalkRows l b c

/-- Two-walk stationary rows are the multi-walk rows over `Fin 2`. -/
def twoRowEquiv (S : Type) (n m : ℕ) :
    StationaryTwoWalkSource.PhysicalRow S n m≃MultiWalkSource.Row S (Fin 2) ![n,m] where
  toFun
    | .inl q=>.inl q
    | .inr (.inl q)=>.inr ⟨0,q⟩
    | .inr (.inr q)=>.inr ⟨1,q⟩
  invFun
    | .inl q=>.inl q
    | .inr ⟨j,q⟩=>match j,q with
      | 0,q=>.inr (.inl q)
      | 1,q=>.inr (.inr q)
  left_inv:=by rintro (q|q|q) <;> rfl
  right_inv:=by
    rintro (q|⟨j,q⟩)
    · rfl
    · fin_cases j <;> rfl

noncomputable def rowEquiv (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.PhysicalRow (RetainedRow (R:=R) l b c) n m≃
      MultiWalkSource.Row R I (setLengths l b c n m) :=
  (twoRowEquiv _ n m).trans (Selection.rowEquiv (walkLengths l b c hbc n m))

theorem walkClass_zero (l : I→ℕ) (b c : I) (i : I) (k : Fin 2) (h : walkClass b c i=.inr k) :
    setLengths l b c 0 0 i=0 := by
  unfold walkClass at h
  split_ifs at h with hb hc
  · subst hb; simp [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength]
  · subst hc; simp [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength]

theorem walkClass_kept (l : I→ℕ) (b c : I) (i : I) (j : {j : I // j≠b ∧ j≠c})
    (h : walkClass b c i=.inl j) : l j.val=setLengths l b c 0 0 i := by
  unfold walkClass at h
  split_ifs at h with hb hc
  cases h
  exact (setLengths_other l b c i 0 0 hb hc).symm

noncomputable def retainedAttachment (α : F→ Attachment R I) (l : I→ℕ) (b c : I) :
    RetainedFactor (F:=F) l b c→ RetainedRow (R:=R) l b c⊕(Fin 2×Fin 2) :=
  Selection.retainedAttachment (walkClass b c) (walkClass_zero l b c) (walkClass_kept l b c) α

theorem two_factorRow {G S : Type} (a : G→ Attachment S (Fin 2)) (n m : ℕ)
    (z : StationaryTwoWalkSource.Factor G n m) :
    twoRowEquiv S n m (StationaryTwoWalkSource.factorRow a n m z)=
      MultiWalkSource.factorRow a ![n,m] (twoFactorEquiv G n m z) := by
  rcases z with g|⟨e|e,u⟩
  · rcases ha : a g with q|⟨j,t⟩
    · simp [StationaryTwoWalkSource.factorRow,MultiWalkSource.factorRow,ha,attachRow,twoRowEquiv,
        twoFactorEquiv]
    · fin_cases j <;> simp [StationaryTwoWalkSource.factorRow,MultiWalkSource.factorRow,ha,attachRow,
        twoRowEquiv,twoFactorEquiv,StationaryTwoWalkSource.walkEndpoint] <;> rfl
  · rfl
  · rfl

theorem factorRow_chart (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (z : StationaryTwoWalkSource.Factor (RetainedFactor (F:=F) l b c) n m) :
    rowEquiv (R:=R) l b c hbc n m (StationaryTwoWalkSource.factorRow (retainedAttachment α l b c) n m z)=
      MultiWalkSource.factorRow α (setLengths l b c n m) (factorEquiv l b c hbc n m z):=by
  change Selection.rowEquiv (walkLengths l b c hbc n m) (twoRowEquiv _ n m
    (StationaryTwoWalkSource.factorRow (retainedAttachment α l b c) n m z))=_
  rw [two_factorRow]
  exact Selection.factorRow_chart (walkLengths l b c hbc n m) α _

theorem slotRow_chart (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n m)) :
    rowEquiv (R:=R) l b c hbc n m (StationaryTwoWalkSource.factorRow (retainedAttachment α l b c) n m z.1)=
      MultiWalkSource.factorRow α (setLengths l b c n m) (slotEquiv r l b c hbc n m z).1:=by
  rw [slotEquiv_factor,factorRow_chart]

section Chart
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n m)

theorem rowSetoid_chart_iff
    (x y : StationaryTwoWalkSource.PhysicalRow (RetainedRow (R:=R) l b c) n m) :
    (StationaryTwoWalkSource.rowSetoid (retainedDegree r l b c) (retainedAttachment α l b c) n m P).r x y↔
      (MultiWalkSource.rowSetoid r α (setLengths l b c n m) (rawPairingEquiv r l b c hbc n m P)).r
        (rowEquiv (R:=R) l b c hbc n m x) (rowEquiv (R:=R) l b c hbc n m y):=
  MateSetoid.rel_iff_of_chart (slotEquiv r l b c hbc n m) (rowEquiv (R:=R) l b c hbc n m)
    (fun z=>(slotRow_chart r α l b c hbc n m z).symm) (rawPairingEquiv_mate r l b c hbc n m P) x y

noncomputable def rowQuotientChartEquiv :
    Quotient (StationaryTwoWalkSource.rowSetoid (retainedDegree r l b c) (retainedAttachment α l b c) n m P)≃
      Quotient (MultiWalkSource.rowSetoid r α (setLengths l b c n m) (rawPairingEquiv r l b c hbc n m P)):=
  Quotient.congr (rowEquiv (R:=R) l b c hbc n m) (rowSetoid_chart_iff r α l b c hbc n m P)
end Chart
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end
