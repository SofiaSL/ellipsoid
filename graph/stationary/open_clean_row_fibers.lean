import graph.stationary.open_clean
import graph.wick.fresh_class
import graph.stationary.source_gram
import graph.finite.row_slot_substitution_no_return
import graph.finite.quotient.boundary_merge

/-!
# Open clean row fibers

This module collects the following parts, each in its own section:

- `open_clean_row_kernel`: Genuine generated row kernel for one open clean two-edge unit.  The only eligibility data are the original selected endpoint cross-mates. Every old and fresh original mate generator is accounted for i
- `open_clean_labels`: Complete numerical label split for the actual open clean primitive. Every old generated class remains arbitrary; the fresh row and two fresh coordinate classes are independent, as proved by the origin
- `open_clean_no_return`: Genuine all-source no-return preservation under a same-copy OPEN clean insertion. Coincident selected old rows are included; actual state zero slots retain their returns, and the new internal rows hav
- `open_clean_row_nonsingleton`: The open clean cell preserves every old row-class singleton status. Its only new class contains the two distinct actual fresh positions. The full nonsingleton predicate therefore holds in exactly the 
- `open_clean_row_fibers`: The generated row coproduct preserves the complete physical support of every old class.  The one new class has exactly two physical rows.
-/

/-! ## `open_clean_row_kernel` -/

section

/-! Genuine generated row kernel for one open clean two-edge unit.  The
only eligibility data are the original selected endpoint cross-mates.
Every old and fresh original mate generator is accounted for in both
kernel inclusions; no row-class or old-clean oracle is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean
open InitialWrapHermite CompressedLiftGram
variable {F R : Type} {n : ℕ}
private theorem openClean_fin_two_cases (j : Fin 2) : j=0 ∨ j=1 := by
  by_cases h : j=0
  · exact Or.inl h
  · right
    apply Fin.ext
    have hn : j.val≠0 := fun hh=>h (Fin.ext hh)
    have hj:=j.isLt
    omega

section Kernel
variable (r : F→ℕ) (a : F→ R⊕Fin 2) (B : Boundary n)
  (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (hP : CrossMates r B P)

noncomputable def quotientRowLabel (v : PhysicalRow R (n+2)) :
    Quotient (rowSetoid r a n P)⊕Fin 1 :=
  FreshClass.label (rowSetoid r a n P) (rowEquiv B) v

@[simp] theorem quotientRowLabel_old (v : PhysicalRow R n) :
    quotientRowLabel r a B P (rowEquiv B (.inl v))=.inl (Quotient.mk _ v) :=
  FreshClass.label_old ..
@[simp] theorem quotientRowLabel_fresh (j : Fin 2) :
    quotientRowLabel r a B P (rowEquiv B (.inr j))=.inr 0 :=
  FreshClass.label_fresh ..

theorem quotientRowLabel_old_slot (z : GlobalSlots (degree r n)) :
    quotientRowLabel r a B P (factorRow a (n+2) (cleanSlotEquiv r B.layout (.inl z)).1)=
      if SelectedSlot r B z then .inr 0 else .inl (Quotient.mk _ (factorRow a n z.1)) := by
  by_cases hz : SelectedSlot r B z
  · rw [ite_eq_left hz]
    obtain ⟨j,u,rfl⟩:=hz
    rw [cleanSlotRow_selected]
    exact quotientRowLabel_fresh r a B P j
  · rw [ite_eq_right hz,cleanSlotRow_not_selected r a B z hz]
    simpa only [rowEquiv_old] using quotientRowLabel_old r a B P (factorRow a n z.1)

include hP in
theorem selected_rows_related (j k u v : Fin 2) :
    (rowSetoid r a n P).r (factorRow a n (endpointSlot r (B.endpoint j) u).1)
      (factorRow a n (endpointSlot r (B.endpoint k) v).1) := by
  rw [factorRow_endpoint,factorRow_endpoint]
  have h:=crossMates_row r a B P hP
  fin_cases j <;> fin_cases k
  · exact (rowSetoid r a n P).refl _
  · exact h
  · exact (rowSetoid r a n P).symm h
  · exact (rowSetoid r a n P).refl _

include hP in
theorem rowSetoid_le_label :
    rowSetoid r a (n+2) (cleanRawInsert r B.layout B.side π P)≤
      Setoid.ker (quotientRowLabel r a B P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(cleanSlotEquiv r B.layout).surjective z
    cases z with
    | inl z=>
      change quotientRowLabel r a B P (factorRow a (n+2)
        ((cleanRawInsert r B.layout B.side π P).val (cleanSlotEquiv r B.layout (.inl z))).1)=_
      rw [cleanRawInsert_old,quotientRowLabel_old_slot,quotientRowLabel_old_slot]
      by_cases hz : SelectedSlot r B z
      · rw [ite_eq_left hz,ite_eq_left ((crossMates_selected r B P hP z).mpr hz)]
      · rw [ite_eq_right hz,ite_eq_right (fun h=>hz ((crossMates_selected r B P hP z).mp h))]
        exact congrArg Sum.inl (Quotient.sound (rowSetoid_mate r a n P z))
    | inr z=>
      obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramCorePathNewSlotEquiv B.side).surjective z
      change quotientRowLabel r a B P (factorRow a (n+2)
        ((cleanRawInsert r B.layout B.side π P).val
          (cleanSlotEquiv r B.layout (.inr (gramCorePathNewSlotEquiv B.side ((j,t),u))))).1)=_
      rw [cleanRawInsert_new,gramCorePathNewRawPairing_apply]
      rcases openClean_fin_two_cases j with rfl|rfl
      all_goals
        simp only [gramCorePathNewMate,ite_true,show (1:Fin 2)≠0 by decide,ite_false]
        rw [cleanSlotRow_new,cleanSlotRow_new]
        by_cases ht : t=0
        · rw [ite_eq_left ht,ite_eq_left ht]
          rw [←rowEquiv_old,←rowEquiv_old,quotientRowLabel_old,quotientRowLabel_old]
          first
          | exact congrArg Sum.inl (Quotient.sound (by
              simpa only [factorRow_endpoint] using selected_rows_related r a B P hP 1 0 0 0))
          | exact congrArg Sum.inl (Quotient.sound (by
              simpa only [factorRow_endpoint] using selected_rows_related r a B P hP 0 1 0 0))
        · rw [ite_eq_right ht,ite_eq_right ht]
          rw [←rowEquiv_new,←rowEquiv_new,quotientRowLabel_fresh,quotientRowLabel_fresh]

/-- The two fresh physical rows are joined by the genuine state-one mate. -/
theorem fresh_zero_one_related :
    (rowSetoid r a (n+2) (cleanRawInsert r B.layout B.side π P)).r
      (.inr (B.fresh 0)) (.inr (B.fresh 1)) := by
  have h:=rowSetoid_mate r a (n+2) (cleanRawInsert r B.layout B.side π P)
    (cleanSlotEquiv r B.layout (.inr (gramCorePathNewSlotEquiv B.side ((0,1),0))))
  rw [cleanRawInsert_new,gramCorePathNewRawPairing_apply] at h
  simp only [gramCorePathNewMate,ite_true] at h
  rw [cleanSlotRow_new,cleanSlotRow_new] at h
  simp only [show (1:Fin 2)≠0 by decide,ite_false] at h
  exact (rowSetoid r a (n+2) _).symm h

theorem fresh_rows_related (j k : Fin 2) :
    (rowSetoid r a (n+2) (cleanRawInsert r B.layout B.side π P)).r
      (rowEquiv B (.inr j)) (rowEquiv B (.inr k)) := by
  have h:=fresh_zero_one_related r a B π P
  fin_cases j <;> fin_cases k
  · exact (rowSetoid r a (n+2) _).refl _
  · exact h
  · exact (rowSetoid r a (n+2) _).symm h
  · exact (rowSetoid r a (n+2) _).refl _

/-- State zero reconnects the exact two old endpoint sample positions. -/
theorem old_zero_one_related :
    (rowSetoid r a (n+2) (cleanRawInsert r B.layout B.side π P)).r
      (rowMap B (.inr (FiniteOpenDoubleGap.endpointIndex (B.endpoint 0))))
      (rowMap B (.inr (FiniteOpenDoubleGap.endpointIndex (B.endpoint 1)))) := by
  have h:=rowSetoid_mate r a (n+2) (cleanRawInsert r B.layout B.side π P)
    (cleanSlotEquiv r B.layout (.inr (gramCorePathNewSlotEquiv B.side ((0,0),0))))
  rw [cleanRawInsert_new,gramCorePathNewRawPairing_apply] at h
  simp only [gramCorePathNewMate,ite_true] at h
  rw [cleanSlotRow_new,cleanSlotRow_new] at h
  simp only [ite_true] at h
  exact (rowSetoid r a (n+2) _).symm h

theorem old_selected_rows_related (j k u v : Fin 2) :
    (rowSetoid r a (n+2) (cleanRawInsert r B.layout B.side π P)).r
      (rowMap B (factorRow a n (endpointSlot r (B.endpoint j) u).1))
      (rowMap B (factorRow a n (endpointSlot r (B.endpoint k) v).1)) := by
  rw [factorRow_endpoint,factorRow_endpoint]
  have h:=old_zero_one_related r a B π P
  fin_cases j <;> fin_cases k
  · exact (rowSetoid r a (n+2) _).refl _
  · exact h
  · exact (rowSetoid r a (n+2) _).symm h
  · exact (rowSetoid r a (n+2) _).refl _

include hP in
theorem rowSetoid_old_lift : rowSetoid r a n P≤ Setoid.comap (rowMap B)
    (rowSetoid r a (n+2) (cleanRawInsert r B.layout B.side π P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    by_cases hz : SelectedSlot r B z
    · obtain ⟨j,u,hz⟩:=hz
      obtain ⟨k,v,hv⟩:=(crossMates_selected r B P hP z).mpr ⟨j,u,hz⟩
      rw [hv,hz]
      exact old_selected_rows_related r a B π P k j v u
    · have hm : ¬SelectedSlot r B (P.val z) := fun h=>hz ((crossMates_selected r B P hP z).mp h)
      have hg:=rowSetoid_mate r a (n+2) (cleanRawInsert r B.layout B.side π P)
        (cleanSlotEquiv r B.layout (.inl z))
      rw [cleanRawInsert_old,cleanSlotRow_not_selected r a B (P.val z) hm,
        cleanSlotRow_not_selected r a B z hz] at hg
      exact hg

include hP in
/-- The insertion adds exactly one row class, formed by the two fresh rows. -/
theorem isExtension : FreshClass.IsExtension (rowSetoid r a n P)
    (rowSetoid r a (n+2) (cleanRawInsert r B.layout B.side π P)) (rowEquiv B) :=
  ⟨rowSetoid_le_label r a B π P hP,
    fun h=>by rw [rowEquiv_old,rowEquiv_old]; exact rowSetoid_old_lift r a B π P hP h,
    fresh_rows_related r a B π P⟩

include hP in
noncomputable def rowQuotientEquiv :
    Quotient (rowSetoid r a (n+2) (cleanRawInsert r B.layout B.side π P))≃
      Quotient (rowSetoid r a n P)⊕Fin 1 :=
  (isExtension r a B π P hP).quotientEquiv

include hP in
@[simp] theorem rowQuotientEquiv_old (v : PhysicalRow R n) :
    rowQuotientEquiv r a B π P hP (Quotient.mk _ (rowMap B v))=.inl (Quotient.mk _ v) := by
  rw [←rowEquiv_old]; exact (isExtension r a B π P hP).quotientEquiv_old v

include hP in
@[simp] theorem rowQuotientEquiv_fresh (j : Fin 2) :
    rowQuotientEquiv r a B π P hP (Quotient.mk _ (.inr (B.fresh j)))=.inr 0 :=
  (isExtension r a B π P hP).quotientEquiv_fresh j

end Kernel
end EllipsoidFitting.Graph.StationaryGramSource.OpenClean

end

/-! ## `open_clean_labels` -/

section

/-! Complete numerical label split for the actual open clean primitive.
Every old generated class remains arbitrary; the fresh row and two fresh
coordinate classes are independent, as proved by the original kernels. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean
open InitialWrapHermite CompressedLiftGram
variable {F R C : Type} {n d m : ℕ}

structure CleanNumericalLabels (r : F→ℕ) (a : F→ R⊕Fin 2) (fc : F→ C)
    (U : Setoid C) (n : ℕ) (P : RawPairing r n) (d m : ℕ) where
  old : NumericalLabels r a fc U n P d m
  freshRow : Fin m
  freshCircle : Fin 2→ Fin d

@[ext] theorem CleanNumericalLabels.ext
    {r : F→ℕ} {a : F→ R⊕Fin 2} {fc : F→ C} {U : Setoid C} {P : RawPairing r n}
    {X Y : CleanNumericalLabels r a fc U n P d m}
    (ho : X.old=Y.old) (hr : X.freshRow=Y.freshRow) (hc : X.freshCircle=Y.freshCircle) : X=Y := by
  cases X
  cases Y
  cases ho
  cases hr
  cases hc
  rfl

section Labels
variable (r : F→ℕ) (a : F→ R⊕Fin 2) (fc : F→ C) (U : Setoid C)
  (B : Boundary n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (hP : CrossMates r B P)

noncomputable def cleanNumericalLabelsEquiv :
    NumericalLabels r a fc U (n+2) (cleanRawInsert r B.layout B.side π P) d m≃
      CleanNumericalLabels r a fc U n P d m where
  toFun X:={
    old:=(fun q=>X.1 ((rowQuotientEquiv r a B π P hP).symm (.inl q)),
      fun c=>X.2 ((circleQuotientEquiv r fc U B.layout B.side π P).symm (.inl c)))
    freshRow:=X.1 ((rowQuotientEquiv r a B π P hP).symm (.inr 0))
    freshCircle:=fun u=>X.2 ((circleQuotientEquiv r fc U B.layout B.side π P).symm (.inr u)) }
  invFun X:=(
    fun q=>Sum.elim X.old.1 (fun _=>X.freshRow) (rowQuotientEquiv r a B π P hP q),
    fun c=>Sum.elim X.old.2 X.freshCircle (circleQuotientEquiv r fc U B.layout B.side π P c))
  left_inv X:=by
    apply Prod.ext
    · funext q
      obtain ⟨z,rfl⟩:=(rowQuotientEquiv r a B π P hP).symm.surjective q
      cases z with
      | inl z=>simp only [Equiv.apply_symm_apply,Sum.elim_inl]
      | inr j=>
        have hj : j=0 := Subsingleton.elim _ _
        subst j
        simp only [Equiv.apply_symm_apply,Sum.elim_inr]
    · funext c
      obtain ⟨z,rfl⟩:=(circleQuotientEquiv r fc U B.layout B.side π P).symm.surjective c
      cases z <;> simp only [Equiv.apply_symm_apply,Sum.elim_inl,Sum.elim_inr]
  right_inv X:=by
    apply CleanNumericalLabels.ext
    · apply Prod.ext <;> funext q <;> simp only [Equiv.apply_symm_apply,Sum.elim_inl]
    · simp only [Equiv.apply_symm_apply,Sum.elim_inr]
    · funext u
      simp only [Equiv.apply_symm_apply,Sum.elim_inr]

include hP in
theorem cleanLabels_old_circle
    (X : NumericalLabels r a fc U (n+2) (cleanRawInsert r B.layout B.side π P) d m)
    (c : PhysicalCircle C n) :
    (cleanNumericalLabelsEquiv r a fc U B π P hP X).old.2 (Quotient.mk _ c)=
      X.2 (Quotient.mk _ (circleEquiv B.layout (.inl c))) := by
  change X.2 ((circleQuotientEquiv r fc U B.layout B.side π P).symm (.inl (Quotient.mk _ c)))=_
  have h:=circleQuotientEquiv_old r fc U B.layout B.side π P c
  rw [←h,Equiv.symm_apply_apply]

include hP in
theorem cleanLabels_new_circle
    (X : NumericalLabels r a fc U (n+2) (cleanRawInsert r B.layout B.side π P) d m)
    (j u : Fin 2) :
    (cleanNumericalLabelsEquiv r a fc U B π P hP X).freshCircle (gramCorePathNewCoordinateLabel π (j,u))=
      X.2 (Quotient.mk _ (circleEquiv B.layout (.inr (j,u)))) := by
  change X.2 ((circleQuotientEquiv r fc U B.layout B.side π P).symm
    (.inr (gramCorePathNewCoordinateLabel π (j,u))))=_
  have h:=circleQuotientEquiv_new r fc U B.layout B.side π P (j,u)
  rw [←h,Equiv.symm_apply_apply]

end Labels
end EllipsoidFitting.Graph.StationaryGramSource.OpenClean

end

/-! ## `open_clean_no_return` -/

section

/-! Genuine all-source no-return preservation under a same-copy OPEN
clean insertion. Coincident selected old rows are included; actual state
zero slots retain their returns, and the new internal rows have none. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean
open InitialWrapHermite CompressedLiftGram
variable {F R : Type} {n : ℕ}

theorem clean_noReturn_old_iff_and_fresh (r : F → ℕ) (a : F → R ⊕ Fin 2)
    (B : Boundary n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (hP : CrossMates r B P) :
    (∀ v,RowSlotSubstitution.NoReturnAt
      (fun z : GlobalSlots (degree r (n+2)) => factorRow a (n+2) z.1)
      (cleanRawInsert r B.layout B.side π P).val (rowEquiv B (.inl v)) ↔
      RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (degree r n) => factorRow a n z.1) P.val v) ∧
    ∀ j,RowSlotSubstitution.NoReturnAt
      (fun z : GlobalSlots (degree r (n+2)) => factorRow a (n+2) z.1)
      (cleanRawInsert r B.layout B.side π P).val (rowEquiv B (.inr j)) := by
  let E : GlobalSlots (degree r n) ⊕ ((Fin 2 × Fin 2) × Fin 2) ≃ GlobalSlots (degree r (n+2)) :=
    (Equiv.sumCongr (Equiv.refl _) (gramCorePathNewSlotEquiv B.side)).trans (cleanSlotEquiv r B.layout)
  apply RowSlotSubstitution.noReturn_old_iff_and_fresh P.val
    (cleanRawInsert r B.layout B.side π P).val E (rowEquiv B)
    (fun z => factorRow a n z.1) (fun z => factorRow a (n+2) z.1)
    (fun j u => endpointSlot r (B.endpoint j) u)
    (fun j => Sum.inr (FiniteOpenDoubleGap.endpointIndex (B.endpoint j)))
  · exact P.property.1
  · exact hP
  · intro j u
    exact factorRow_endpoint r a (B.endpoint j) u
  · intro z
    exact cleanRawInsert_old r B.layout B.side π P z
  · intro j t u
    fin_cases j
    · refine ⟨π u,?_⟩
      change (cleanRawInsert r B.layout B.side π P).val
        (cleanSlotEquiv r B.layout (.inr (gramCorePathNewSlotEquiv B.side ((0,t),u))))=_
      rw [cleanRawInsert_new,gramCorePathNewRawPairing_apply]
      simp only [gramCorePathNewMate,ite_true]
      rfl
    · refine ⟨π.symm u,?_⟩
      change (cleanRawInsert r B.layout B.side π P).val
        (cleanSlotEquiv r B.layout (.inr (gramCorePathNewSlotEquiv B.side ((1,t),u))))=_
      rw [cleanRawInsert_new,gramCorePathNewRawPairing_apply]
      simp only [gramCorePathNewMate,show (1 : Fin 2)≠0 by decide,ite_false]
      rfl
  · intro j u
    exact cleanSlotRow_selected r a B j u
  · intro z hz
    simp only [E,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply,rowEquiv_old]
    apply cleanSlotRow_not_selected r a B z
    rintro ⟨j,u,h⟩
    exact hz ⟨j,u,h.symm⟩
  · intro j t u
    simpa only [E,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,rowEquiv_old,rowEquiv_new] using cleanSlotRow_new r a B j t u

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean

end

/-! ## `open_clean_row_nonsingleton` -/

section

/-! The open clean cell preserves every old row-class singleton status.
Its only new class contains the two distinct actual fresh positions. The
full nonsingleton predicate therefore holds in exactly the same lower
and upper words, without a numerical label or intrinsic-clean premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean
open InitialWrapHermite CompressedLiftGram
variable {F R : Type} {n : ℕ}
section Rows
variable (r : F→ℕ) (a : F→ R⊕Fin 2) (B : Boundary n) (π : Equiv.Perm (Fin 2))
  (P : RawPairing r n) (hP : CrossMates r B P)

include hP in
theorem rowSetoid_old_iff (v w : PhysicalRow R n) :
    (rowSetoid r a (n+2) (cleanRawInsert r B.layout B.side π P)).r (rowMap B v) (rowMap B w)↔
      (rowSetoid r a n P).r v w := by
  constructor
  · intro h
    have hh:=congrArg (rowQuotientEquiv r a B π P hP) (Quotient.sound h)
    rw [rowQuotientEquiv_old,rowQuotientEquiv_old] at hh
    exact Quotient.exact (Sum.inl.inj hh)
  · exact fun h=>rowSetoid_old_lift r a B π P hP h

theorem rowMap_injective : Function.Injective (rowMap (R:=R) B) := by
  intro v w h
  apply Sum.inl_injective
  apply (rowEquiv (R:=R) B).injective
  simpa only [rowEquiv_old] using h

include hP in
theorem rowSetoid_fresh_not_old (j : Fin 2) (v : PhysicalRow R n) :
    ¬(rowSetoid r a (n+2) (cleanRawInsert r B.layout B.side π P)).r (.inr (B.fresh j)) (rowMap B v) := by
  intro h
  have hh:=congrArg (rowQuotientEquiv r a B π P hP) (Quotient.sound h)
  rw [rowQuotientEquiv_fresh,rowQuotientEquiv_old] at hh
  cases hh

include hP in
theorem noSingletonPhysicalRows_iff :
    (∀v : PhysicalRow R (n+2),∃w,w≠v ∧
      (rowSetoid r a (n+2) (cleanRawInsert r B.layout B.side π P)).r w v)↔
    (∀v : PhysicalRow R n,∃w,w≠v ∧ (rowSetoid r a n P).r w v) := by
  constructor
  · intro h v
    obtain ⟨w,hw,hr⟩:=h (rowMap B v)
    obtain ⟨z,rfl⟩:=(rowEquiv (R:=R) B).surjective w
    cases z with
    | inl w=>
      rw [rowEquiv_old] at hw hr
      exact ⟨w,(fun he=>hw (congrArg (rowMap B) he)),(rowSetoid_old_iff r a B π P hP w v).mp hr⟩
    | inr j=>
      rw [rowEquiv_new] at hr
      exact False.elim (rowSetoid_fresh_not_old r a B π P hP j v hr)
  · intro h v
    obtain ⟨z,rfl⟩:=(rowEquiv (R:=R) B).surjective v
    cases z with
    | inl v=>
      obtain ⟨w,hw,hr⟩:=h v
      rw [rowEquiv_old]
      exact ⟨rowMap B w,(fun he=>hw (rowMap_injective B he)),
        (rowSetoid_old_iff r a B π P hP w v).mpr hr⟩
    | inr j=>
      rw [rowEquiv_new]
      refine ⟨.inr (B.fresh j.rev),?_,?_⟩
      · intro he
        have hj:=B.fresh_injective (Sum.inr.inj he)
        fin_cases j <;> norm_num at hj
      · have hh:=fresh_zero_one_related r a B π P
        fin_cases j
        · exact (rowSetoid r a (n+2) _).symm hh
        · exact hh

end Rows
end EllipsoidFitting.Graph.StationaryGramSource.OpenClean

end

/-! ## `open_clean_row_fibers` -/

section

/-! The generated row coproduct preserves the complete physical support
of every old class.  The one new class has exactly two physical rows. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean
variable {F R : Type} {n : ℕ}
open StationaryGramSource

abbrev RowFiber (r : F→ℕ) (a : F→ R ⊕ Fin 2) (P : RawPairing r n)
    (v : PhysicalRow R n) := {w : PhysicalRow R n // (rowSetoid r a n P).r w v}

section Fibers
variable (r : F→ℕ) (a : F→ R ⊕ Fin 2) (B : Boundary n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
  (hP : CrossMates r B P)
include hP

noncomputable def oldRowFiberEquiv (v : PhysicalRow R n) :
    RowFiber r a P v≃RowFiber r a
      (cleanRawInsert r B.layout B.side π P)
      (rowEquiv B (.inl v)) :=
  (isExtension r a B π P hP).oldFiberEquiv v

theorem oldRowFiber_card (v : PhysicalRow R n) :
    Nat.card (RowFiber r a
      (cleanRawInsert r B.layout B.side π P)
      (rowEquiv B (.inl v)))=Nat.card (RowFiber r a P v) :=
  (isExtension r a B π P hP).oldFiber_card v

theorem freshRowFiber_card (k : Fin 2) : Nat.card (RowFiber r a
    (cleanRawInsert r B.layout B.side π P)
    (rowEquiv B (.inr k)))=2 := by
  rw [(isExtension r a B π P hP).freshFiber_card k,Nat.card_fin]
end Fibers

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean

end
