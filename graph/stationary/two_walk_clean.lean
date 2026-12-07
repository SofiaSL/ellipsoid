import graph.wick.fresh_class
import graph.wick.glue
import graph.offdiag.gram.core.source_root_slices
import graph.offdiag.gram.core.path

/-!
# Two walk clean

This module collects the following parts, each in its own section:

- `two_walk_clean_slots`: A literal one-edge gap in each of two distinct open walks.  Arbitrary retained original Hermite factors keep their degrees and identities.
- `two_walk_clean_raw`: Full original-color raw clean insertion in two distinct walks.  The only fresh symbol is the common two-port permutation; both it and every old original mate are recoverable from the output in the fix
- `two_walk_clean_circles`: The actual circle relation of a two-walk clean insertion has two fresh classes. Retained original circle relations remain arbitrary and all old/new original mate generators are accounted for literally
- `two_walk_clean_erasure`: Genuine reverse restriction of an arbitrary original upper word. The eight literal fresh mates determine a closed block; involutivity then forces every old mate to remain old. No row or quotient premi
-/

/-! ## `two_walk_clean_slots` -/

section

/-! A literal one-edge gap in each of two distinct open walks.  Arbitrary
retained original Hermite factors keep their degrees and identities. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open CompressedLiftGram InitialWrapHermite
variable {F : Type} {n m : ℕ}

abbrev Edge (n m : ℕ) := Fin n ⊕ Fin m
abbrev Factor (F : Type) (n m : ℕ) := F ⊕ (Edge n m × Fin 4)
def degree (r : F → ℕ) (n m : ℕ) : Factor F n m → ℕ := Sum.elim r (fun _=>1)
abbrev RawPairing (r : F → ℕ) (n m : ℕ) :=
  Wick.Pairing (fun z : GlobalSlots (degree r n m)=>z.1)

def edgeForward (p : Fin (n+1)) (q : Fin (m+1)) :
    Edge n m ⊕ Fin 2 → Edge (n+1) (m+1)
  | .inl (.inl e)=>.inl (p.succAbove e)
  | .inl (.inr e)=>.inr (q.succAbove e)
  | .inr j=>if j=0 then .inl p else .inr q

theorem edgeForward_injective (p : Fin (n+1)) (q : Fin (m+1)) :
    Function.Injective (edgeForward p q) := by
  intro x y h
  cases x with
  | inl x=>
    cases x with
    | inl e=>
      cases y with
      | inl y=>
        cases y with
        | inl f=>
          exact congrArg (fun a : Fin n=>(Sum.inl (Sum.inl a) : Edge n m ⊕ Fin 2))
            (Fin.succAbove_right_injective (Sum.inl.inj h))
        | inr f=>cases h
      | inr j=>
        fin_cases j
        · exact False.elim (Fin.succAbove_ne p e (Sum.inl.inj h))
        · cases h
    | inr e=>
      cases y with
      | inl y=>
        cases y with
        | inl f=>cases h
        | inr f=>
          exact congrArg (fun a : Fin m=>(Sum.inl (Sum.inr a) : Edge n m ⊕ Fin 2))
            (Fin.succAbove_right_injective (Sum.inr.inj h))
      | inr j=>
        fin_cases j
        · cases h
        · exact False.elim (Fin.succAbove_ne q e (Sum.inr.inj h))
  | inr i=>
    cases y with
    | inl y=>
      cases y with
      | inl e=>
        fin_cases i
        · exact False.elim (Fin.succAbove_ne p e (Sum.inl.inj h.symm))
        · cases h
      | inr e=>
        fin_cases i
        · cases h
        · exact False.elim (Fin.succAbove_ne q e (Sum.inr.inj h.symm))
    | inr j=>
      fin_cases i <;> fin_cases j <;> simp [edgeForward] at h ⊢

theorem edgeForward_surjective (p : Fin (n+1)) (q : Fin (m+1)) :
    Function.Surjective (edgeForward p q) := by
  intro x
  cases x with
  | inl e=>
    by_cases he : e=p
    · subst e
      exact ⟨.inr 0,rfl⟩
    · obtain ⟨a,ha⟩:=Fin.exists_succAbove_eq he
      exact ⟨.inl (.inl a),congrArg Sum.inl ha⟩
  | inr e=>
    by_cases he : e=q
    · subst e
      exact ⟨.inr 1,rfl⟩
    · obtain ⟨a,ha⟩:=Fin.exists_succAbove_eq he
      exact ⟨.inl (.inr a),congrArg Sum.inr ha⟩

noncomputable def edgeEquiv (p : Fin (n+1)) (q : Fin (m+1)) :
    Edge n m ⊕ Fin 2 ≃ Edge (n+1) (m+1) :=
  Equiv.ofBijective (edgeForward p q) ⟨edgeForward_injective p q,edgeForward_surjective p q⟩

@[simp] theorem edgeEquiv_old_left (p : Fin (n+1)) (q : Fin (m+1)) (e : Fin n) :
    edgeEquiv p q (.inl (.inl e))=.inl (p.succAbove e) := rfl
@[simp] theorem edgeEquiv_old_right (p : Fin (n+1)) (q : Fin (m+1)) (e : Fin m) :
    edgeEquiv p q (.inl (.inr e))=.inr (q.succAbove e) := rfl
@[simp] theorem edgeEquiv_new_zero (p : Fin (n+1)) (q : Fin (m+1)) :
    edgeEquiv p q (.inr 0)=.inl p := rfl
@[simp] theorem edgeEquiv_new_one (p : Fin (n+1)) (q : Fin (m+1)) :
    edgeEquiv p q (.inr 1)=.inr q := rfl

noncomputable def factorEquiv (p : Fin (n+1)) (q : Fin (m+1)) :
    Factor F n m ⊕ GramTraceFactor 2 ≃ Factor F (n+1) (m+1) :=
  (Equiv.sumAssoc F (Edge n m × Fin 4) (Fin 2 × Fin 4)).trans
    ((Equiv.sumCongr (Equiv.refl F) (Equiv.sumProdDistrib (Edge n m) (Fin 2) (Fin 4)).symm).trans
      (Equiv.sumCongr (Equiv.refl F) (Equiv.prodCongr (edgeEquiv p q) (Equiv.refl _))))

@[simp] theorem factorEquiv_source (p : Fin (n+1)) (q : Fin (m+1)) (f : F) :
    factorEquiv p q (.inl (.inl f))=.inl f := rfl
@[simp] theorem factorEquiv_old (p : Fin (n+1)) (q : Fin (m+1)) (e : Edge n m) (u : Fin 4) :
    factorEquiv (F:=F) p q (.inl (.inr (e,u)))=.inr (edgeEquiv p q (.inl e),u) := rfl
@[simp] theorem factorEquiv_new (p : Fin (n+1)) (q : Fin (m+1)) (j : Fin 2) (u : Fin 4) :
    factorEquiv (F:=F) p q (.inr (j,u))=.inr (edgeEquiv p q (.inr j),u) := rfl

theorem factorEquiv_degree (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (f : Factor F n m ⊕ GramTraceFactor 2) :
    degree r (n+1) (m+1) (factorEquiv p q f)=Sum.elim (degree r n m) (fun _=>1) f := by
  cases f with
  | inl f=>cases f <;> rfl
  | inr f=>rfl

/-- Every old original slot and all eight new original slots are present
exactly once.  The retained source is untouched by this literal map. -/
noncomputable def slotEquiv (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1)) :
    GlobalSlots (degree r n m) ⊕ GramWickSlot 2 ≃ GlobalSlots (degree r (n+1) (m+1)) :=
  (Equiv.sumSigmaDistrib (fun f : Factor F n m ⊕ GramTraceFactor 2 =>
    Fin (Sum.elim (degree r n m) (fun _=>1) f))).symm.trans
      (Equiv.sigmaCongr (factorEquiv p q)
        (fun f=>finCongr (factorEquiv_degree r p q f).symm))

theorem slotEquiv_old_factor (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (z : GlobalSlots (degree r n m)) :
    (slotEquiv r p q (.inl z)).1=factorEquiv p q (.inl z.1) := rfl

theorem slotEquiv_new_factor (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (z : GramWickSlot 2) :
    (slotEquiv r p q (.inr z)).1=factorEquiv (F:=F) p q (.inr z.1) := rfl

@[simp] theorem slotEquiv_source (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (f : F) (u : Fin (r f)) : slotEquiv r p q (.inl ⟨.inl f,u⟩)=⟨.inl f,u⟩ := rfl

end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `two_walk_clean_raw` -/

section

/-! Full original-color raw clean insertion in two distinct walks.  The
only fresh symbol is the common two-port permutation; both it and every
old original mate are recoverable from the output in the fixed chart. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open CompressedLiftGram InitialWrapHermite
variable {F : Type} {n m : ℕ}

/-- The clean cell `gramCorePathNewRawPairing side π` glued into `P` along `slotEquiv`. -/
noncomputable def rawInsert (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m) :
    RawPairing r (n+1) (m+1) :=
  Wick.Pairing.glue (slotEquiv r p q)
    (.of_factor (factorEquiv p q) (factorEquiv p q).injective (by rintro (z|z) <;> rfl))
    P (gramCorePathNewRawPairing side π)

@[simp] theorem rawInsert_old (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m)
    (z : GlobalSlots (degree r n m)) :
    (rawInsert r p q side π P).val (slotEquiv r p q (.inl z))=
      slotEquiv r p q (.inl (P.val z)) := Wick.Pairing.glue_inl ..

@[simp] theorem rawInsert_new (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m)
    (z : GramWickSlot 2) :
    (rawInsert r p q side π P).val (slotEquiv r p q (.inr z))=
      slotEquiv r p q (.inr ((gramCorePathNewRawPairing side π).val z)) :=
  Wick.Pairing.glue_inr ..

end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `two_walk_clean_circles` -/

section

/-! The actual circle relation of a two-walk clean insertion has two
fresh classes. Retained original circle relations remain arbitrary and
all old/new original mate generators are accounted for literally. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open InitialWrapHermite CompressedLiftGram
variable {F C : Type} {n m : ℕ}

abbrev PhysicalCircle (C : Type) (n m : ℕ) := C ⊕ (Edge n m × Fin 2)
def factorCircle (fc : F → C) (n m : ℕ) : Factor F n m → PhysicalCircle C n m
  | .inl f=>.inl (fc f)
  | .inr (e,u)=>.inr (e,⟨u.val%2,Nat.mod_lt _ (by omega)⟩)

noncomputable def circleEquiv (p : Fin (n+1)) (q : Fin (m+1)) :
    PhysicalCircle C n m ⊕ GramCoordinateOccurrence 2 ≃ PhysicalCircle C (n+1) (m+1) :=
  (Equiv.sumAssoc C (Edge n m × Fin 2) (Fin 2 × Fin 2)).trans
    ((Equiv.sumCongr (Equiv.refl C) (Equiv.sumProdDistrib (Edge n m) (Fin 2) (Fin 2)).symm).trans
      (Equiv.sumCongr (Equiv.refl C) (Equiv.prodCongr (edgeEquiv p q) (Equiv.refl _))))

@[simp] theorem circleEquiv_source (p : Fin (n+1)) (q : Fin (m+1)) (c : C) :
    circleEquiv p q (.inl (.inl c))=.inl c := rfl
@[simp] theorem circleEquiv_old (p : Fin (n+1)) (q : Fin (m+1)) (e : Edge n m) (u : Fin 2) :
    circleEquiv (C:=C) p q (.inl (.inr (e,u)))=.inr (edgeEquiv p q (.inl e),u) := rfl
@[simp] theorem circleEquiv_new (p : Fin (n+1)) (q : Fin (m+1)) (j u : Fin 2) :
    circleEquiv (C:=C) p q (.inr (j,u))=.inr (edgeEquiv p q (.inr j),u) := rfl

theorem slotCircle_old (r : F → ℕ) (fc : F → C) (p : Fin (n+1)) (q : Fin (m+1))
    (z : GlobalSlots (degree r n m)) :
    factorCircle fc (n+1) (m+1) (slotEquiv r p q (.inl z)).1=
      circleEquiv p q (.inl (factorCircle fc n m z.1)) := by
  rw [slotEquiv_old_factor]
  rcases z with ⟨f,u⟩
  cases f <;> rfl

theorem slotCircle_new (r : F → ℕ) (fc : F → C) (p : Fin (n+1)) (q : Fin (m+1))
    (z : GramWickSlot 2) :
    factorCircle fc (n+1) (m+1) (slotEquiv r p q (.inr z)).1=
      circleEquiv p q (.inr (gramFactorCoordinate z.1)) := by
  rw [slotEquiv_new_factor]
  rcases z with ⟨⟨e,u⟩,a⟩
  fin_cases u <;> rfl

inductive CircleStep (r : F → ℕ) (fc : F → C) (n m : ℕ) (U : Setoid C)
    (P : RawPairing r n m) : PhysicalCircle C n m → PhysicalCircle C n m → Prop
  | mate (z : GlobalSlots (degree r n m)) : CircleStep r fc n m U P
      (factorCircle fc n m (P.val z).1) (factorCircle fc n m z.1)
  | retained (a b : C) (h : U a b) : CircleStep r fc n m U P (.inl a) (.inl b)

def circleSetoid (r : F → ℕ) (fc : F → C) (n m : ℕ) (U : Setoid C)
    (P : RawPairing r n m) : Setoid (PhysicalCircle C n m) :=
  Relation.EqvGen.setoid (CircleStep r fc n m U P)

theorem circleSetoid_mate (r : F → ℕ) (fc : F → C) (n m : ℕ) (U : Setoid C)
    (P : RawPairing r n m) (z : GlobalSlots (degree r n m)) :
    (circleSetoid r fc n m U P).r (factorCircle fc n m (P.val z).1) (factorCircle fc n m z.1) :=
  Relation.EqvGen.rel _ _ (CircleStep.mate z)

theorem circleSetoid_retained (r : F → ℕ) (fc : F → C) (n m : ℕ) (U : Setoid C)
    (P : RawPairing r n m) (a b : C) (h : U a b) :
    (circleSetoid r fc n m U P).r (.inl a) (.inl b) :=
  Relation.EqvGen.rel _ _ (CircleStep.retained a b h)

theorem freshLabel_mate (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (z : GramWickSlot 2) :
    gramCorePathNewCoordinateLabel π (gramFactorCoordinate ((gramCorePathNewRawPairing side π).val z).1)=
      gramCorePathNewCoordinateLabel π (gramFactorCoordinate z.1) := by
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramCorePathNewSlotEquiv side).surjective z
  rw [gramCorePathNewRawPairing_apply]
  fin_cases j <;> simp [gramCorePathNewMate,gramCorePathNewCoordinateLabel,
    gramCorePathNewSlotEquiv_apply,gramEndpointSlot_coordinate]

theorem freshCoordinate_pair (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    (gramCoordinateSetoid (gramCorePathNewRawPairing side π)).r (1,π u) (0,u) := by
  have h:=Relation.EqvGen.rel _ _ (GramCoordinateStep.mate
    (P:=gramCorePathNewRawPairing side π) (gramCorePathNewSlotEquiv side ((0,0),u)))
  change (gramCoordinateSetoid (gramCorePathNewRawPairing side π)).r
    (gramFactorCoordinate ((gramCorePathNewRawPairing side π).val
      (gramCorePathNewSlotEquiv side ((0,0),u))).1)
    (gramFactorCoordinate (gramCorePathNewSlotEquiv side ((0,0),u)).1) at h
  rw [gramCorePathNewRawPairing_apply] at h
  simpa only [gramCorePathNewMate,ite_true,gramCorePathNewSlotEquiv_apply,
    gramEndpointSlot_coordinate] using h

theorem freshCoordinate_normalize (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (c : GramCoordinateOccurrence 2) :
    (gramCoordinateSetoid (gramCorePathNewRawPairing side π)).r
      c (0,gramCorePathNewCoordinateLabel π c) := by
  rcases c with ⟨j,u⟩
  fin_cases j
  · exact (gramCoordinateSetoid _).refl _
  · change (gramCoordinateSetoid (gramCorePathNewRawPairing side π)).r (1,u) (0,π.symm u)
    simpa only [Equiv.apply_symm_apply] using freshCoordinate_pair side π (π.symm u)

section Kernel
variable (r : F → ℕ) (fc : F → C) (U : Setoid C)
  (p : Fin (n+1)) (q : Fin (m+1)) (side : Fin 2 → Fin 2)
  (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m)

noncomputable def quotientCircleLabel (c : PhysicalCircle C (n+1) (m+1)) :
    Quotient (circleSetoid r fc n m U P) ⊕ Fin 2 :=
  FreshClass.labelBy (circleSetoid r fc n m U P) (circleEquiv p q) (gramCorePathNewCoordinateLabel π) c

@[simp] theorem quotientCircleLabel_old (c : PhysicalCircle C n m) :
    quotientCircleLabel r fc U p q π P (circleEquiv p q (.inl c))=.inl (Quotient.mk _ c) :=
  FreshClass.labelBy_old ..
@[simp] theorem quotientCircleLabel_new (c : GramCoordinateOccurrence 2) :
    quotientCircleLabel r fc U p q π P (circleEquiv p q (.inr c))=
      .inr (gramCorePathNewCoordinateLabel π c) :=
  FreshClass.labelBy_fresh ..

theorem circleSetoid_le_label :
    circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P) ≤
      Setoid.ker (quotientCircleLabel r fc U p q π P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(slotEquiv r p q).surjective z
    cases z with
    | inl z=>
      change quotientCircleLabel r fc U p q π P
        (factorCircle fc (n+1) (m+1) ((rawInsert r p q side π P).val (slotEquiv r p q (.inl z))).1)=_
      rw [rawInsert_old,slotCircle_old,slotCircle_old,quotientCircleLabel_old,quotientCircleLabel_old]
      exact congrArg Sum.inl (Quotient.sound (circleSetoid_mate r fc n m U P z))
    | inr z=>
      change quotientCircleLabel r fc U p q π P
        (factorCircle fc (n+1) (m+1) ((rawInsert r p q side π P).val (slotEquiv r p q (.inr z))).1)=_
      rw [rawInsert_new,slotCircle_new,slotCircle_new,quotientCircleLabel_new,quotientCircleLabel_new]
      exact congrArg Sum.inr (freshLabel_mate side π z)
  | retained a b h=>
    have ha:=quotientCircleLabel_old r fc U p q π P (.inl a)
    have hb:=quotientCircleLabel_old r fc U p q π P (.inl b)
    rw [circleEquiv_source] at ha hb
    change quotientCircleLabel r fc U p q π P (.inl a)=quotientCircleLabel r fc U p q π P (.inl b)
    rw [ha,hb]
    exact congrArg Sum.inl (Quotient.sound (circleSetoid_retained r fc n m U P a b h))

theorem circleSetoid_old_lift : circleSetoid r fc n m U P ≤
    Setoid.comap (fun c=>circleEquiv p q (.inl c))
      (circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    have hh:=circleSetoid_mate r fc (n+1) (m+1) U (rawInsert r p q side π P)
      (slotEquiv r p q (.inl z))
    rw [rawInsert_old,slotCircle_old,slotCircle_old] at hh
    exact hh
  | retained a b h=>
    change (circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P)).r
      (circleEquiv p q (.inl (.inl a))) (circleEquiv p q (.inl (.inl b)))
    rw [circleEquiv_source,circleEquiv_source]
    exact circleSetoid_retained r fc (n+1) (m+1) U (rawInsert r p q side π P) a b h

theorem circleSetoid_new_lift : gramCoordinateSetoid (gramCorePathNewRawPairing side π) ≤
    Setoid.comap (fun c=>circleEquiv p q (.inr c))
      (circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    have hh:=circleSetoid_mate r fc (n+1) (m+1) U (rawInsert r p q side π P)
      (slotEquiv r p q (.inr z))
    rw [rawInsert_new,slotCircle_new,slotCircle_new] at hh
    exact hh

/-- The insertion adds the two fresh coordinate classes, labeled by their colors. -/
theorem circleIsLabeled : FreshClass.IsLabeled (circleSetoid r fc n m U P)
    (circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P)) (circleEquiv p q)
    (gramCorePathNewCoordinateLabel π) := by
  refine ⟨circleSetoid_le_label r fc U p q side π P,
    fun h=>circleSetoid_old_lift r fc U p q side π P h, fun a b he=>?_⟩
  apply circleSetoid_new_lift r fc U p q side π P
  have ha:=freshCoordinate_normalize side π a
  rw [he] at ha
  exact (gramCoordinateSetoid (gramCorePathNewRawPairing side π)).trans ha
    ((gramCoordinateSetoid (gramCorePathNewRawPairing side π)).symm
      (freshCoordinate_normalize side π b))

/-- The actual generated circle quotient, with its complete old factor
and two fresh proper coordinate colors separated literally. -/
noncomputable def circleQuotientEquiv :
    Quotient (circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P)) ≃
      Quotient (circleSetoid r fc n m U P) ⊕ Fin 2 :=
  (circleIsLabeled r fc U p q side π P).quotientEquiv fun u=>⟨(0,u),rfl⟩

@[simp] theorem circleQuotientEquiv_old (c : PhysicalCircle C n m) :
    circleQuotientEquiv r fc U p q side π P (Quotient.mk _ (circleEquiv p q (.inl c)))=
      .inl (Quotient.mk _ c) := FreshClass.IsLabeled.quotientEquiv_old ..
@[simp] theorem circleQuotientEquiv_new (c : GramCoordinateOccurrence 2) :
    circleQuotientEquiv r fc U p q side π P (Quotient.mk _ (circleEquiv p q (.inr c)))=
      .inr (gramCorePathNewCoordinateLabel π c) := FreshClass.IsLabeled.quotientEquiv_fresh ..
end Kernel

end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `two_walk_clean_erasure` -/

section

/-! Genuine reverse restriction of an arbitrary original upper word.
The eight literal fresh mates determine a closed block; involutivity
then forces every old mate to remain old. No row or quotient premise is
required, and rebuilding recovers the entire original upper pairing. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open CompressedLiftGram InitialWrapHermite
variable {F : Type} {n m : ℕ}

/-- The upper word keeps the eight fresh slots of the clean cell among themselves. -/
def CleanFreshMates (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1)) : Prop:=
  Wick.Pairing.FreshMates (slotEquiv r p q) (gramCorePathNewRawPairing side π) U

theorem slot_old_color (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (w z : GlobalSlots (degree r n m)) (h : w.1=z.1) :
    (slotEquiv r p q (.inl w)).1=(slotEquiv r p q (.inl z)).1 := by
  rw [slotEquiv_old_factor,slotEquiv_old_factor,h]

/-- Erase the clean cell from an upper word that keeps its fresh slots together. -/
noncomputable def rawEraseClean (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1))
    (hnew : CleanFreshMates r p q side π U) : RawPairing r n m:=
  Wick.Pairing.unglue (slot_old_color r p q) hnew

theorem rawEraseClean_old (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1))
    (hnew : CleanFreshMates r p q side π U) (z : GlobalSlots (degree r n m)) :
    U.val (slotEquiv r p q (.inl z))=
      slotEquiv r p q (.inl ((rawEraseClean r p q side π U hnew).val z)):=
  Wick.Pairing.unglue_old _ hnew z

theorem rawEraseClean_rebuild (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1))
    (hnew : CleanFreshMates r p q side π U) :
    rawInsert r p q side π (rawEraseClean r p q side π U hnew)=U:=
  Wick.Pairing.glue_unglue _ _ hnew

end EllipsoidFitting.Graph.StationaryTwoWalkSource

end
