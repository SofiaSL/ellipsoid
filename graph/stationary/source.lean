import graph.wick.fresh_class
import graph.wick.glue
import graph.vertical.root.pair.free.interval_chronology
import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.pointed_label_gluing
import graph.wick.copy_partition
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.fresh.sample_restriction
import graph.offdiag.gram.opened

/-!
# Source

This module collects the following parts, each in its own section:

- `source_gram_slots`: A stationary original Hermite source with one literal free Gram walk. Retained factors have their original degrees and physical incidences; no matching, generated kernel, decoder, or cardinal bound is
- `source_gram_circles`: The literal coordinate occurrences split into retained and fresh coordinates. Their generated mate relation, including any fixed original retained trace relation, has exactly the disjoint quotient spl
- `source_gram_rows`: Literal rows of one stationary-source interval graft. The generated opened local mate relation lifts along the actual slot injection. A zero-deficit local word therefore joins the two actual interval 
- `source_empty_gram_chart`: With no retained Hermite factors the stationary chart is precisely the original pure Gram word. Both generated kernels and all original mates are transported by literal erasure of the empty sum branch
-/

/-! ## `source_gram_slots` -/

section

/-! A stationary original Hermite source with one literal free Gram walk.
Retained factors have their original degrees and physical incidences; no
matching, generated kernel, decoder, or cardinal bound is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
open VerticalRootPairGramWick.FreeInterval

variable {F R C : Type} {n t : ℕ}

abbrev Factor (F : Type) (n : ℕ) := F ⊕ GramTraceFactor n
abbrev PhysicalRow (R : Type) (n : ℕ) := R ⊕ Fin (n+1)
abbrev PhysicalCircle (C : Type) (n : ℕ) := C ⊕ (Fin n × Fin 2)

def degree (r : F→ℕ) (n : ℕ) : Factor F n→ℕ := Sum.elim r (fun _=>1)

def endpoint (n : ℕ) (u : Fin 2) : Fin (n+1) :=
  if u=0 then 0 else Fin.last n

def factorRow (a : F→ R ⊕ Fin 2) (n : ℕ) : Factor F n→ PhysicalRow R n
  | .inl f => Sum.map id (endpoint n) (a f)
  | .inr (e,u) => .inr (if u.val<2 then e.castSucc else e.succ)

def factorCircle (c : F→ C) (n : ℕ) : Factor F n→ PhysicalCircle C n
  | .inl f => .inl (c f)
  | .inr (e,u) => .inr (e,⟨u.val%2,Nat.mod_lt _ (by omega)⟩)

abbrev RawPairing (r : F→ℕ) (n : ℕ) :=
  Wick.Pairing (fun z : GlobalSlots (degree r n)=>z.1)

noncomputable def factorEquiv (p : Fin (n+1)) :
    Factor F n ⊕ GramTraceFactor t ≃ Factor F (n+t) :=
  (Equiv.sumAssoc F (GramTraceFactor n) (GramTraceFactor t)).trans
    (Equiv.sumCongr (Equiv.refl F) (gramFactorEquiv (t:=t) p))

theorem factorEquiv_source (p : Fin (n+1)) (f : F) :
    factorEquiv (t:=t) p (.inl (.inl f))=.inl f := rfl

theorem factorEquiv_old (p : Fin (n+1)) (e : Fin n) (u : Fin 4) :
    factorEquiv (F:=F) (t:=t) p (.inl (.inr (e,u)))=.inr (oldEdge (t:=t) p e,u) := rfl

theorem factorEquiv_new (p : Fin (n+1)) (e : Fin t) (u : Fin 4) :
    factorEquiv (F:=F) (t:=t) p (.inr (e,u))=.inr (newEdge (t:=t) p e,u) := rfl

theorem factorEquiv_degree (r : F→ℕ) (p : Fin (n+1)) (f : Factor F n ⊕ GramTraceFactor t) :
    degree r (n+t) (factorEquiv (t:=t) p f)=Sum.elim (degree r n) (fun _=>1) f := by
  cases f with
  | inl f=>cases f <;> rfl
  | inr f=>rfl

noncomputable def slotEquiv (r : F→ℕ) (p : Fin (n+1)) :
    GlobalSlots (degree r n) ⊕ GramWickSlot t ≃ GlobalSlots (degree r (n+t)) :=
  (Equiv.sumSigmaDistrib (fun f : Factor F n ⊕ GramTraceFactor t =>
    Fin (Sum.elim (degree r n) (fun _=>1) f))).symm.trans
      (Equiv.sigmaCongr (factorEquiv (t:=t) p)
        (fun f=>finCongr (factorEquiv_degree (t:=t) r p f).symm))

theorem slotEquiv_old_factor (r : F→ℕ) (p : Fin (n+1)) (z : GlobalSlots (degree r n)) :
    (slotEquiv (t:=t) r p (.inl z)).1=factorEquiv (t:=t) p (.inl z.1) := rfl

theorem slotEquiv_new_factor (r : F→ℕ) (p : Fin (n+1)) (z : GramWickSlot t) :
    (slotEquiv (t:=t) r p (.inr z)).1=factorEquiv (t:=t) p (.inr z.1) := rfl

theorem slotEquiv_source (r : F→ℕ) (p : Fin (n+1)) (f : F) (u : Fin (r f)) :
    slotEquiv (t:=t) r p (.inl ⟨.inl f,u⟩)=⟨.inl f,u⟩ := rfl

/-- Insert the Gram pairing `Q` into `P` at position `p`: `P` and `Q` glued along `slotEquiv`. -/
noncomputable def rawInsert (r : F→ℕ) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) : RawPairing r (n+t) :=
  Wick.Pairing.glue (slotEquiv (t:=t) r p)
    (.of_factor (factorEquiv p) (factorEquiv p).injective (by rintro (z|z) <;> rfl)) P Q

theorem rawInsert_old (r : F→ℕ) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) (z : GlobalSlots (degree r n)) :
    (rawInsert r p Q P).val (slotEquiv (t:=t) r p (.inl z))=
      slotEquiv (t:=t) r p (.inl (P.val z)) := Wick.Pairing.glue_inl ..

theorem rawInsert_new (r : F→ℕ) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) (z : GramWickSlot t) :
    (rawInsert r p Q P).val (slotEquiv (t:=t) r p (.inr z))=
      slotEquiv (t:=t) r p (.inr (Q.val z)) := Wick.Pairing.glue_inr ..

theorem rawInsert_joint_injective (r : F→ℕ) (p : Fin (n+1)) :
    Function.Injective (fun x : GramRawPairing t × RawPairing r n=>rawInsert r p x.1 x.2) :=
  fun x y h => Prod.swap_injective (Wick.Pairing.glue_injective _ _ (a₁:=x.swap) (a₂:=y.swap) h)

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_gram_circles` -/

section

/-! The literal coordinate occurrences split into retained and fresh
coordinates. Their generated mate relation, including any fixed original
retained trace relation, has exactly the disjoint quotient split. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
open VerticalRootPairGramWick.FreeInterval
variable {F C : Type} {n t : ℕ}

noncomputable def circleEquiv (p : Fin (n+1)) :
    PhysicalCircle C n ⊕ GramCoordinateOccurrence t ≃ PhysicalCircle C (n+t) :=
  (Equiv.sumAssoc C (Fin n × Fin 2) (Fin t × Fin 2)).trans
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumProdDistrib (Fin n) (Fin t) (Fin 2)).symm.trans
      (Equiv.prodCongr (edgeEquiv (t:=t) p) (Equiv.refl _))))

theorem circleEquiv_source (p : Fin (n+1)) (c : C) :
    circleEquiv (t:=t) p (.inl (.inl c))=.inl c:=rfl

theorem circleEquiv_old (p : Fin (n+1)) (e : Fin n) (u : Fin 2) :
    circleEquiv (C:=C) (t:=t) p (.inl (.inr (e,u)))=.inr (oldEdge (t:=t) p e,u):=rfl

theorem circleEquiv_new (p : Fin (n+1)) (e : Fin t) (u : Fin 2) :
    circleEquiv (C:=C) (t:=t) p (.inr (e,u))=.inr (newEdge (t:=t) p e,u):=rfl

theorem factorCircle_old (c : F→ C) (p : Fin (n+1)) (f : Factor F n) :
    factorCircle c (n+t) (factorEquiv (t:=t) p (.inl f))=
      circleEquiv (t:=t) p (.inl (factorCircle c n f)):=by
  cases f with
  | inl f=>rfl
  | inr f=>rcases f with ⟨e,u⟩;fin_cases u <;> rfl

theorem factorCircle_new (c : F→ C) (p : Fin (n+1)) (f : GramTraceFactor t) :
    factorCircle c (n+t) (factorEquiv (t:=t) p (.inr f))=
      circleEquiv (t:=t) p (.inr (gramFactorCoordinate f)):=by
  rcases f with ⟨e,u⟩
  fin_cases u <;> rfl

theorem slotCircle_old (r : F→ℕ) (c : F→ C) (p : Fin (n+1)) (z : GlobalSlots (degree r n)) :
    factorCircle c (n+t) (slotEquiv (t:=t) r p (.inl z)).1=
      circleEquiv (t:=t) p (.inl (factorCircle c n z.1)):=by
  rw [slotEquiv_old_factor,factorCircle_old]

theorem slotCircle_new (r : F→ℕ) (c : F→ C) (p : Fin (n+1)) (z : GramWickSlot t) :
    factorCircle c (n+t) (slotEquiv (t:=t) r p (.inr z)).1=
      circleEquiv (t:=t) p (.inr (gramFactorCoordinate z.1)):=by
  rw [slotEquiv_new_factor,factorCircle_new]

inductive CircleStep (r : F→ℕ) (c : F→ C) (n : ℕ) (U : Setoid C)
    (P : RawPairing r n) : PhysicalCircle C n→ PhysicalCircle C n→ Prop
  | mate (z : GlobalSlots (degree r n)) : CircleStep r c n U P
      (factorCircle c n (P.val z).1) (factorCircle c n z.1)
  | retained (a b : C) (h : U a b) : CircleStep r c n U P (.inl a) (.inl b)

def circleSetoid (r : F→ℕ) (c : F→ C) (n : ℕ) (U : Setoid C) (P : RawPairing r n) :
    Setoid (PhysicalCircle C n):=Relation.EqvGen.setoid (CircleStep r c n U P)

theorem circleSetoid_mate (r : F→ℕ) (c : F→ C) (n : ℕ) (U : Setoid C) (P : RawPairing r n)
    (z : GlobalSlots (degree r n)) :
    (circleSetoid r c n U P).r (factorCircle c n (P.val z).1) (factorCircle c n z.1):=
  Relation.EqvGen.rel _ _ (CircleStep.mate z)

theorem circleSetoid_retained (r : F→ℕ) (c : F→ C) (n : ℕ) (U : Setoid C) (P : RawPairing r n)
    (a b : C) (h : U a b) : (circleSetoid r c n U P).r (.inl a) (.inl b):=
  Relation.EqvGen.rel _ _ (CircleStep.retained a b h)

section Kernel
variable (r : F→ℕ) (fc : F→ C) (U : Setoid C)
  (p : Fin (n+1)) (Q : GramRawPairing t) (P : RawPairing r n)
noncomputable def quotientCircleLabel (c : PhysicalCircle C (n+t)) :
    Quotient (circleSetoid r fc n U P) ⊕ Quotient (gramCoordinateSetoid Q) :=
  FreshClass.labelBy (circleSetoid r fc n U P) (circleEquiv (t:=t) p) (Quotient.mk _) c

theorem quotientCircleLabel_old (c : PhysicalCircle C n) :
    quotientCircleLabel (t:=t) r fc U p Q P (circleEquiv (t:=t) p (Sum.inl c)) = Sum.inl (Quotient.mk _ c) :=
  FreshClass.labelBy_old ..

theorem quotientCircleLabel_new (c : GramCoordinateOccurrence t) :
    quotientCircleLabel (t:=t) r fc U p Q P (circleEquiv (t:=t) p (Sum.inr c)) = Sum.inr (Quotient.mk _ c) :=
  FreshClass.labelBy_fresh ..

theorem circleSetoid_le_label :
    circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P) ≤
      Setoid.ker (quotientCircleLabel (t:=t) r fc U p Q P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    obtain ⟨x,rfl⟩ := (slotEquiv (t:=t) r p).surjective z
    cases x with
    | inl z =>
      change quotientCircleLabel (t:=t) r fc U p Q P
        (factorCircle fc (n+t) ((rawInsert (t:=t) r p Q P).val (slotEquiv (t:=t) r p (Sum.inl z))).1) = _
      rw [rawInsert_old,slotCircle_old,slotCircle_old,quotientCircleLabel_old,quotientCircleLabel_old]
      exact congrArg Sum.inl (Quotient.sound (circleSetoid_mate r fc n U P z))
    | inr z =>
      change quotientCircleLabel (t:=t) r fc U p Q P
        (factorCircle fc (n+t) ((rawInsert (t:=t) r p Q P).val (slotEquiv (t:=t) r p (Sum.inr z))).1) = _
      rw [rawInsert_new,slotCircle_new,slotCircle_new,quotientCircleLabel_new,quotientCircleLabel_new]
      exact congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate z)))
  | retained a b h=>
    have h0:=quotientCircleLabel_old (t:=t) r fc U p Q P (Sum.inl a)
    have h1:=quotientCircleLabel_old (t:=t) r fc U p Q P (Sum.inl b)
    rw [circleEquiv_source] at h0 h1
    change quotientCircleLabel (t:=t) r fc U p Q P (.inl a)=quotientCircleLabel (t:=t) r fc U p Q P (.inl b)
    rw [h0,h1]
    exact congrArg Sum.inl (Quotient.sound (circleSetoid_retained r fc n U P a b h))

theorem circleSetoid_old_lift : circleSetoid r fc n U P ≤
    Setoid.comap (fun c => circleEquiv (t:=t) p (Sum.inl c))
      (circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have hg:=circleSetoid_mate r fc (n+t) U (rawInsert (t:=t) r p Q P)
      (slotEquiv (t:=t) r p (Sum.inl z))
    rw [rawInsert_old,slotCircle_old,slotCircle_old] at hg
    exact hg
  | retained a b h=>
    change (circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P)).r
      (circleEquiv (t:=t) p (.inl (.inl a))) (circleEquiv (t:=t) p (.inl (.inl b)))
    rw [circleEquiv_source,circleEquiv_source]
    exact circleSetoid_retained r fc (n+t) U (rawInsert (t:=t) r p Q P) a b h

theorem circleSetoid_new_lift : gramCoordinateSetoid Q ≤
    Setoid.comap (fun c => circleEquiv (t:=t) p (Sum.inr c))
      (circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have hg:=circleSetoid_mate r fc (n+t) U (rawInsert (t:=t) r p Q P)
      (slotEquiv (t:=t) r p (Sum.inr z))
    rw [rawInsert_new,slotCircle_new,slotCircle_new] at hg
    exact hg

/-- The insertion adds the classes of the inserted Gram word's coordinates. -/
theorem circleIsLabeled : FreshClass.IsLabeled (circleSetoid r fc n U P)
    (circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P)) (circleEquiv (t:=t) p)
    (Quotient.mk (gramCoordinateSetoid Q)) :=
  ⟨circleSetoid_le_label (t:=t) r fc U p Q P, fun h=>circleSetoid_old_lift (t:=t) r fc U p Q P h,
    fun _ _ h=>circleSetoid_new_lift (t:=t) r fc U p Q P (Quotient.exact h)⟩

noncomputable def circleQuotientEquiv :
    Quotient (circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P)) ≃
      Quotient (circleSetoid r fc n U P) ⊕ Quotient (gramCoordinateSetoid Q) :=
  (circleIsLabeled (t:=t) r fc U p Q P).quotientEquiv Quotient.mk_surjective
end Kernel

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_gram_rows` -/

section

/-! Literal rows of one stationary-source interval graft. The generated
opened local mate relation lifts along the actual slot injection. A
zero-deficit local word therefore joins the two actual interval ends. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
open VerticalRootPairGramWick.FreeInterval
variable {F R : Type} {n t : ℕ}

def retainedPosition (p : Fin (n+1)) (q : Fin (n+1)) : Fin (n+t+1):=
  ⟨if p.val< q.val then q.val+t else q.val,by have hq:=q.isLt;split_ifs <;> omega⟩

def intervalPosition (p : Fin (n+1)) (q : Fin (t+1)) : Fin (n+t+1):=
  ⟨p.val+q.val,by have hp:=p.isLt;have hq:=q.isLt;omega⟩

noncomputable def walkRowEquiv (p : Fin (n+1)) : Fin (n+1) ⊕ Fin t ≃ Fin (n+t+1):=
  (edgeEquiv (t:=t) p.succ).trans (finCongr (by omega))

noncomputable def rowEquiv (p : Fin (n+1)) :
    PhysicalRow R n ⊕ Fin t ≃ PhysicalRow R (n+t):=
  (Equiv.sumAssoc R (Fin (n+1)) (Fin t)).trans
    (Equiv.sumCongr (Equiv.refl _) (walkRowEquiv (t:=t) p))

theorem rowEquiv_source (p : Fin (n+1)) (q : R) :
    rowEquiv (t:=t) p (.inl (.inl q))=.inl q:=rfl

theorem rowEquiv_walk (p : Fin (n+1)) (q : Fin (n+1)) :
    rowEquiv (R:=R) (t:=t) p (.inl (.inr q))=.inr (retainedPosition (t:=t) p q):=by
  apply congrArg Sum.inr
  apply Fin.ext
  change (if q.val< p.val+1 then q.val else q.val+t)=
    (if p.val< q.val then q.val+t else q.val)
  split_ifs <;> omega

theorem rowEquiv_new (p : Fin (n+1)) (q : Fin t) :
    rowEquiv (R:=R) (t:=t) p (.inr q)=.inr (intervalPosition p q.succ):=by
  apply congrArg Sum.inr
  apply Fin.ext
  change p.val+1+q.val=p.val+(q.val+1)
  omega

theorem rowEquiv_boundary_zero (p : Fin (n+1)) :
    rowEquiv (R:=R) (t:=t) p (.inl (.inr p))=.inr (intervalPosition p 0):=by
  rw [rowEquiv_walk]
  apply congrArg Sum.inr
  apply Fin.ext
  change (if p.val< p.val then p.val+t else p.val)=p.val+0
  simp

theorem factorRow_new (a : F→ R ⊕ Fin 2) (p : Fin (n+1)) (f : GramTraceFactor t) :
    factorRow a (n+t) (factorEquiv (t:=t) p (.inr f))=
      .inr (intervalPosition p (gramFactorOpenedSample f)):=by
  rcases f with ⟨e,u⟩
  fin_cases u
  all_goals
    apply congrArg Sum.inr
    apply Fin.ext
  · rfl
  · rfl
  · change p.val+e.val+1=p.val+(e.val+1);omega
  · change p.val+e.val+1=p.val+(e.val+1);omega

theorem slotRow_new (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1)) (z : GramWickSlot t) :
    factorRow a (n+t) (slotEquiv (t:=t) r p (.inr z)).1=
      .inr (intervalPosition p (gramFactorOpenedSample z.1)):=by
  rw [slotEquiv_new_factor,factorRow_new]

/-- Rows of a sample, related through the mates of `P`. -/
def rowSetoid (r : F→ℕ) (a : F→ R ⊕ Fin 2) (n : ℕ) (P : RawPairing r n) :
    Setoid (PhysicalRow R n) :=
  MateSetoid.setoid (fun z : GlobalSlots (degree r n) => factorRow a n z.1) P.val

theorem rowSetoid_mate (r : F→ℕ) (a : F→ R ⊕ Fin 2) (n : ℕ) (P : RawPairing r n)
    (z : GlobalSlots (degree r n)) :
    (rowSetoid r a n P).r (factorRow a n (P.val z).1) (factorRow a n z.1):=
  MateSetoid.rel_mate _ _ z

theorem openedSampleSetoid_lift (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) :
    gramOpenedSampleSetoid Q≤ Setoid.comap (fun q=>Sum.inr (intervalPosition p q))
      (rowSetoid r a (n+t) (rawInsert r p Q P)):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have hg:=rowSetoid_mate r a (n+t) (rawInsert r p Q P) (slotEquiv (t:=t) r p (.inr z))
    rw [rawInsert_new,slotRow_new,slotRow_new] at hg
    exact hg

theorem leading_boundary_join (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1))
    (g : GramWickPattern t) (W : GramPatternPairing g) (ht : 0< t)
    (hδ : gramDimensionDeficit g=0) (P : RawPairing r n) :
    (rowSetoid r a (n+t) (rawInsert r p W.val P)).r
      (.inr (intervalPosition p (0 : Fin (t+1)))) (.inr (intervalPosition p (Fin.last t))):=
  openedSampleSetoid_lift r a p W.val P
    (gramOpenedSample_root_connected_of_zero_deficit g W ht hδ)

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_empty_gram_chart` -/

section

/-! With no retained Hermite factors the stationary chart is precisely
the original pure Gram word. Both generated kernels and all original mates
are transported by literal erasure of the empty sum branch. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.NoSource
open InitialWrapHermite CompressedLiftGram

def sourceDegree : Empty→ℕ:=Empty.elim
def sourceAttachment : Empty→ Empty⊕Fin 2:=Empty.elim
def sourceCircle : Empty→ Empty:=Empty.elim

noncomputable def slotEquiv (n : ℕ) : GlobalSlots (degree sourceDegree n)≃GramWickSlot n where
  toFun z:=match z with
    | ⟨.inl e,_⟩=>Empty.elim e
    | ⟨.inr f,u⟩=>⟨f,u⟩
  invFun z:=⟨.inr z.1,z.2⟩
  left_inv z:=by rcases z with ⟨f,u⟩;cases f with | inl e=>exact Empty.elim e | inr f=>rfl
  right_inv z:=rfl

noncomputable def rowEquiv (n : ℕ) : PhysicalRow Empty n≃Fin (n+1) where
  toFun:=Sum.elim Empty.elim id
  invFun:=Sum.inr
  left_inv z:=by cases z with | inl e=>exact Empty.elim e | inr z=>rfl
  right_inv z:=rfl

noncomputable def circleEquiv (n : ℕ) : PhysicalCircle Empty n≃GramCoordinateOccurrence n where
  toFun:=Sum.elim Empty.elim id
  invFun:=Sum.inr
  left_inv z:=by cases z with | inl e=>exact Empty.elim e | inr z=>rfl
  right_inv z:=rfl

noncomputable def rawColorEquiv (n : ℕ) : RawPairing sourceDegree n≃
    Wick.Pairing (fun z=>(slotEquiv n z).1) := by
  apply Equiv.subtypeEquivRight
  intro P
  constructor
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    apply hn z
    rcases z with ⟨f,u⟩
    cases f with
    | inl e=>exact Empty.elim e
    | inr f=>
      generalize hw : P ⟨.inr f,u⟩=w at hz ⊢
      rcases w with ⟨g,v⟩
      cases g with
      | inl e=>exact Empty.elim e
      | inr g=>exact congrArg Sum.inr hz
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    apply hn z
    rcases z with ⟨f,u⟩
    cases f with
    | inl e=>exact Empty.elim e
    | inr f=>
      generalize hw : P ⟨.inr f,u⟩=w at hz ⊢
      rcases w with ⟨g,v⟩
      cases g with
      | inl e=>exact Empty.elim e
      | inr g=>exact Sum.inr.inj hz

noncomputable def rawEquiv (n : ℕ) : RawPairing sourceDegree n≃GramRawPairing n :=
  (rawColorEquiv n).trans (Wick.slotPairingEquiv (slotEquiv n) (fun z=>z.1))

theorem rawEquiv_mate {n : ℕ} (P : RawPairing sourceDegree n)
    (z : GlobalSlots (degree sourceDegree n)) :
    (rawEquiv n P).val (slotEquiv n z)=slotEquiv n (P.val z) :=
  Wick.slotPairingEquiv_apply (slotEquiv n) (fun z=>z.1) (rawColorEquiv n P) z

theorem slotRow_chart {n : ℕ} (z : GlobalSlots (degree sourceDegree n)) :
    rowEquiv n (factorRow sourceAttachment n z.1)=gramFactorOpenedSample (slotEquiv n z).1 := by
  rcases z with ⟨f,u⟩
  cases f with
  | inl e=>exact Empty.elim e
  | inr f=>rfl

theorem slotCircle_chart {n : ℕ} (z : GlobalSlots (degree sourceDegree n)) :
    circleEquiv n (factorCircle sourceCircle n z.1)=gramFactorCoordinate (slotEquiv n z).1 := by
  rcases z with ⟨f,u⟩
  cases f with
  | inl e=>exact Empty.elim e
  | inr f=>
    rcases f with ⟨e,v⟩
    fin_cases v <;> rfl

theorem rowSetoid_iff {n : ℕ} (P : RawPairing sourceDegree n) (x y : PhysicalRow Empty n) :
    (rowSetoid sourceDegree sourceAttachment n P).r x y↔
      (gramOpenedSampleSetoid (rawEquiv n P)).r (rowEquiv n x) (rowEquiv n y) :=
  MateSetoid.rel_iff_of_chart (slotEquiv n) (rowEquiv n) (fun z=>(slotRow_chart z).symm)
    (rawEquiv_mate P) x y

noncomputable def rowQuotientEquiv {n : ℕ} (P : RawPairing sourceDegree n) :
    Quotient (rowSetoid sourceDegree sourceAttachment n P)≃
      Quotient (gramOpenedSampleSetoid (rawEquiv n P)) :=
  Quotient.congr (rowEquiv n) (rowSetoid_iff P)

theorem circleSetoid_forward_le {n : ℕ} (P : RawPairing sourceDegree n) :
    circleSetoid sourceDegree sourceCircle n ⊥ P≤
      Setoid.comap (circleEquiv n) (gramCoordinateSetoid (rawEquiv n P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have hh:=Relation.EqvGen.rel _ _ (GramCoordinateStep.mate (P:=rawEquiv n P) (slotEquiv n z))
    rw [rawEquiv_mate,←slotCircle_chart,←slotCircle_chart] at hh
    exact hh
  | retained x y h=>exact Empty.elim x

theorem circleSetoid_backward_le {n : ℕ} (P : RawPairing sourceDegree n) :
    gramCoordinateSetoid (rawEquiv n P)≤
      Setoid.comap (circleEquiv n).symm (circleSetoid sourceDegree sourceCircle n ⊥ P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(slotEquiv n).surjective z
    change (circleSetoid sourceDegree sourceCircle n ⊥ P).r
      ((circleEquiv n).symm (gramFactorCoordinate ((rawEquiv n P).val (slotEquiv n z)).1))
      ((circleEquiv n).symm (gramFactorCoordinate (slotEquiv n z).1))
    rw [rawEquiv_mate,←slotCircle_chart,←slotCircle_chart,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact circleSetoid_mate _ _ _ _ P z

theorem circleSetoid_iff {n : ℕ} (P : RawPairing sourceDegree n) (x y : PhysicalCircle Empty n) :
    (circleSetoid sourceDegree sourceCircle n ⊥ P).r x y↔
      (gramCoordinateSetoid (rawEquiv n P)).r (circleEquiv n x) (circleEquiv n y) := by
  constructor
  · intro h
    exact circleSetoid_forward_le P h
  · intro h
    have hh:=circleSetoid_backward_le P h
    change (circleSetoid sourceDegree sourceCircle n ⊥ P).r
      ((circleEquiv n).symm (circleEquiv n x)) ((circleEquiv n).symm (circleEquiv n y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def circleQuotientEquiv {n : ℕ} (P : RawPairing sourceDegree n) :
    Quotient (circleSetoid sourceDegree sourceCircle n ⊥ P)≃
      Quotient (gramCoordinateSetoid (rawEquiv n P)) :=
  Quotient.congr (circleEquiv n) (circleSetoid_iff P)

end EllipsoidFitting.Graph.StationaryGramSource.NoSource

end
