import graph.vertical.initial.local.source
import graph.vertical.initial.singleton_forced_mate
import graph.vertical.initial.alternating_cycle_geometry

/-!
# Skeleton sample

This module collects the following parts, each in its own section:

- `outer_mates`: An outer root slot can remain in its copy only through a source circle
- `skeleton`: Actual full-root skeleton and exact retained-partner record
- `skeleton_sample`: Actual sample classes survive fixed old-row pruning
-/

/-! ## `outer_mates` -/

section

/-! # An outer root slot can remain in its copy only through a source circle -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival

def outerRootIndex (u : Fin 2) : Fin 4 := ⟨u.val,by omega⟩

@[simp] theorem rootCircle_outerRootIndex (σ : FramedShape) (u : Fin 2) :
    rootCircle σ (outerRootIndex u)=Sum.inr u := by
  fin_cases u <;> rfl

/-- Color exclusion and distinct outer ports leave only a physical source
circle when an outer root factor has a mate in its own copy. -/
theorem root_outer_internal_hits_source {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (u : Fin 2) (r : Fin (extraDegree (k b) (outerRootIndex u)))
    (hcopy : (W.val.val (rootSlot τ k b (outerRootIndex u) r)).1.1=b) :
    ∃ e : Fin ((τ b).interior+2),
      p.circle.r (sourceCircle τ b e) (outerCircle τ b u) := by
  have hc := congrArg Prod.snd (W.property (rootSlot τ k b (outerRootIndex u) r))
  have hne := W.val.property.2 (rootSlot τ k b (outerRootIndex u) r)
  change Quotient.mk p.circle
      (factorCircle τ (W.val.val (rootSlot τ k b (outerRootIndex u) r)).1)=
    Quotient.mk p.circle (⟨b,rootCircle (τ b) (outerRootIndex u)⟩) at hc
  rw [rootCircle_outerRootIndex] at hc
  rcases hm : W.val.val (rootSlot τ k b (outerRootIndex u) r) with ⟨⟨d,f⟩,s⟩
  rw [hm] at hcopy hc hne
  change d=b at hcopy
  subst d
  have hrel := Quotient.exact hc
  cases f with
  | inl z => exact ⟨z.2,hrel⟩
  | inr v =>
    fin_cases v
    · fin_cases u
      · exact False.elim (hne rfl)
      · exact False.elim (p.outer_distinct b hrel)
    · fin_cases u
      · exact False.elim (p.outer_distinct b (p.circle.symm hrel))
      · exact False.elim (hne rfl)
    · exact ⟨(τ b).toShape.left,hrel⟩
    · exact ⟨(τ b).toShape.right,hrel⟩

theorem root_outer_mate_external_of_no_source_hit {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (u : Fin 2)
    (hport : ¬∃ e : Fin ((τ b).interior+2),
      p.circle.r (sourceCircle τ b e) (outerCircle τ b u))
    (r : Fin (extraDegree (k b) (outerRootIndex u))) :
    (W.val.val (rootSlot τ k b (outerRootIndex u) r)).1.1≠b := by
  intro hcopy
  exact hport (root_outer_internal_hits_source p k W b u r hcopy)

theorem root_outer_mate_external_of_no_collision {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (hzero : ¬OuterSourceCollision p b) (u : Fin 2)
    (r : Fin (extraDegree (k b) (outerRootIndex u))) :
    (W.val.val (rootSlot τ k b (outerRootIndex u) r)).1.1≠b := by
  apply root_outer_mate_external_of_no_source_hit p k W b u ?_ r
  intro h
  fin_cases u
  · exact hzero (Or.inl h)
  · exact hzero (Or.inr h)

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `skeleton` -/

section

/-! # Actual full-root skeleton and exact retained-partner record

The pruning acts on the literal four root slots per copy and the fixed
Q pairs in each old row. The complete record recovers every original mate;
its root projection alone is not asserted to recover source excursions.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

private def lastPairIndexEquiv (n : ℕ) :
    (Fin n × Bool) ⊕ Bool ≃ Fin (n+1) × Bool :=
  (Equiv.sumCongr (Equiv.refl (Fin n × Bool)) (Equiv.punitProd.{0,0} Bool).symm).trans
    ((Equiv.sumProdDistrib (Fin n) PUnit.{1} Bool).symm.trans
      (Equiv.prodCongr
        ((Equiv.optionEquivSumPUnit.{0,0} (Fin n)).symm.trans finSuccEquivLast.symm)
        (Equiv.refl Bool)))

@[simp] private theorem lastPairIndexEquiv_inl (n : ℕ) (i : Fin n) (b : Bool) :
    lastPairIndexEquiv n (Sum.inl (i,b))=(Fin.castSucc i,b) := by
  simp [lastPairIndexEquiv]

@[simp] private theorem lastPairIndexEquiv_inr (n : ℕ) (b : Bool) :
    lastPairIndexEquiv n (Sum.inr b)=(Fin.last n,b) := by
  simp [lastPairIndexEquiv]

/-- The recursive pruning order only enumerates fixed pairs; it does not
change which two slots comprise any old-row Q pair. -/
def iteratedSlotsEquiv (R : Type) :
    (n : ℕ) → IteratedSlots R n ≃ R ⊕ (Fin n × Bool)
  | 0 => (Equiv.sumEmpty R (Fin 0 × Bool)).symm
  | n+1 => (Equiv.sumCongr (iteratedSlotsEquiv R n) (Equiv.refl Bool)).trans
    ((Equiv.sumAssoc R (Fin n × Bool) Bool).trans
      (Equiv.sumCongr (Equiv.refl R) (lastPairIndexEquiv n)))

@[simp] theorem iteratedSlotsEquiv_succ_inr (R : Type) (n : ℕ) (b : Bool) :
    iteratedSlotsEquiv R (n+1) (Sum.inr b)=Sum.inr (Fin.last n,b) := by
  change Sum.inr (lastPairIndexEquiv n (Sum.inr b))=Sum.inr (Fin.last n,b)
  rw [lastPairIndexEquiv_inr]

theorem iteratedSlotsEquiv_succ_inl (R : Type) (n : ℕ) (z : IteratedSlots R n) :
    iteratedSlotsEquiv R (n+1) (Sum.inl z)=
      Sum.map id (fun a : Fin n × Bool => (Fin.castSucc a.1,a.2))
        (iteratedSlotsEquiv R n z) := by
  change (Equiv.sumCongr (Equiv.refl R) (lastPairIndexEquiv n))
    ((Equiv.sumAssoc R (Fin n × Bool) Bool) (Sum.inl (iteratedSlotsEquiv R n z)))=_
  cases h : iteratedSlotsEquiv R n z with
  | inl r => rfl
  | inr a =>
    rcases a with ⟨i,b⟩
    change Sum.inr (lastPairIndexEquiv n (Sum.inl (i,b)))=Sum.inr (Fin.castSucc i,b)
    rw [lastPairIndexEquiv_inl]

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end

/-! ## `skeleton_sample` -/

section

/-! # Actual sample classes survive fixed old-row pruning

The Q involution stays inside one old physical row. Only this sample-class
label is transported through matching surgery; circle and Hermite factor
labels are retained by the full reconstruction record, not by the root
matching alone.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

variable {A L : Type*}

/-- Removing an isolated final pair retains exactly its actual other mates. -/
theorem contractFinalPair_retained (P : PlainMatching (A ⊕ Bool)) (a : A) :
    Sum.inl ((contractFinalPair P).2.val a)=
      (isolatePair P (Sum.inr false) (Sum.inr true)).val (Sum.inl a) := by
  let R := contractionRemainder P (Sum.inr false) (Sum.inr true) (by simp)
  have h := congrArg Subtype.val
    ((stripFinalPairEquiv A).apply_symm_apply (R.val (stripFinalPairEquiv A a)))
  change Sum.inl ((contractFinalPair P).2.val a)=(R.val (stripFinalPairEquiv A a) : A ⊕ Bool) at h
  exact h.trans (Wick.remove_apply_val _ _ _)

theorem contractFinalPair_preserves_label (P : PlainMatching (A ⊕ Bool))
    (label : A ⊕ Bool → L) (hP : ∀ z,label (P.val z)=label z)
    (hpair : label (Sum.inr false)=label (Sum.inr true)) (a : A) :
    label (Sum.inl ((contractFinalPair P).2.val a))=label (Sum.inl a) := by
  rw [contractFinalPair_retained]
  exact isolatePair_preserves_label P label hP _ _ hpair.symm _

universe u v

def rootInclusion (R : Type u) : (n : ℕ) → R → IteratedSlots R n
  | 0,r => r
  | n+1,r => Sum.inl (rootInclusion R n r)

/-- The input label is constant on every pair of the fixed Q matching. -/
def FixedPairConstant (R : Type u) {L : Type v} :
    (n : ℕ) → (IteratedSlots R n → L) → Prop
  | 0,_ => True
  | n+1,label => label (Sum.inr false)=label (Sum.inr true) ∧
    FixedPairConstant R n (fun z => label (Sum.inl z))

theorem prunedRootMatching_preserves_label (R : Type u) {L : Type v} (n : ℕ)
    (P : PlainMatching (IteratedSlots R n)) (label : IteratedSlots R n → L)
    (hP : ∀ z,label (P.val z)=label z) (hQ : FixedPairConstant R n label) (r : R) :
    label (rootInclusion R n ((prunedRootMatching R n P).val r))=
      label (rootInclusion R n r) := by
  induction n with
  | zero => exact hP r
  | succ n ih =>
    change label (Sum.inl (rootInclusion R n
      ((prunedRootMatching R n (contractFinalPair P).2).val r)))=
      label (Sum.inl (rootInclusion R n r))
    exact ih (contractFinalPair P).2 (fun z => label (Sum.inl z))
      (contractFinalPair_preserves_label P label hP hQ.1) hQ.2

@[simp] theorem iteratedSlotsEquiv_rootInclusion (R : Type) (n : ℕ) (r : R) :
    iteratedSlotsEquiv R n (rootInclusion R n r)=Sum.inl r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rootInclusion,iteratedSlotsEquiv_succ_inl,ih,Sum.map_inl,id_eq]

/-- Any label on the root indices and the fixed-pair indices is constant
on the prescribed Q pairs, regardless of the pair enumeration. -/
theorem fixedPairConstant_coordinateLabel (R : Type) {L : Type} (rootLabel : R → L)
    (n : ℕ) (pairLabel : Fin n → L) :
    FixedPairConstant R n (fun z => Sum.elim rootLabel (fun a => pairLabel a.1)
      (iteratedSlotsEquiv R n z)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · simp only [iteratedSlotsEquiv_succ_inr,Sum.elim_inr]
    · have heq : (fun z : IteratedSlots R n => Sum.elim rootLabel
          (fun a => pairLabel a.1) (iteratedSlotsEquiv R (n+1) (Sum.inl z)))=
        (fun z => Sum.elim rootLabel (fun a => pairLabel (Fin.castSucc a.1))
          (iteratedSlotsEquiv R n z)) := by
        funext z
        cases h : iteratedSlotsEquiv R n z with
        | inl r => rw [iteratedSlotsEquiv_succ_inl,h];rfl
        | inr a => rw [iteratedSlotsEquiv_succ_inl,h];rfl
      change FixedPairConstant R n _
      rw [heq]
      exact ih (fun i => pairLabel (Fin.castSucc i))

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end
