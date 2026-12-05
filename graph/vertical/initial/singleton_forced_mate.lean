import graph.vertical.initial.alternating_cycle_geometry
import graph.wick.matching_edge_chart
import graph.vertical.initial.local.source
import graph.vertical.initial.rooted.singleton_circle_bound

/-!
# Singleton forced mate

This module collects the following parts, each in its own section:

- `iterated_matching_contraction`: Exact repeated contraction of a fixed old-slot pairing
- `mixed_source_middle`: Actual external mates above a mixed source circle create a middle class
-/

/-! ## `iterated_matching_contraction` -/

section

/-! # Exact repeated contraction of a fixed old-slot pairing

Each fixed pair is removed by the checked matching surgery. The original
entering partners, together with the final root matching, recover the entire
original matching. Only the final root alphabet has the sharp half-degree
bound here; no sharp bound for the complete partner record is asserted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

universe u
variable {A B I : Type*}

/-- An injective coloring has exactly the same legal pairings as plain slots. -/
def injectiveColorEquiv (color : A → I) (hcolor : Function.Injective color) :
    Wick.Pairing color ≃ PlainMatching A where
  toFun := forgetColors
  invFun P := ⟨P.val,P.property.1,fun x h => P.property.2 x (hcolor h)⟩
  left_inv P := by apply Subtype.ext; rfl
  right_inv P := by apply Subtype.ext; rfl

/-- Relabel a plain matching while retaining its exact mate permutation. -/
def plainMatchingEquiv (E : A ≃ B) : PlainMatching A ≃ PlainMatching B where
  toFun P := ⟨E.symm.trans (P.val.trans E),
    fun b => by simp only [Equiv.trans_apply,Equiv.apply_symm_apply,
      Equiv.symm_apply_apply,P.property.1],
    fun b h => P.property.2 (E.symm b) (by
      have hh := congrArg E.symm h
      simpa only [id_eq,Equiv.trans_apply,Equiv.symm_apply_apply] using hh)⟩
  invFun P := ⟨E.trans (P.val.trans E.symm),
    fun a => by simp only [Equiv.trans_apply,Equiv.apply_symm_apply,
      Equiv.symm_apply_apply,P.property.1],
    fun a h => P.property.2 (E a) (by
      have hh := congrArg E h
      simpa only [id_eq,Equiv.trans_apply,Equiv.apply_symm_apply] using hh)⟩
  left_inv P := by
    apply Wick.Pairing.ext
    intro a
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  right_inv P := by
    apply Wick.Pairing.ext
    intro b
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]

@[simp] theorem plainMatchingEquiv_apply (E : A ≃ B) (P : PlainMatching A) (a : A) :
    (plainMatchingEquiv E P).val (E a)=E (P.val a) := by
  change E (P.val (E.symm (E a)))=E (P.val a)
  rw [Equiv.symm_apply_apply]

/-- The complement of the displayed final pair is literally the old slots. -/
noncomputable def stripFinalPairEquiv (A : Type*) : A ≃ Wick.Remaining
    (Sum.inr false : A ⊕ Bool) (Sum.inr true) :=
  Equiv.ofBijective (fun a => ⟨Sum.inl a,by simp⟩) (by
    constructor
    · intro a b h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨z,ha,hb⟩
      cases z with
      | inl a => exact ⟨a,rfl⟩
      | inr b =>
        cases b with
        | false => exact False.elim (ha rfl)
        | true => exact False.elim (hb rfl))

/-- Reindex the actual remaining matching, whose subtype-value coloring is
injective, back to its retained plain slots. -/
noncomputable def remainingMatchingEquiv (A : Type*) :
    Wick.Pairing (fun z : Wick.Remaining
      (Sum.inr false : A ⊕ Bool) (Sum.inr true) => (z : A ⊕ Bool)) ≃ PlainMatching A :=
  (injectiveColorEquiv _ Subtype.val_injective).trans
    (plainMatchingEquiv (stripFinalPairEquiv A).symm)

private theorem finalPair_ne (A : Type*) :
    (Sum.inr false : A ⊕ Bool) ≠ Sum.inr true := by simp

noncomputable def contractFinalPair (P : PlainMatching (A ⊕ Bool)) :
    (A ⊕ Bool) × PlainMatching A :=
  (P.val (Sum.inr false), remainingMatchingEquiv A
    (contractionRemainder P (Sum.inr false) (Sum.inr true) (finalPair_ne A)))

/-- Repeated fixed pairs are explicit summands, so their order and endpoints
are part of the input rather than choices made by the pruning algorithm. -/
def IteratedSlots (R : Type u) : ℕ → Type u
  | 0 => R
  | n+1 => IteratedSlots R n ⊕ Bool

/-- All non-root data retained by exact surgery are original entering
partners. This record is exact but is not claimed to have sharp entropy. -/
def PruningRecord (R : Type u) : ℕ → Type u
  | 0 => PlainMatching R
  | n+1 => IteratedSlots R (n+1) × PruningRecord R n

noncomputable def pruneRecord (R : Type u) :
    (n : ℕ) → PlainMatching (IteratedSlots R n) → PruningRecord R n
  | 0,P => P
  | n+1,P => let step := contractFinalPair P
    (step.1,pruneRecord R n step.2)

def recordRootMatching (R : Type u) : (n : ℕ) → PruningRecord R n → PlainMatching R
  | 0,P => P
  | n+1,record => recordRootMatching R n record.2

noncomputable def prunedRootMatching (R : Type u) (n : ℕ)
    (P : PlainMatching (IteratedSlots R n)) : PlainMatching R :=
  recordRootMatching R n (pruneRecord R n P)

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end

/-! ## `mixed_source_middle` -/

section

/-! # Actual external mates above a mixed source circle create a middle class -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport CactusSeparatorProof

/-- Opposite chronological row colors at one physical source circle send
actual mates to both sides of this copy. The unchanged circle class is
therefore a genuine middle appearance. -/
theorem mixed_source_circle_middle_of_external {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (b : Fin K) (hk : k b=0 ∨ k b=4) (e : Fin ((τ b).interior+2))
    (hmix : CircleMixed (τ b).wrap.toShape (fun q _ => wrappedRowDirection p b q)
      ((τ b).wrapEmbedding.circle e))
    (hext : ∀ x : LocalSourceSlots (τ b) e,
      (W.val.val (localSourceSlot τ k b hk e x)).1.1 ≠ b)
    (hz : middleRowClasses p b=∅) : 1 ≤ weightedMiddle p b := by
  obtain ⟨x,y,hne⟩ := mixed_wrap_circle_direction_nonconstant p k b hk e hmix
  have hrow (z : LocalSourceSlots (τ b) e) :
      rowFirst p (Quotient.mk p.square (factorRow τ (localSourceSlot τ k b hk e z).1))=b ∨
      rowLast p (Quotient.mk p.square (factorRow τ (localSourceSlot τ k b hk e z).1))=b := by
    apply rowClass_first_or_last_of_no_middle p b hz
    exact (mem_squareAt_iff p b _).mpr ⟨factorRow τ (localSourceSlot τ k b hk e z).1,
      by rw [factorRow_copy,localSourceSlot_copy],rfl⟩
  have hboth (u v : LocalSourceSlots (τ b) e)
      (hf : rowFirst p (Quotient.mk p.square
        (factorRow τ (localSourceSlot τ k b hk e u).1))=b)
      (hl : rowLast p (Quotient.mk p.square
        (factorRow τ (localSourceSlot τ k b hk e v).1))=b) :
      1 ≤ weightedMiddle p b := by
    have hfuture := external_mate_circle_future_of_rowFirst p k W
      (localSourceSlot τ k b hk e u)
      (by simpa only [localSourceSlot_copy] using hext u)
      (by simpa only [localSourceSlot_copy] using hf)
    have hpast := external_mate_circle_past_of_rowLast p k W
      (localSourceSlot τ k b hk e v)
      (by simpa only [localSourceSlot_copy] using hext v)
      (by simpa only [localSourceSlot_copy] using hl)
    simp only [localSourceSlot_copy,localSourceSlot_circle] at hfuture hpast
    exact weightedMiddle_pos_of_circle_middle p b _
      (circle_class_mem_middle p b (sourceCircle τ b e) rfl hpast hfuture)
  by_cases hx : rowFirst p (Quotient.mk p.square
      (factorRow τ (localSourceSlot τ k b hk e x).1))=b
  · have hy : ¬rowFirst p (Quotient.mk p.square
        (factorRow τ (localSourceSlot τ k b hk e y).1))=b := by
      intro hy
      exact hne (by simp only [localSourceDirection,hx,hy,decide_true])
    exact hboth x y hx ((hrow y).resolve_left hy)
  · have hy : rowFirst p (Quotient.mk p.square
        (factorRow τ (localSourceSlot τ k b hk e y).1))=b := by
      by_contra hy
      exact hne (by simp only [localSourceDirection,hx,hy,decide_false])
    exact hboth y x hy ((hrow x).resolve_left hx)

end EllipsoidFitting.Graph.InitialRootedWick

end
