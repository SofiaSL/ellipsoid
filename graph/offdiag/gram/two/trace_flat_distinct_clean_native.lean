import graph.offdiag.gram.two.trace_terminal_proper_numeric
import graph.offdiag.gram.two.trace_other_copy_singleton_transport
import graph.multi.walk.gap_no_leading
import graph.vertical.root.pair.full_no_leading_domain
import graph.offdiag.gram.two.trace_flat_open_clean_chart
import graph.multi.walk.two.walk_other_no_leading
import graph.offdiag.gram.two.trace_flat_original_crossing_count

/-!
# Trace flat distinct clean native

This module collects the following parts, each in its own section:

- `trace_flat_cyclic_no_leading`
- `trace_flat_distinct_clean_native`
-/

/-! ## `trace_flat_cyclic_no_leading` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof
open StationaryGramSource.LeadingInterval

noncomputable def selectedOriginalRawEquiv (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) :
    NativeRaw l ≃ Raw (l b+1) (l (Fin.rev b)+1) :=
  Fin.cases (motive:=fun b=>NativeRaw l ≃ Raw (l b+1) (l (Fin.rev b)+1))
    (rawSumChart l e0)
    (fun i=>by have hi : i=(0 : Fin 1):=Subsingleton.elim _ _;subst i
               exact (rawSumChart l e0).trans rawSwapEquiv) b

noncomputable def selectedOriginalSlots (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) :
    NativeSlots l ≃ Slots (l b+1) (l (Fin.rev b)+1) :=
  Fin.cases (motive:=fun b=>NativeSlots l ≃ Slots (l b+1) (l (Fin.rev b)+1))
    (originalSlots l e0)
    (fun i=>by have hi : i=(0 : Fin 1):=Subsingleton.elim _ _;subst i
               exact (originalSlots l e0).trans (Equiv.sumComm _ _)) b

theorem selectedOriginalSlots_mate (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (b : Fin 2) (P : NativeRaw l) (z : NativeSlots l) :
    (selectedOriginalRawEquiv l e0 b P).val (selectedOriginalSlots l e0 b z)=
      selectedOriginalSlots l e0 b (P.val z) := by
  fin_cases b
  · exact originalSlots_mate l e0 P z
  · change (rawSwap (rawSumChart l e0 P)).val (Sum.swap (originalSlots l e0 z))=_
    rw [rawSwap_mate,originalSlots_mate]
    rfl

theorem selectedOriginalSlots_path (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (b : Fin 2) (a : Fin (l b)) (u : Fin 4) (v : Fin 1) :
    selectedOriginalSlots l e0 b ⟨.inr ⟨b,(a,u)⟩,v⟩=
      .inl ⟨(ProtectedPath.rotation (e0 b) a.castSucc,u),v⟩ := by
  fin_cases b <;> rfl

noncomputable def selectedProtectedRaw (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) (P : NativeRaw l) :
    ProtectedPath.NativeRaw (l b) (l (Fin.rev b)+1) :=
  (ProtectedPath.rawEquiv (e0 b)).symm (selectedOriginalRawEquiv l e0 b P)

theorem selectedProtectedRaw_rebuild (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) (P : NativeRaw l) :
    ProtectedPath.rawEquiv (e0 b) (selectedProtectedRaw l e0 b P)=
      selectedOriginalRawEquiv l e0 b P :=
  (ProtectedPath.rawEquiv (e0 b)).apply_symm_apply _

noncomputable def selectedProtectedSlots (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) :
    GlobalSlots (StationaryGramSource.degree
      (MultiWalkSource.OpenClean.retainedDegree sourceDegree l b) (l b)) ≃
    ProtectedPath.NativeSlots (l b) (l (Fin.rev b)+1) :=
  ((MultiWalkSource.OpenClean.selfSlots sourceDegree l b).trans
    (selectedOriginalSlots l e0 b)).trans (ProtectedPath.slotChart (e0 b)).symm

theorem selectedProtectedSlots_mate (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) (P : NativeRaw l)
    (z : GlobalSlots (StationaryGramSource.degree
      (MultiWalkSource.OpenClean.retainedDegree sourceDegree l b) (l b))) :
    (selectedProtectedRaw l e0 b P).val (selectedProtectedSlots l e0 b z)=
      selectedProtectedSlots l e0 b ((MultiWalkSource.OpenClean.selfRaw sourceDegree l b P).val z) := by
  let E:=ProtectedPath.slotChart (ell:=l (Fin.rev b)+1) (e0 b)
  let H:=selectedProtectedSlots l e0 b
  let S:=MultiWalkSource.OpenClean.selfSlots sourceDegree l b
  let A:=selectedOriginalSlots l e0 b
  have hH (w) : E (H w)=A (S w) := E.apply_symm_apply _
  have hQ:=selectedProtectedRaw_rebuild l e0 b P
  have hh:=ProtectedPath.rawEquiv_mate (e0 b) (selectedProtectedRaw l e0 b P) (H z)
  rw [hQ] at hh
  apply E.injective
  calc
    _ = (selectedOriginalRawEquiv l e0 b P).val (E (H z)) := hh.symm
    _ = (selectedOriginalRawEquiv l e0 b P).val (A (S z)) := by rw [hH]
    _ = A (P.val (S z)) := selectedOriginalSlots_mate l e0 b P (S z)
    _ = A (S ((MultiWalkSource.OpenClean.selfRaw sourceDegree l b P).val z)) := by
      rw [MultiWalkSource.OpenClean.selfSlots_mate]
    _ = _ := (hH _).symm

theorem selectedProtectedSlots_interval (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) (J : Site (l b)) (z : GramWickSlot J.length) :
    selectedProtectedSlots l e0 b
      (slot (MultiWalkSource.OpenClean.retainedDegree sourceDegree l b) J z)=
    slot (ProtectedPath.retainedDegree (l (Fin.rev b)+1)) J z := by
  apply (ProtectedPath.slotChart (e0 b)).injective
  simp only [selectedProtectedSlots,Equiv.trans_apply,Equiv.apply_symm_apply]
  change selectedOriginalSlots l e0 b
    (MultiWalkSource.OpenClean.selfSlots sourceDegree l b
      (slot (MultiWalkSource.OpenClean.retainedDegree sourceDegree l b) J z))=_
  rw [MultiWalkSource.OpenClean.selfSlots_interval]
  rcases z with ⟨⟨a,u⟩,v⟩
  have hv : v=(0 : Fin 1):=Subsingleton.elim _ _
  subst v
  change selectedOriginalSlots l e0 b
    ⟨.inr ⟨b,(edge J a,u)⟩,(0 : Fin 1)⟩=
      ProtectedPath.slotChart (e0 b) ⟨.inr (edge J a,u),(0 : Fin 1)⟩
  rw [selectedOriginalSlots_path,ProtectedPath.slotChart_gram]

/-- This chart computes the entire selected interval domain, not only
an image of signed streams. -/
theorem selectedProtected_noLeading_iff (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) (P : NativeRaw l) :
    StationaryGramSource.IntrinsicLeading.NoLeading
      (ProtectedPath.retainedDegree (l (Fin.rev b)+1)) (selectedProtectedRaw l e0 b P)  ↔ 
    MultiWalkSource.NoLeadingWalk sourceDegree l P b :=
  StationaryGramSource.IntrinsicLeading.noLeading_iff_of_site_equiv
    (MultiWalkSource.OpenClean.retainedDegree sourceDegree l b)
    (ProtectedPath.retainedDegree (l (Fin.rev b)+1))
    (MultiWalkSource.OpenClean.selfRaw sourceDegree l b P) (selectedProtectedRaw l e0 b P)
    (Equiv.refl (Site (l b))) (selectedProtectedSlots l e0 b).toEmbedding
    (fun _ => rfl) (fun J z => (selectedProtectedSlots_interval l e0 b J z).symm)
    (selectedProtectedSlots_mate l e0 b P)

theorem cyclicNoLeading_iff_nativeWalk (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) (P : NativeRaw l) (u : Fin 4)
    (hz : Crossing (selectedOriginalRawEquiv l e0 b P) (.inl ⟨(e0 b,u),0⟩)) :
    CyclicNoLeading (Nat.zero_lt_succ (l b)) (selectedOriginalRawEquiv l e0 b P)  ↔ 
    MultiWalkSource.NoLeadingWalk sourceDegree l P b := by
  have hQ:=selectedProtectedRaw_rebuild l e0 b P
  have hz' : Crossing (ProtectedPath.rawEquiv (e0 b) (selectedProtectedRaw l e0 b P))
      (.inl ⟨(e0 b,u),0⟩) := by rw [hQ];exact hz
  have h:=cyclicNoLeading_iff_protectedPath (e0 b) (selectedProtectedRaw l e0 b P) u hz'
  rw [hQ] at h
  exact h.trans (selectedProtected_noLeading_iff l e0 b P)

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end
