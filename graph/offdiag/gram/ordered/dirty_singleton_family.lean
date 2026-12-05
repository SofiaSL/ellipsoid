import graph.offdiag.gram.ordered.decoration_pure
import graph.offdiag.gram.ordered.fresh
import graph.offdiag.gram.fresh.dirty_tagged_segments

/-!
# Dirty singleton family

This module collects the following parts, each in its own section:

- `source_values`: Literal source positions in the genuine ordered decoder
- `covered_transport`: Ordered fresh insertion at an actual covered original incidence
- `dirty_mark_transport`: Actual ordered dirty subdivision charts and enriched marks
-/

/-! ## `source_values` -/

section

/-! # Literal source positions in the genuine ordered decoder

The finite sets below are the actual original source ports, with only
Fin proofs erased. The formulas retain every original position and show
that a whole decoded gap contributes no interior core source.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramIntrinsicCoreSourceValues {k : ℕ} (p : GramWickPattern k) : Finset ℕ :=
  (gramIntrinsicCoreSourcePorts p).image Fin.val

def gramSourceBeforeShift (i n x : ℕ) : ℕ :=
  if i=0 then x else if x< i then x else x+n

def gramSourceAfterShift (i n x : ℕ) : ℕ := if x≤ i then x else x+n

theorem gramMinimalConfigurationLengthEquiv_sourceValues {k l : ℕ} (h : k=l)
    (Q : GramMinimalConfiguration k) :
    gramIntrinsicCoreSourceValues (gramMinimalConfigurationLengthEquiv h Q).1 =
      gramIntrinsicCoreSourceValues Q.1 := by
  subst l;rfl

theorem gramOrderedLeadingInsert_sourceValues {k n : ℕ} (hk : 0< k) (hn : n≤ k)
    (hn0 : 0< n) (hq : 0< k-n) (i : Fin (k-n)) (P : GramZeroDefectSlice n)
    (Q : GramMinimalConfiguration (k-n)) :
    gramIntrinsicCoreSourceValues (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceBeforeShift i.val n) := by
  unfold gramIntrinsicCoreSourceValues
  rw [gramOrderedLeadingInsert_source_image,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro j _
  exact gramOrderedLeadingRetainedEdge_val hk hn hn0 hq i j

theorem gramOrderedLeadingExtend_sourceValues {q n : ℕ} (hq : 0< q) (hn : 0< n)
    (i : Fin q) (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration q) :
    gramIntrinsicCoreSourceValues (gramOrderedLeadingExtend hq hn i P Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceBeforeShift i.val n) := by
  unfold gramOrderedLeadingExtend
  rw [gramOrderedLeadingInsert_sourceValues,gramMinimalConfigurationLengthEquiv_sourceValues]
  rfl

theorem gramOrderedTreeInsert_sourceValues {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q) :
    gramIntrinsicCoreSourceValues (gramOrderedTreeInsert hq i n P Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceBeforeShift i.val n) := by
  cases n with
  | zero =>
    have hf : gramSourceBeforeShift i.val 0=id := by
      funext x;dsimp [gramSourceBeforeShift];split_ifs <;> omega
    rw [gramOrderedTreeInsert,hf,Finset.image_id]
  | succ n => exact gramOrderedLeadingExtend_sourceValues hq (by omega) i P Q

theorem gramOrderedTreeInsert_next_sourceValues {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q) :
    gramIntrinsicCoreSourceValues (gramOrderedTreeInsert hq (nextIndex i) n P Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val n) := by
  rw [gramOrderedTreeInsert_sourceValues]
  apply Finset.image_congr
  intro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  have hi:=i.isLt
  have hj:=j.isLt
  have hnext : (nextIndex i).val=if i.val+1< q then i.val+1 else 0 := by
    change (i.val+1)%q=if i.val+1< q then i.val+1 else 0
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have he : i.val+1=q := by omega
      rw [he,Nat.mod_self]
  change gramSourceBeforeShift (nextIndex i).val n j.val = _
  rw [hnext]
  by_cases h : i.val+1< q
  · rw [ite_eq_left h]
    dsimp [gramSourceBeforeShift,gramSourceAfterShift]
    split_ifs <;> omega
  · rw [ite_eq_right h]
    simp [gramSourceBeforeShift,gramSourceAfterShift,show j.val≤ i.val by omega]

theorem gramOrderedFreshInsert_sourceValues {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1))
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    gramIntrinsicCoreSourceValues (gramOrderedFreshInsert i π Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val 1) := by
  unfold gramIntrinsicCoreSourceValues
  rw [gramOrderedFreshInsert_source_image i π Q hA,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro j _
  exact gramOrderedFreshRetainedEdge_val i j

theorem gramOrderedFreshExtend_sourceValues {q : ℕ} (hq : 0< q) (i : Fin q)
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    gramIntrinsicCoreSourceValues (gramOrderedFreshExtend hq i π Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val 1) := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshInsert_sourceValues i π Q hA

theorem gramOrderedUnitInsert_sourceValues {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    gramIntrinsicCoreSourceValues (gramOrderedUnitInsert hq i n C Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val n) := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    rw [gramOrderedUnitInsert,gramMinimalConfigurationLengthEquiv_sourceValues,
      gramOrderedTreeInsert_sourceValues,gramOrderedFreshExtend_sourceValues hq i C.1 Q hA,
      Finset.image_image]
    apply Finset.image_congr
    intro x _
    change gramSourceBeforeShift (i.val+1) n (gramSourceAfterShift i.val 1 x) = _
    dsimp [gramSourceBeforeShift,gramSourceAfterShift]
    split_ifs <;> omega

theorem gramOrderedUnitListInsert_sourceValues (n : ℕ) {q : ℕ} (hq : 0< q)
    (i : Fin q) (C : GramOrderedOffcoreUnitList n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    gramIntrinsicCoreSourceValues (gramOrderedUnitListInsert n hq i C Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val n) := by
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero =>
      have hf : gramSourceAfterShift i.val 0=id := by
        funext x;dsimp [gramSourceAfterShift];split_ifs <;> omega
      rw [gramOrderedUnitListInsert,hf,Finset.image_id]
    | succ n =>
      rw [gramOrderedUnitListInsert,gramMinimalConfigurationLengthEquiv_sourceValues,
        gramOrderedUnitInsert_sourceValues _ _ _ _ _
          (gramOrderedUnitListInsert_pure_root _ _ _ _ Q ell hQ).1.1,
        ih (n-(gramOrderedUnitListSuccEquiv n C).1.val) (by omega),Finset.image_image]
      apply Finset.image_congr
      intro x _
      change gramSourceAfterShift i.val ((gramOrderedUnitListSuccEquiv n C).1.val+1)
        (gramSourceAfterShift i.val (n-(gramOrderedUnitListSuccEquiv n C).1.val) x) = _
      have hc:=(gramOrderedUnitListSuccEquiv n C).1.isLt
      dsimp [gramSourceAfterShift]
      split_ifs <;> omega

theorem gramOrderedGapInsert_sourceValues {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    gramIntrinsicCoreSourceValues (gramOrderedGapInsert hq i n C Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val n) := by
  unfold gramOrderedGapInsert
  rw [gramMinimalConfigurationLengthEquiv_sourceValues,
    gramOrderedUnitListInsert_sourceValues _ _ _ _ _ ell
      (gramOrderedTreeInsert_pure_root hq (nextIndex i) _ _ Q ell hQ),
    gramOrderedTreeInsert_next_sourceValues,Finset.image_image]
  apply Finset.image_congr
  intro x _
  change gramSourceAfterShift i.val C.1.val (gramSourceAfterShift i.val (n-C.1.val) x) = _
  have hc:=C.1.isLt
  dsimp [gramSourceAfterShift]
  split_ifs <;> omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `covered_transport` -/

section

/-! # Ordered fresh insertion at an actual covered original incidence

An actual clean block at the selected original edge suffices. The rest
of the generated word may have arbitrary nonempty enriched attachments.
Source positions and the cardinality of its actual attachment family
are transported through the two literal chronological charts.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramOrderedFreshOldStart_last {n : ℕ} (i : Fin (n+1)) :
    finCycle (gramOrderedFreshOldStart i) (Fin.last n)=i := by
  apply Fin.ext
  change (n+(if i.val=n then 0 else i.val+1))%(n+1)=i.val
  have hi:=i.isLt
  by_cases hz : i.val=n
  · simp only [ite_eq_left hz,Nat.add_zero,Nat.mod_eq_of_lt (show n< n+1 by omega)]
    exact hz.symm
  · rw [ite_eq_right hz,show n+(i.val+1)=(n+1)+i.val by omega]
    simp only [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt hi]

section
variable {n : ℕ} (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
variable (Q : GramMinimalConfiguration (n+1)) (hcovered : i∈gramIntrinsicCoveredEdges Q.1)
include hcovered
local notation "e" => finCycle (gramOrderedFreshOldStart i)
local notation "f" => finCycle (gramOrderedFreshParentStart i)
local notation "R" => gramMinimalConfigurationReindex Q e (finCycle_nextIndex (gramOrderedFreshOldStart i))
local notation "F" => gramFreshSingletonConfiguration n (π,R)

theorem exists_gramOrderedFreshRotatedCleanBlock_of_covered :
    ∃ B : GramIntrinsicCleanBlocks (gramMinimalPattern (R).2.val),
      Fin.last n∈gramIntrinsicCleanBlockEdges (gramMinimalPattern (R).2.val) B := by
  have hmem : Fin.last n∈gramIntrinsicCoveredEdges (R).1:=by
    change Fin.last n∈gramIntrinsicCoveredEdges (Q.1.cyclicReindex e)
    apply (gramIntrinsicCoveredEdges_cyclic_mem Q.1 e (finCycle_nextIndex (gramOrderedFreshOldStart i)) _).mpr
    rw [gramOrderedFreshOldStart_last]
    exact hcovered
  rw [←(R).2.property] at hmem
  obtain ⟨B,_,hB⟩:=Finset.mem_biUnion.mp hmem
  exact ⟨B,hB⟩

theorem gramOrderedFreshInsert_source_image_of_covered :
    gramIntrinsicCoreSourcePorts (gramOrderedFreshInsert i π Q).1=
      (gramIntrinsicCoreSourcePorts Q.1).image (gramOrderedFreshRetainedEdge i) := by
  obtain ⟨B,hB⟩:=exists_gramOrderedFreshRotatedCleanBlock_of_covered i Q hcovered
  have hF:=gramFreshCleanCoreSourcePorts_eq_image (R).1 (R).2.val π B hB
  rw [(R).2.property] at hF
  change gramIntrinsicCoreSourcePorts (F).val.1=
    (gramIntrinsicCoreSourcePorts (R).1).image Fin.castSucc at hF
  change gramIntrinsicCoreSourcePorts ((F).val.1.cyclicReindex (f).symm)=_
  rw [gramIntrinsicCoreSourcePorts_cyclic_eq_inverse_image (F).val.1 (F).val.2.val (f).symm
    (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i))),hF]
  change ((gramIntrinsicCoreSourcePorts (Q.1.cyclicReindex e)).image Fin.castSucc).image f=_
  rw [gramIntrinsicCoreSourcePorts_cyclic_eq_inverse_image Q.1 Q.2.val e
    (finCycle_nextIndex (gramOrderedFreshOldStart i)),Finset.image_image,Finset.image_image]
  rfl

theorem gramOrderedFreshInsert_sourceValues_of_covered :
    gramIntrinsicCoreSourceValues (gramOrderedFreshInsert i π Q).1=
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val 1) := by
  unfold gramIntrinsicCoreSourceValues
  rw [gramOrderedFreshInsert_source_image_of_covered i π Q hcovered,
    Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro j _
  exact gramOrderedFreshRetainedEdge_val i j

omit hcovered in
theorem gramOrderedFreshInsert_covered_retained (j : Fin (n+1)) :
    gramOrderedFreshRetainedEdge i j∈gramIntrinsicCoveredEdges (gramOrderedFreshInsert i π Q).1 ↔
      j∈gramIntrinsicCoveredEdges Q.1 := by
  change gramOrderedFreshRetainedEdge i j∈gramIntrinsicCoveredEdges ((F).val.1.cyclicReindex (f).symm) ↔ _
  rw [gramIntrinsicCoveredEdges_cyclic_mem (F).val.1 (f).symm
    (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i)))]
  unfold gramOrderedFreshRetainedEdge
  rw [Equiv.symm_apply_apply]
  change ((e).symm j).castSucc∈gramIntrinsicCoveredEdges (gramFreshInsertedPattern (R).1 (R).2.val π) ↔ _
  rw [gramFreshCoveredEdge_old_iff,(R).2.property]
  change (e).symm j∈gramIntrinsicCoveredEdges (Q.1.cyclicReindex e) ↔ _
  rw [gramIntrinsicCoveredEdges_cyclic_mem Q.1 e
    (finCycle_nextIndex (gramOrderedFreshOldStart i)),Equiv.apply_symm_apply]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_mark_transport` -/

section

/-! # Actual ordered dirty subdivision charts and enriched marks

The dirty and nonloop data are on the literal selected OLD edge. They
imply the required tests in the computed old cyclic chart. The graph is
its genuine path3 subdivision; attachment and tagged-port maps start at
the literal old minimum and retain the two original cyclic charts.
The endpoint map depends on the actual attachment tag.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

def gramTaggedPatternEquiv {k : ℕ} {p q : GramWickPattern k} (h : p=q) :
    GramIntrinsicTaggedCorePort p ≃ GramIntrinsicTaggedCorePort q :=
  Equiv.cast (congrArg GramIntrinsicTaggedCorePort h)

@[simp] theorem gramTaggedPatternEquiv_original {k : ℕ} {p q : GramWickPattern k}
    (h : p=q) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePort_original (gramTaggedPatternEquiv h z)=
      gramIntrinsicTaggedCorePort_original z := by
  cases h
  rfl

theorem gramIntrinsicTaggedCorePortCyclicEquiv_symm_original {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀j,e (nextIndex j)=nextIndex (e j)) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePort_original ((gramIntrinsicTaggedCorePortCyclicEquiv p W e he).symm z)=
      (gramSampleEndpointCyclicEquiv e).symm (gramIntrinsicTaggedCorePort_original z) := by
  apply (gramSampleEndpointCyclicEquiv e).injective
  rw [Equiv.apply_symm_apply]
  have h := gramIntrinsicTaggedCorePortCyclicEquiv_original p W e he
    ((gramIntrinsicTaggedCorePortCyclicEquiv p W e he).symm z)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

section
variable {n : ℕ} (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
variable (Q : GramMinimalConfiguration (n+1))
variable (hd : i∈gramIntrinsicDirtyOriginalEdges Q.1) (hne : ¬Q.1.sample.r i (nextIndex i))
noncomputable def gramOrderedDirtyRotatedConfiguration {n : ℕ} (i : Fin (n+1))
    (Q : GramMinimalConfiguration (n+1)) : GramMinimalConfiguration (n+1) :=
  gramMinimalConfigurationReindex Q (finCycle (gramOrderedFreshOldStart i))
    (finCycle_nextIndex (gramOrderedFreshOldStart i))

theorem gramOrderedDirtyRotated_dirty {n : ℕ} (i : Fin (n+1))
    (Q : GramMinimalConfiguration (n+1)) (hd : i∈gramIntrinsicDirtyOriginalEdges Q.1) :
    Fin.last n∈gramIntrinsicDirtyOriginalEdges
      (gramMinimalPattern (gramOrderedDirtyRotatedConfiguration i Q).2.val) := by
  rw [(gramOrderedDirtyRotatedConfiguration i Q).2.property]
  change Fin.last n∈gramIntrinsicDirtyOriginalEdges
    (Q.1.cyclicReindex (finCycle (gramOrderedFreshOldStart i)))
  rw [gramIntrinsicDirtyOriginalEdges_cyclic_mem Q.1 _
    (finCycle_nextIndex (gramOrderedFreshOldStart i)),gramOrderedFreshOldStart_last]
  exact hd

local notation "R" => gramOrderedDirtyRotatedConfiguration i Q
local notation "F" => Subtype.val (gramFreshSingletonConfiguration n (π,R))
local notation "f" => finCycle (gramOrderedFreshParentStart i)
local notation "hdR" => gramOrderedDirtyRotated_dirty i Q hd
end
end EllipsoidFitting.Graph.CompressedLiftGram

end
