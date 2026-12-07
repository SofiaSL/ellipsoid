import graph.offdiag.gram.ordered.fresh
import graph.offdiag.gram.ordered.decoration_pure
import graph.offdiag.gram.ordered.unit_rebuild
import graph.offdiag.gram.independent.cycle_decoder
import graph.offdiag.gram.ordered.singleton_fiber
import graph.offdiag.gram.ordered.whole_sample_erasure

/-!
# Gap injective

This module collects the following parts, each in its own section:

- `unit_sample_core`: Leading and tree grafts keep an offcore sample offcore
- `gap_first_sample`: The actual initial sample distinguishes a corner from a complete unit
-/

/-! ## `unit_sample_core` -/

section

/-! # Leading and tree grafts keep an offcore sample offcore

Genuine leading-root connectivity identifies the initial interval sample of a graft with the
retained old sample. The fresh-sample and gap-faithfulness results built on these, which need only
coverage of the selected edge, are in `ordered/covered_gap`.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

abbrev GramSampleIsCore {k : ℕ} (A : GramMinimalConfiguration k) (a : Fin k) : Prop :=
  GramIntrinsicBridgeCore A.1 (.inl (Quotient.mk A.1.sample a))

theorem gramSampleIsCore_lengthEquiv {k l : ℕ} (h : k=l)
    (A : GramMinimalConfiguration k) (a : Fin k) :
    GramSampleIsCore (gramMinimalConfigurationLengthEquiv h A) (Fin.cast h a) ↔
      GramSampleIsCore A a := by
  cases h
  rfl

/-- The first root of a leading graft is its actual retained cut sample;
therefore an offcore exterior sample remains offcore there. -/
theorem gramOrderedLeadingInsert_start_not_core {k n : ℕ}
    (hk : 0 < k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
    (i : Fin (k-n)) (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration (k-n))
    (hQ : ¬GramSampleIsCore Q i) :
    ¬GramSampleIsCore (gramOrderedLeadingInsert hk hn hn0 hq i P Q)
      (gramOrderedLeadingStart hk hn hn0 hq i) := by
  let a := gramOrderedLeadingStart hk hn hn0 hq i
  let R := gramMinimalConfigurationReindex Q (finCycle i) (finCycle_nextIndex i)
  have hz : (finCycle i).symm i=(⟨0,hq⟩ : Fin (k-n)) := by
    apply (finCycle i).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change i.val=(0+i.val)%(k-n)
    simp only [Nat.zero_add,Nat.mod_eq_of_lt i.isLt]
  have hret : gramOrderedLeadingRetainedEdge hk hn hn0 hq i i=
      gramChronologicalEdgeAt hk a n := by
    change gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n)
      (((finCycle i).symm i).val)=gramChronologicalEdgeAt hk a n
    rw [hz]
    exact gramChronologicalEdgeAt_zero hk _
  have hclose : (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1.sample.r
      (gramChronologicalEdgeAt hk a n) a :=
    gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 P.val.1 P.val.2.val
      P.property (gramMinimalConfigurationRaw R)
  intro h
  apply hQ
  apply (gramOrderedLeadingInsert_sample_core_iff hk hn hn0 hq i P Q i).mp
  rw [hret,Quotient.sound hclose]
  exact h

theorem gramOrderedLeadingExtend_sample_not_core {q n : ℕ}
    (hq : 0 < q) (hn : 0 < n) (i : Fin q) (hi : 0 < i.val)
    (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration q)
    (hQ : ¬GramSampleIsCore Q i) (a : Fin (q+n)) (ha : a.val=i.val) :
    ¬GramSampleIsCore (gramOrderedLeadingExtend hq hn i P Q) a := by
  let j : Fin (q+n-n) := Fin.cast (Nat.add_sub_cancel q n).symm i
  let R := gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel q n).symm Q
  have hR : ¬GramSampleIsCore R j :=
    fun h => hQ ((gramSampleIsCore_lengthEquiv (Nat.add_sub_cancel q n).symm Q i).mp h)
  have h := gramOrderedLeadingInsert_start_not_core (by omega : 0 < q+n)
    (by omega : n ≤ q+n) hn (by omega : 0 < q+n-n) j P R hR
  have hs : gramOrderedLeadingStart (by omega : 0 < q+n) (by omega : n ≤ q+n) hn
      (by omega : 0 < q+n-n) j=a := by
    apply Fin.ext
    change (if i.val=0 then q+n-n else i.val)=a.val
    rw [ite_eq_right (by omega : ¬i.val=0)]
    exact ha.symm
  rw [hs] at h
  exact h

theorem gramOrderedTreeInsert_sample_not_core {q : ℕ}
    (hq : 0 < q) (i : Fin q) (hi : 0 < i.val) (n : ℕ) (P : GramRootedLeadingWord n)
    (Q : GramMinimalConfiguration q) (hQ : ¬GramSampleIsCore Q i)
    (a : Fin (q+n)) (ha : a.val=i.val) :
    ¬GramSampleIsCore (gramOrderedTreeInsert hq i n P Q) a := by
  cases n with
  | zero =>
    have he : a=i := Fin.ext ha
    subst a
    exact hQ
  | succ n => exact gramOrderedLeadingExtend_sample_not_core hq (by omega) i hi P Q hQ a ha

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_first_sample` -/

section

/-! # The actual initial sample distinguishes a corner from a complete unit

The stop condition is the actual intrinsic core predicate. Positive unit
lists begin at the genuine fresh offcore sample, while a pure M corner
begins in the old successor core sample. Thus the final cyclic source at
zero requires no special flag or oracle.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramGapCornerRecord (n : ℕ) (P : GramRootedLeadingWord n) :
    GramIndependentGapDecoration n := ⟨⟨0,by omega⟩,gramOrderedUnitListZeroEquiv.symm (),P⟩

theorem exists_gramGapCornerRecord {n : ℕ} (C : GramIndependentGapDecoration n)
    (hz : C.1.val=0) : ∃P : GramRootedLeadingWord n,C=gramGapCornerRecord n P := by
  rcases C with ⟨⟨v,hv⟩,L,P⟩
  change v=0 at hz
  subst v
  have hL : L=gramOrderedUnitListZeroEquiv.symm () :=
    gramOrderedUnitListZeroEquiv.injective (Subsingleton.elim _ _)
  subst L
  exact ⟨P,rfl⟩

theorem gramOrderedGapInsert_corner {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q) :
    gramOrderedGapInsert hq i n (gramGapCornerRecord n P) Q=
      gramOrderedTreeInsert hq (nextIndex i) n P Q := by
  change gramMinimalConfigurationLengthEquiv (by omega : (q+n)+0=q+n)
    (gramOrderedUnitListInsert 0 (by omega : 0 < q+n)
      (Fin.castLE (by omega : q ≤ q+n) i) (gramOrderedUnitListZeroEquiv.symm ())
      (gramOrderedTreeInsert hq (nextIndex i) n P Q))=
        gramOrderedTreeInsert hq (nextIndex i) n P Q
  rw [gramOrderedUnitListInsert]
  rfl

theorem gapFirst_leading_start_core {k n : ℕ} (hk : 0 < k) (hn : n ≤ k)
    (hn0 : 0 < n) (hq : 0 < k-n) (i : Fin (k-n)) (P : GramZeroDefectSlice n)
    (Q : GramMinimalConfiguration (k-n)) (hQ : GramSampleIsCore Q i) :
    GramSampleIsCore (gramOrderedLeadingInsert hk hn hn0 hq i P Q)
      (gramOrderedLeadingStart hk hn hn0 hq i) := by
  let a := gramOrderedLeadingStart hk hn hn0 hq i
  let R := gramMinimalConfigurationReindex Q (finCycle i) (finCycle_nextIndex i)
  have hz : (finCycle i).symm i=(⟨0,hq⟩ : Fin (k-n)) := by
    apply (finCycle i).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change i.val=(0+i.val)%(k-n)
    simp only [Nat.zero_add,Nat.mod_eq_of_lt i.isLt]
  have hret : gramOrderedLeadingRetainedEdge hk hn hn0 hq i i=
      gramChronologicalEdgeAt hk a n := by
    change gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n)
      (((finCycle i).symm i).val)=gramChronologicalEdgeAt hk a n
    rw [hz]
    exact gramChronologicalEdgeAt_zero hk _
  have hclose : (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1.sample.r
      (gramChronologicalEdgeAt hk a n) a :=
    gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 P.val.1 P.val.2.val
      P.property (gramMinimalConfigurationRaw R)
  have hc := (gramOrderedLeadingInsert_sample_core_iff hk hn hn0 hq i P Q i).mpr hQ
  rw [hret,Quotient.sound hclose] at hc
  exact hc

theorem gapFirst_corner_core {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (i : Fin q)
    (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q)
    (hnext : nextIndex i∈gramIntrinsicCoreSourcePorts Q.1)
    (a : Fin (q+n)) (ha : a.val=i.val+1) :
    GramSampleIsCore (gramOrderedTreeInsert hq (nextIndex i) n P Q) a := by
  cases n with
  | zero => omega
  | succ n =>
    let j : Fin (q+(n+1)-(n+1)) := Fin.cast (Nat.add_sub_cancel q (n+1)).symm (nextIndex i)
    let R := gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel q (n+1)).symm Q
    have hR : GramSampleIsCore R j :=
      (gramSampleIsCore_lengthEquiv (Nat.add_sub_cancel q (n+1)).symm Q (nextIndex i)).mpr
        (((mem_gramIntrinsicCoreSourcePorts Q.1 _).mp hnext).1)
    have hc := gapFirst_leading_start_core (by omega : 0 < q+(n+1))
      (by omega : n+1 ≤ q+(n+1)) (by omega : 0 < n+1)
      (by omega : 0 < q+(n+1)-(n+1)) j P R hR
    have hs : gramOrderedLeadingStart (by omega : 0 < q+(n+1))
        (by omega : n+1 ≤ q+(n+1)) (by omega : 0 < n+1)
        (by omega : 0 < q+(n+1)-(n+1)) j=a := by
      apply Fin.ext
      change (if (nextIndex i).val=0 then q+(n+1)-(n+1) else (nextIndex i).val)=a.val
      rw [Nat.add_sub_cancel]
      change (if (i.val+1)%q=0 then q else (i.val+1)%q)=a.val
      by_cases ht : i.val+1 < q
      · rw [Nat.mod_eq_of_lt ht,ite_eq_right (by omega : ¬i.val+1=0)]
        exact ha.symm
      · have he : i.val+1=q := by have := i.isLt;omega
        rw [he,Nat.mod_self,ite_eq_left rfl]
        omega
    rw [hs] at hc
    exact hc

theorem gapFirst_record_transport {s t q : ℕ} (h : s=t)
    (hq : 0 < q) (i : Fin q) (C : GramIndependentGapDecoration s)
    (Q : GramMinimalConfiguration q) :
    gramOrderedGapInsert hq i t (Equiv.cast (congrArg GramIndependentGapDecoration h) C) Q=
      gramMinimalConfigurationLengthEquiv (congrArg (fun n : ℕ => q+n) h)
        (gramOrderedGapInsert hq i s C Q) := by
  cases h
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
