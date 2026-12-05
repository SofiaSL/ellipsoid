import graph.offdiag.gram.original.singleton_mark_transport
import graph.offdiag.gram.core.source
import graph.offdiag.gram.core.path
import graph.offdiag.gram.canonical.clean_port_insert
import graph.offdiag.gram.pure.cycle_root_slices

/-!
# Source root slices

Exact arbitrary-core cyclic source slicing
-/

/-! ## `source_root_slices` -/

section

/-! # Exact arbitrary-core cyclic source slicing

The source count is the literal number of outgoing original core ports.
No empty attachment or parity condition is imposed. The deficit multiplier
is retained inside the signed weight, and the double count includes
periodic original configurations without a free-action hypothesis.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- A cyclic-invariant weight may carry signed data in addition to the
actual finite-label Wick weight. -/
theorem gram_actual_cyclic_invariant_weight_root_count {k : ℕ} [NeZero k]
    (marks : GramMinimalConfiguration k → Finset (Fin k)) (hm : GramCyclicMarks marks)
    (w : GramMinimalConfiguration k → ℝ)
    (hw : ∀ (A : GramMinimalConfiguration k) (s : Fin k),w (gramMinimalRotate s A)=w A) :
    (∑ A : GramMinimalConfiguration k,(marks A).card*w A)=
      (k : ℝ)*∑ A : GramMinimalConfiguration k,
        if (0 : Fin k)∈marks A then w A else 0 := by
  have heach (s : Fin k) :
      (∑ A : GramMinimalConfiguration k,if s∈marks A then w A else 0)=
        ∑ A : GramMinimalConfiguration k,
          if (0 : Fin k)∈marks A then w A else 0 := by
    calc
      _=∑ A : GramMinimalConfiguration k,
          if (0 : Fin k)∈marks (gramMinimalRotate s A)
          then w (gramMinimalRotate s A) else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        rw [hw]
        simp only [←hm A s]
      _=_ := Equiv.sum_comp (gramMinimalRotate s)
        (fun A : GramMinimalConfiguration k => if (0 : Fin k)∈marks A then w A else 0)
  calc
    _=∑ A : GramMinimalConfiguration k,∑ s : Fin k,
        if s∈marks A then w A else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [←Finset.sum_filter]
      simp
    _=∑ s : Fin k,∑ A : GramMinimalConfiguration k,
        if s∈marks A then w A else 0 := Finset.sum_comm
    _=∑ _s : Fin k,∑ A : GramMinimalConfiguration k,
        if (0 : Fin k)∈marks A then w A else 0 :=
      Finset.sum_congr rfl (fun s _ => heach s)
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def GramCoreSourceCardSlice {k : ℕ} (q : ℕ) (p : GramWickPattern k) : Prop :=
  (gramIntrinsicCoreSourcePorts p).card=q

theorem gramCoreSourceCardSlice_cyclic {k : ℕ} (q : ℕ)
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    GramCoreSourceCardSlice q (p.cyclicReindex e) ↔ GramCoreSourceCardSlice q p := by
  unfold GramCoreSourceCardSlice
  rw [gramIntrinsicCoreSourcePorts_cyclic_card p W e he]

noncomputable def gramCoreCardSliceSourceMarks {k : ℕ} (q : ℕ)
    (A : GramMinimalConfiguration k) : Finset (Fin k) :=
  if GramCoreSourceCardSlice q A.1 then gramIntrinsicCoreSourcePorts A.1 else ∅

theorem gramCoreCardSliceSourceMarks_cyclic {k : ℕ} [NeZero k] (q : ℕ) :
    GramCyclicMarks (gramCoreCardSliceSourceMarks (k := k) q) := by
  intro A s
  have hP : GramCoreSourceCardSlice q (gramMinimalRotate s A).1 ↔
      GramCoreSourceCardSlice q A.1 := by
    change GramCoreSourceCardSlice q (A.1.cyclicReindex (finCycle s)) ↔ _
    exact gramCoreSourceCardSlice_cyclic q A.1 A.2.val (finCycle s) (finCycle_nextIndex s)
  by_cases h : GramCoreSourceCardSlice q A.1
  · simp only [gramCoreCardSliceSourceMarks,ite_eq_left h,ite_eq_left (hP.mpr h)]
    exact gramIntrinsicCoreSourcePorts_rotate A s
  · simp only [gramCoreCardSliceSourceMarks,ite_eq_right h,ite_eq_right (fun h' => h (hP.mp h')),
      Finset.notMem_empty]

/-- Every signed function of the actual generated deficit is preserved
by the literal cyclic reindexing of the original mate configuration. -/
theorem gramMinimalRotate_deficit_colorWeight {k : ℕ} (Φ : ℤ → ℝ)
    (A : GramMinimalConfiguration k) (s : Fin k) (d m : ℕ) :
    Φ (gramDimensionDeficit (gramMinimalRotate s A).1)*
        gramMinimalColorWeight (gramMinimalRotate s A) d m=
      Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m := by
  rw [gramMinimalRotate_colorWeight]
  change Φ (gramDimensionDeficit (A.1.cyclicReindex (finCycle s)))*_= _
  rw [gramDimensionDeficit_cyclicReindex]

end EllipsoidFitting.Graph.CompressedLiftGram

end
