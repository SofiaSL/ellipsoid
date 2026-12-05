import graph.offdiag.gram.source.gap_successor
import graph.offdiag.gram.closed.interval
import graph.offdiag.gram.intrinsic.segment_pivot_geometry
import graph.offdiag.gram.intrinsic.far_interval_edges
import graph.offdiag.gram.incidence_tree

/-!
# Interval phase geometry

This module collects the following parts, each in its own section:

- `interval_core_steps`: Actual core states along a source-avoiding original interval
- `interval_phases`: The actual B-prefix and S-suffix of an original source gap
- `interval_phase_geometry`: Literal vertices at the actual source-gap phase switch
-/

/-! ## `interval_core_steps` -/

section

/-! # Actual core states along a source-avoiding original interval

After the initial core source edge, the state at each original sample
position is its genuine core projection. Every interior source edge
collapses; a target edge either collapses or moves core block to core
sample. Thus the finite two-phase argument can use actual original
indices, rather than a supplied contour or erasure schedule.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramSourceIntervalCoreState {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (t : ℕ) :
    GramIntrinsicDamagedVertex p :=
  if t=0 then
    (gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p a))).val
  else
    (gramIntrinsicCoreRetraction p hk v0
      (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)))).val

theorem gramSourceIntervalCoreState_start {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k)
    (ha : a∈gramIntrinsicCoreSourcePorts p) :
    gramSourceIntervalCoreState p hk v0 a 0=.inr (gramIntrinsicDamagedBlockOfEdge p a) := by
  change (gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p a))).val=_
  exact gramIntrinsicCoreRetraction_of_core p hk v0 _
    ((mem_gramIntrinsicCoreSourcePorts p a).mp ha).2

theorem gramSourceIntervalCoreState_end {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L : ℕ) (hL : 0< L)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts p) :
    gramSourceIntervalCoreState p hk v0 a L=
      .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) := by
  rw [gramSourceIntervalCoreState,ite_eq_right (Nat.ne_of_gt hL)]
  exact gramIntrinsicCoreRetraction_of_core p hk v0 _
    ((mem_gramIntrinsicCoreSourcePorts p _).mp hend).1

theorem gramSourceIntervalCoreState_step {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L : ℕ)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (t : ℕ) (ht : t< L) :
    gramSourceIntervalCoreState p hk v0 a t=gramSourceIntervalCoreState p hk v0 a (t+1) ∨
      ∃(B : GramIntrinsicDamagedBlock p)(S : Quotient p.sample),
        gramSourceIntervalCoreState p hk v0 a t=.inr B ∧
          gramSourceIntervalCoreState p hk v0 a (t+1)=.inl S := by
  have hstate : gramSourceIntervalCoreState p hk v0 a t=
      (gramIntrinsicCoreRetraction p hk v0
        (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t)))).val := by
    by_cases hz : t=0
    · subst t
      change (gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p a))).val=
        (gramIntrinsicCoreRetraction p hk v0
          (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a 0)))).val
      rw [gramChronologicalEdgeAt_zero]
    · rw [gramSourceIntervalCoreState,ite_eq_right hz]
      exact congrArg Subtype.val
        (gramIntrinsicCoreRetraction_source_eq_of_not_source p hk v0
          (gramChronologicalEdgeAt hk a t) (havoid t (Nat.pos_of_ne_zero hz) ht))
  have hnext : gramSourceIntervalCoreState p hk v0 a (t+1)=
      (gramIntrinsicCoreRetraction p hk v0
        (.inl (Quotient.mk p.sample (nextIndex (gramChronologicalEdgeAt hk a t))))).val := by
    rw [gramSourceIntervalCoreState,ite_eq_right (by omega : t+1≠0),
      ←gramChronologicalEdgeAt_next hk a t]
  rcases gramIntrinsicCoreRetraction_target_step p hk v0 (gramChronologicalEdgeAt hk a t)
    with heq|⟨hB,hS⟩
  · exact Or.inl (hstate.trans (heq.trans hnext.symm))
  · exact Or.inr ⟨_,_,hstate.trans hB,hnext.trans hS⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `interval_phases` -/

section

/-! # The actual B-prefix and S-suffix of an original source gap

All transition premises are discharged by the true core retraction on
original trace positions. The source-gap wrapper derives endpoint and
interior avoidance from the complete actual source image, rather than
assuming a phase or an erasure-order description.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem exists_unique_gramSourceIntervalCorePhaseCut {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (v0 : GramIntrinsicCoreVertex p)
    (a : Fin k) (L : ℕ) (hL : 0< L)
    (ha : a∈gramIntrinsicCoreSourcePorts p)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts p)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p) :
    ∃! β : ℕ,GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β :=
  exists_unique_gramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
    (gramIntrinsicDamagedBlockOfEdge p a)
    (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L))
    (gramSourceIntervalCoreState_start p hk v0 a ha)
    (gramSourceIntervalCoreState_end p hk v0 a L hL hend)
    (gramSourceIntervalCoreState_step p hk v0 a L havoid)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `interval_phase_geometry` -/

section

/-! # Literal vertices at the actual source-gap phase switch

The projected B/S phase determines actual original core endpoints at its
switch. Before that switch the interior samples are offcore; after it the
original blocks are offcore. These are consequences of the true core
retraction, rather than assumptions on an erasure history.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramSourceIntervalCoreState_at_sample {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (t : ℕ) (ht : 0< t) :
    gramSourceIntervalCoreState p hk v0 a t=
      (gramIntrinsicCoreRetraction p hk v0
        (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)))).val := by
  simp only [gramSourceIntervalCoreState,ite_eq_right (by omega : t≠0)]

theorem gramSourceIntervalCoreState_at_block {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L : ℕ)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (t : ℕ) (ht : t< L) :
    gramSourceIntervalCoreState p hk v0 a t=
      (gramIntrinsicCoreRetraction p hk v0
        (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t)))).val := by
  by_cases hz : t=0
  · subst t
    change (gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p a))).val=_
    rw [gramChronologicalEdgeAt_zero]
  · exact (gramSourceIntervalCoreState_at_sample p hk v0 a t (Nat.pos_of_ne_zero hz)).trans
      (congrArg Subtype.val (gramIntrinsicCoreRetraction_source_eq_of_not_source p hk v0
        (gramChronologicalEdgeAt hk a t) (havoid t (Nat.pos_of_ne_zero hz) ht)))

theorem gramSourceIntervalCorePhaseCut_switch {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L β : ℕ)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β) :
    GramIntrinsicBridgeCore p
        (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (β-1)))) ∧
      GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a β))) ∧
      gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (β-1))=
        gramIntrinsicDamagedBlockOfEdge p a ∧
      p.sample.r (gramChronologicalEdgeAt hk a β) (gramChronologicalEdgeAt hk a L) := by
  have hβpos := hcut.1
  have hβL := hcut.2.1
  let e := gramChronologicalEdgeAt hk a (β-1)
  have hnext : nextIndex e=gramChronologicalEdgeAt hk a β := by
    dsimp only [e]
    rw [gramChronologicalEdgeAt_next]
    congr 1
    omega
  have hpre := hcut.2.2.1 (β-1) (by omega)
  have hsuf := hcut.2.2.2 β le_rfl hcut.2.1
  have hB : (gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p e))).val=
      .inr (gramIntrinsicDamagedBlockOfEdge p a) :=
    (gramSourceIntervalCoreState_at_block p hk v0 a L havoid (β-1) (by omega)).symm.trans hpre
  have hS : (gramIntrinsicCoreRetraction p hk v0
      (.inl (Quotient.mk p.sample (nextIndex e)))).val=
      .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) := by
    rw [hnext]
    exact (gramSourceIntervalCoreState_at_sample p hk v0 a β hcut.1).symm.trans hsuf
  have hboth : GramIntrinsicBridgeCore p (.inr (gramIntrinsicDamagedBlockOfEdge p e)) ∧
      GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample (nextIndex e))) := by
    by_contra hn
    have hf : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample (nextIndex e)))
        (.inr (gramIntrinsicDamagedBlockOfEdge p e)) :=
      (mem_gramActiveSamples p _ _).mpr
        (gramSampleDegree_target_pos p _ e (gramIntrinsicDamagedBlockOfEdge_mem p e))
    have he := congrArg Subtype.val
      (gramIntrinsicCoreRetraction_eq_of_not_both_core p hk v0 _ _ hf.symm hn)
    have hbad := hB.symm.trans (he.trans hS)
    cases hbad
  have hBe := gramIntrinsicCoreRetraction_of_core p hk v0 _ hboth.1
  have hSe := gramIntrinsicCoreRetraction_of_core p hk v0 _ hboth.2
  have hblock := Sum.inr.inj (hBe.symm.trans hB)
  have hsample := Sum.inl.inj (hSe.symm.trans hS)
  rw [hnext] at hsample
  refine ⟨hboth.1,?_,hblock,Quotient.exact hsample⟩
  rw [←hnext]
  exact hboth.2

theorem gramSourceIntervalCorePhaseCut_prefix_sample_offcore {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (v0 : GramIntrinsicCoreVertex p)
    (a : Fin k) (L β : ℕ)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β)
    (t : ℕ) (ht0 : 0< t) (htβ : t<β) :
    ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t))) := by
  intro hc
  have he := (gramSourceIntervalCoreState_at_sample p hk v0 a t ht0).symm.trans
    (hcut.2.2.1 t htβ)
  rw [gramIntrinsicCoreRetraction_of_core p hk v0 _ hc] at he
  cases he

theorem gramSourceIntervalCorePhaseCut_suffix_block_offcore {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (v0 : GramIntrinsicCoreVertex p)
    (a : Fin k) (L β : ℕ)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β)
    (t : ℕ) (hβt : β≤ t) (htL : t< L) :
    ¬GramIntrinsicBridgeCore p
      (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t))) := by
  intro hc
  have he := (gramSourceIntervalCoreState_at_block p hk v0 a L havoid t htL).symm.trans
    (hcut.2.2.2 t hβt (Nat.le_of_lt htL))
  rw [gramIntrinsicCoreRetraction_of_core p hk v0 _ hc] at he
  cases he

end EllipsoidFitting.Graph.CompressedLiftGram

end
