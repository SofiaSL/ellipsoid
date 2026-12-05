import graph.multi.walk.clean.marked
import graph.multi.walk.clean.full_signed_family
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Prod
import graph.multi.walk.clean.open_writer_boundary

/-!
# Marked skeleton run bound

This module collects the following parts, each in its own section:

- `marked_gap_lengths`: Literal independent gap lengths in the actual marked skeleton. A single gap coordinate is shared at both terminal strand endpoints; returning strands retain multiplicity two.
- `marked_skeleton_profile_box`: Complete finite profile-box reindexing of the actual orientation-free marked skeleton family. The original source and response boxes are joined before any absolute value or removal of a signed profile
- `marked_skeleton_run_bound`: Genuine run-index bounds and zero extension for the complete actual bounded-profile skeleton family. The original profile-dependent index range is changed only across fibers proved empty by the origin
-/

/-! ## `marked_gap_lengths` -/

section

/-! Literal independent gap lengths in the actual marked skeleton.
A single gap coordinate is shared at both terminal strand endpoints;
returning strands retain multiplicity two. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MarkedWordGaps

abbrev HitShape (h : ℕ) := {s : Shape // s.2.length=h}

private def hitShapeSplit (h : ℕ) : HitShape h ≃ ℕ × List.Vector ℕ h where
  toFun s := (s.val.1,⟨s.val.2,s.property⟩)
  invFun s := ⟨(s.1,s.2.val),s.2.property⟩
  left_inv := by rintro ⟨⟨a,ns⟩,hp⟩; rfl
  right_inv := by rintro ⟨a,⟨ns,hp⟩⟩; rfl

/-- Coordinate zero is the initial gap; successive coordinates are the
literal following gaps, including the sole initial gap when h=0. -/
noncomputable def hitShapeGapEquiv (h : ℕ) : HitShape h ≃ (Fin (h+1)→ℕ) :=
  (hitShapeSplit h).trans
    ((Equiv.prodCongr (Equiv.refl ℕ) (Equiv.vectorEquivFin ℕ h)).trans
      (Fin.consEquiv (fun _ : Fin (h+1)=>ℕ)))

theorem hitShapeGapEquiv_zero (h : ℕ) (s : HitShape h) :
    hitShapeGapEquiv h s 0=s.val.1 := rfl

theorem hitShapeGapEquiv_succ (h : ℕ) (s : HitShape h) (k : Fin h) :
    hitShapeGapEquiv h s k.succ=List.Vector.get (⟨s.val.2,s.property⟩ : List.Vector ℕ h) k := rfl

theorem hitShapeGapEquiv_symm_initial (h : ℕ) (u : Fin (h+1)→ℕ) :
    ((hitShapeGapEquiv h).symm u).val.1=u 0 := rfl

theorem hitShapeGapEquiv_symm_trailing (h : ℕ) (u : Fin (h+1)→ℕ) :
    ((hitShapeGapEquiv h).symm u).val.2=List.ofFn (fun k : Fin h=>u k.succ) :=
  List.Vector.toList_ofFn (fun k : Fin h=>u k.succ)

theorem hitShapeGapEquiv_symm_fresh_sum (h : ℕ) (u : Fin (h+1)→ℕ) :
    ((hitShapeGapEquiv h).symm u).val.1+
      ((hitShapeGapEquiv h).symm u).val.2.sum=∑k : Fin (h+1),u k := by
  rw [hitShapeGapEquiv_symm_initial,hitShapeGapEquiv_symm_trailing,
    List.sum_ofFn,Fin.sum_univ_succ]

theorem hitShapeGapEquiv_symm_letter_sum (h : ℕ) (u : Fin (h+1)→ℕ) :
    orientationLetterCount ((hitShapeGapEquiv h).symm u).val=
      h+∑k : Fin (h+1),u k := by
  rw [orientationLetterCount_eq,((hitShapeGapEquiv h).symm u).property,
    hitShapeGapEquiv_symm_fresh_sum]

end EllipsoidFitting.Graph.MarkedWordGaps
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite FiniteUniformAverage
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

abbrev MarkedGapCoordinate (h : Fin N→ℕ) := Σi : Fin N,Fin (h i+1)

abbrev FixedTerminalHitSkeleton (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) :=
  {s : MarkedGapSkeleton r α N // s.1=T ∧ markedSkeletonHitProfile s=h}

noncomputable def gapLengthSkeleton (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) : MarkedGapSkeleton r α N :=
  (T,fun i=>((MarkedWordGaps.hitShapeGapEquiv (h i)).symm (fun k=>u ⟨i,k⟩)).val)

omit [Fintype F] in
theorem gapLengthSkeleton_terminal (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) : (gapLengthSkeleton T h u).1=T := rfl

omit [Fintype F] in
theorem gapLengthSkeleton_hitProfile (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) : markedSkeletonHitProfile (gapLengthSkeleton T h u)=h := by
  funext i
  exact ((MarkedWordGaps.hitShapeGapEquiv (h i)).symm (fun k=>u ⟨i,k⟩)).property

/-- A complete fixed-terminal, fixed-hit-profile inverse for the actual
skeleton. The tuple carrier remembers its strand and actual gap ordinal. -/
noncomputable def fixedTerminalHitGapEquiv (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) :
    FixedTerminalHitSkeleton T h ≃ (MarkedGapCoordinate h→ℕ) where
  toFun s z := MarkedWordGaps.hitShapeGapEquiv (h z.1)
    ⟨s.val.2 z.1,congrFun s.property.2 z.1⟩ z.2
  invFun u := ⟨gapLengthSkeleton T h u,⟨rfl,gapLengthSkeleton_hitProfile T h u⟩⟩
  left_inv s := by
    apply Subtype.ext
    refine Prod.ext s.property.1.symm ?_
    funext i
    exact congrArg Subtype.val ((MarkedWordGaps.hitShapeGapEquiv (h i)).symm_apply_apply
      ⟨s.val.2 i,congrFun s.property.2 i⟩)
  right_inv u := by
    funext z
    exact congrFun ((MarkedWordGaps.hitShapeGapEquiv (h z.1)).apply_symm_apply
      (fun k=>u ⟨z.1,k⟩)) z.2

omit [Fintype F] in
theorem fixedTerminalHitGapEquiv_symm_val (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) :
    ((fixedTerminalHitGapEquiv T h).symm u).val=gapLengthSkeleton T h u := rfl

omit [Fintype F] in
theorem gapLengthSkeleton_freshCount (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) :
    markedSkeletonFreshCount (gapLengthSkeleton T h u)=∑z : MarkedGapCoordinate h,u z := by
  unfold markedSkeletonFreshCount
  calc
    _=∑i : Fin N,∑k : Fin (h i+1),u ⟨i,k⟩ := by
      apply Finset.sum_congr rfl
      intro i _
      exact MarkedWordGaps.hitShapeGapEquiv_symm_fresh_sum (h i) (fun k=>u ⟨i,k⟩)
    _=_:=(Fintype.sum_sigma _).symm

theorem markedGapCoordinate_card (h : Fin N→ℕ) :
    Fintype.card (MarkedGapCoordinate h)=N+∑i : Fin N,h i := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

noncomputable def markedGapSource (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (z : MarkedGapCoordinate h) : I := T.val.source z.1

noncomputable def markedGapTarget (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (z : MarkedGapCoordinate h) : I := T.val.target z.1

noncomputable def markedHitCopyBase (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) (b : I) : ℕ :=
  incidentMode T.val.source T.val.target T.val.length b (fun i=>h i.val)

omit [Fintype F] in
theorem markedHitCopyBase_eq_full_sum (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) (b : I) :
    markedHitCopyBase T h b=T.val.length b+
      ∑i : Fin N,incidentMultiplicity T.val.source T.val.target b i*h i :=
  incidentMode_eq_full_sum T.val.source T.val.target T.val.length b h

noncomputable def gapLengthProfile (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) (b : I) : ℕ :=
  incidentMode (markedGapSource T h) (markedGapTarget T h) (markedHitCopyBase T h) b
    (fun z=>u z.val)

omit [Fintype F] in
private theorem skeletonProfile_full_incidence (s : MarkedGapSkeleton r α N) (b : I) :
    markedGapSkeletonProfile s b=s.1.val.length b+
      ∑i : Fin N,incidentMultiplicity s.1.val.source s.1.val.target b i*
        MarkedWordGaps.orientationLetterCount (s.2 i) := by
  unfold markedGapSkeletonProfile
  apply congrArg (fun n : ℕ=>s.1.val.length b+n)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : s.1.val.source i=b <;> by_cases ht : s.1.val.target i=b <;>
    simp only [incidentMultiplicity,hs,ht,ite_true,ite_false]

omit [Fintype F] in
private theorem gapMultiplicity (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (b : I) (z : MarkedGapCoordinate h) :
    incidentMultiplicity (markedGapSource T h) (markedGapTarget T h) b z=
      incidentMultiplicity T.val.source T.val.target b z.1 := by
  unfold incidentMultiplicity markedGapSource markedGapTarget
  by_cases hs : T.val.source z.1=b <;> by_cases ht : T.val.target z.1=b <;>
    simp only [hs,ht,ite_true,ite_false]

omit [Fintype F] in
/-- The literal original copy profile is exactly the shared gap-index
incident mode. In particular a returning coordinate has multiplicity2. -/
theorem gapLengthSkeleton_profile (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) (b : I) :
    markedGapSkeletonProfile (gapLengthSkeleton T h u) b=gapLengthProfile T h u b := by
  have hshape (i : Fin N) :
      MarkedWordGaps.orientationLetterCount ((gapLengthSkeleton T h u).2 i)=
        h i+∑k : Fin (h i+1),u ⟨i,k⟩ :=
    MarkedWordGaps.hitShapeGapEquiv_symm_letter_sum (h i) (fun k=>u ⟨i,k⟩)
  have hsigma :
      (∑z : MarkedGapCoordinate h,
        incidentMultiplicity (markedGapSource T h) (markedGapTarget T h) b z*u z)=
      ∑i : Fin N,incidentMultiplicity T.val.source T.val.target b i*
        (∑k : Fin (h i+1),u ⟨i,k⟩) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [gapMultiplicity]
  rw [skeletonProfile_full_incidence]
  change T.val.length b+∑i : Fin N,incidentMultiplicity T.val.source T.val.target b i*
      MarkedWordGaps.orientationLetterCount ((gapLengthSkeleton T h u).2 i)=_
  simp_rw [hshape]
  rw [gapLengthProfile,incidentMode_eq_full_sum,hsigma,markedHitCopyBase_eq_full_sum]
  simp only [Nat.mul_add,Finset.sum_add_distrib]
  omega

omit [Fintype F] in
theorem gapLengthSkeleton_profile_fun (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) :
    markedGapSkeletonProfile (gapLengthSkeleton T h u)=gapLengthProfile T h u :=
  funext (gapLengthSkeleton_profile T h u)

private theorem coordinate_le_mode {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V) (base : V→ℕ) (u : E→ℕ) (b : V) (e : E)
    (he : src e=b ∨ tgt e=b) :
    u e ≤ incidentMode src tgt base b (fun z=>u z.val) := by
  let z : incidentCoordinates src tgt b := ⟨e,by simp [incidentCoordinates,he]⟩
  have hp : 1 ≤ incidentMultiplicity src tgt b e := incidentMultiplicity_pos src tgt b z
  have hm : u e ≤ incidentMultiplicity src tgt b e*u e := by
    simpa only [one_mul] using Nat.mul_le_mul_right (u e) hp
  have hs : incidentMultiplicity src tgt b e*u e ≤ 
      ∑e' : E,incidentMultiplicity src tgt b e'*u e' :=
    Finset.single_le_sum (f:=fun e' : E=>incidentMultiplicity src tgt b e'*u e')
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ e)
  rw [incidentMode_eq_full_sum]
  omega

omit [Fintype F] in
theorem gapLength_le_source_of_profile (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (L : I→ℕ) (u : MarkedGapCoordinate h→ℕ) (hu : gapLengthProfile T h u=L)
    (z : MarkedGapCoordinate h) : u z ≤ L (markedGapSource T h z) := by
  have hb:=congrFun hu (markedGapSource T h z)
  exact (coordinate_le_mode (markedGapSource T h) (markedGapTarget T h)
    (markedHitCopyBase T h) u _ z (Or.inl rfl)).trans_eq hb

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_skeleton_profile_box` -/

section

/-! Complete finite profile-box reindexing of the actual orientation-free
marked skeleton family. The original source and response boxes are joined
before any absolute value or removal of a signed profile selector. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

private def natLeFinEquiv (M : ℕ) : {n : ℕ // n≤ M} ≃ Fin (M+1) where
  toFun n := ⟨n.val,Nat.lt_succ_of_le n.property⟩
  invFun n := ⟨n.val,Nat.le_of_lt_succ n.isLt⟩
  left_inv _n := rfl
  right_inv _n := rfl

private def boundedProfileEquiv (M : ℕ) :
    {L : I→ℕ // ∀b,L b≤ M} ≃ (I→ Fin (M+1)) :=
  Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight (fun _=>natLeFinEquiv M))

abbrev BoundedMarkedGapSkeleton
    (r : F→ℕ) (α : F→ Attachment R I) (N M : ℕ) :=
  {s : MarkedGapSkeleton r α N // ∀b,markedGapSkeletonProfile s b≤ M}

/-- Every skeleton in the true bounded joint profile appears exactly
once in its original profile fiber, with its full terminal and hit data. -/
noncomputable def markedGapSkeletonProfileBoxEquiv (M : ℕ) :
    (ΣL : I→ Fin (M+1),
      {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=(fun b=>(L b).val)}) ≃
        BoundedMarkedGapSkeleton r α N M :=
  (Equiv.sigmaCongr (boundedProfileEquiv (I:=I) M) (fun _=>Equiv.refl _)).symm.trans
    (Equiv.sigmaSubtypeFiberEquivSubtype markedGapSkeletonProfile
      (p:=fun s=>∀b,markedGapSkeletonProfile s b≤ M)
      (q:=fun L=>∀b,L b≤ M) (fun _=>Iff.rfl))

omit [Fintype F] in
@[simp] theorem markedGapSkeletonProfileBoxEquiv_val (M : ℕ)
    (L : I→ Fin (M+1))
    (s : {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=(fun b=>(L b).val)}) :
    (markedGapSkeletonProfileBoxEquiv M ⟨L,s⟩).val=s.val := rfl

instance boundedMarkedGapSkeleton_finite (M : ℕ) :
    Finite (BoundedMarkedGapSkeleton r α N M) :=
  Finite.of_injective (markedGapSkeletonProfileBoxEquiv M).symm
    (markedGapSkeletonProfileBoxEquiv M).symm.injective

noncomputable local instance unique_multi_walk_marked_skeleton_box_1 (M : ℕ) :
    Fintype (BoundedMarkedGapSkeleton r α N M) := Fintype.ofFinite _
noncomputable local instance unique_multi_walk_marked_skeleton_box_2 (L : I→ℕ) :
    Fintype {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=L} := Fintype.ofFinite _

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_skeleton_run_bound` -/

section

/-! Genuine run-index bounds and zero extension for the complete actual
bounded-profile skeleton family. The original profile-dependent index
range is changed only across fibers proved empty by the original labels. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I}

noncomputable local instance unique_skeleton_run_bound_1 (N : ℕ) (L : I→ℕ) :
    Fintype {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=L} := Fintype.ofFinite _
noncomputable local instance unique_skeleton_run_bound_2 (N M : ℕ) :
    Fintype (BoundedMarkedGapSkeleton r α N M) := Fintype.ofFinite _

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
