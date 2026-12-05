import graph.multi.walk.clean.hit_index
import graph.multi.walk.clean.unit_equiv
import Mathlib.Order.Preorder.Finite
import graph.finite.strip
import graph.multi.walk.clean.open_writer_boundary

/-!
# Full signed family

This module collects the following parts, each in its own section:

- `intrinsic_writer_indices`
- `primary_ordinal_transport`
- `strip_system`: The actual intrinsic local unit bijections instantiate the complete finite-stream decoder. No history or commutation law is assumed.
- `stream_equiv`: Actual intrinsic raw states have a canonical complete finite-stream codec. This is the nonsingleton raw domain; original source eligibility and NoLeading restrictions require separate preservation pro
- `stream_metadata`: Every original source/target pair survives the actual whole stream codec. This also transports any predicate of those original pairs.
- `stream_lengths`: The actual stream codec preserves the full original copy-length profile. A same-copy unit contributes both incidences to that copy.
- `stream_profile`: Exact joint copy profiles of the actual intrinsic stream codec. A single stream contributes at both of its original endpoint copies; all copy-length restrictions are therefore imposed jointly.
- `stream_base`: The terminal of the computed stream codec is the actual original clean affine base. Thus its resource size is measured on the original word, rather than on an auxiliary contraction history.
- `stream_fixed_fiber`: Finite original length fibers and exact arbitrary signed-kernel reindexing through the actual coupled clean-stream codec. No Gaussian weight factorization or source eligibility is inferred from this r
- `state_signed_multiplicity`: Exact signed mass of the complete actual oriented-label fiber at one original copy profile and run count. All 2^N*N! labels are included.
- `full_signed_family`: Complete signed raw-family reindex on the true nonsingleton-row subdomain, retaining all run counts, all labels and the original joint copy profile. Actual source/collision kernels stay inside the sig
-/

/-! ## `intrinsic_writer_indices` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F → ℕ} {α : F → Attachment R I} {N : ℕ}

noncomputable def unitWritten (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) : RawCleanUnitState r α N :=
  ((unitEquiv i) (π,X)).val

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `strip_system` -/

section

/-! The actual intrinsic local unit bijections instantiate the complete
finite-stream decoder. No history or commutation law is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

private noncomputable def trueStateEquiv :
    {_X : RawCleanUnitState r α N // True}≃RawCleanUnitState r α N where
  toFun:=Subtype.val
  invFun:=fun X=>⟨X,trivial⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl

noncomputable def cleanStripSystem :
    FiniteStripSystem (RawCleanUnitState r α N) (Equiv.Perm (Fin 2)) N where
  units:=RawCleanUnitState.units
  allowed:=fun _ _=>True
  step:=fun i=>(Equiv.prodCongr (Equiv.refl _) trueStateEquiv).trans (unitEquiv i)
  units_step:=by
    intro i π X j
    exact unitEquiv_units i π X.val j
  allowed_step:=by
    intro i π X j
    rfl

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `stream_equiv` -/

section

/-! Actual intrinsic raw states have a canonical complete finite-stream
codec. This is the nonsingleton raw domain; original source eligibility
and NoLeading restrictions require separate preservation proofs. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
local notation "State" => RawCleanUnitState r α N

private noncomputable def cleanCodeProduct :
    (cleanStripSystem (r:=r) (α:=α) (N:=N)).Code≃
      ({X : State // ∀i,X.units i=0}×(Fin N→ List (Equiv.Perm (Fin 2)))) where
  toFun:=fun c=>(c.1,c.2.val)
  invFun:=fun x=>⟨x.1,x.2,by intro i h;exact False.elim (h trivial)⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl

noncomputable def cleanStreamEquiv : State≃
    ({X : State // ∀i,X.units i=0}×(Fin N→ List (Equiv.Perm (Fin 2)))):=
  (cleanStripSystem (r:=r) (α:=α) (N:=N)).encodeEquiv.trans cleanCodeProduct

theorem cleanStreamEquiv_units (X : State) (i : Fin N) :
    X.units i=((cleanStreamEquiv X).2 i).length:=
  (cleanStripSystem (r:=r) (α:=α) (N:=N)).encodeEquiv_units X i

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `stream_lengths` -/

section

/-! The actual stream codec preserves the full original copy-length
profile. A same-copy unit contributes both incidences to that copy. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem unitEquiv_length (i : Fin N) (π : Equiv.Perm (Fin 2))
    (X : RawCleanUnitState r α N) (b : I) :
    ((unitEquiv i) (π,X)).val.length b=X.length b+
      (if X.source i=b then 1 else 0)+(if X.target i=b then 1 else 0):=by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    change CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths X.length
      (distinctSource X i) (distinctTarget X i) (X.length (distinctSource X i)+1)
      (X.length (distinctTarget X i)+1) b=_
    have hs : distinctSource X i=X.source i:=X.last_source i
    have ht : distinctTarget X i=X.target i:=X.mate_target i
    rw [hs,ht]
    by_cases hb : b=X.source i <;> by_cases hc : b=X.target i
    all_goals simp_all [CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths,DistinctAt,eq_comm]
  · have hs : X.source i=X.target i:=not_not.mp h
    rw [unitEquiv_apply_same i π X hs]
    change CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length
      (openWriterCopy X i) (X.length (openWriterCopy X i)+2) b=_
    rw [openWriterCopy_source,←hs]
    by_cases hb : b=X.source i
    · subst b
      rw [CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_same]
      simp only [ite_true]
    · rw [CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_other _ _ _ _ hb]
      simp only [ite_eq_right (Ne.symm hb),Nat.add_zero]

theorem cleanStreamEquiv_length (X : RawCleanUnitState r α N) (b : I) :
    X.length b=(cleanStreamEquiv X).1.val.length b+
      ∑j,((if (cleanStreamEquiv X).1.val.source j=b then 1 else 0)+
        (if (cleanStreamEquiv X).1.val.target j=b then 1 else 0))*((cleanStreamEquiv X).2 j).length:=by
  let S:=cleanStripSystem (r:=r) (α:=α) (N:=N)
  apply (S.encodeEquiv_relation X).degree (fun X=>X.length b)
    (fun X j=>(if X.source j=b then 1 else 0)+(if X.target j=b then 1 else 0))
  · intro i π a
    exact (unitEquiv_length i π a.val b).trans (Nat.add_assoc _ _ _)
  · intro i π a j
    have hs : ((S.step i) (π,a)).val.source j=a.val.source j:=unitEquiv_source i π a.val j
    have ht : ((S.step i) (π,a)).val.target j=a.val.target j:=unitEquiv_target i π a.val j
    rw [hs,ht]

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `stream_profile` -/

section

/-! Exact joint copy profiles of the actual intrinsic stream codec.
A single stream contributes at both of its original endpoint copies;
all copy-length restrictions are therefore imposed jointly. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

abbrev CleanStreamCode (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ):=
  {X : RawCleanUnitState r α N // ∀i,X.units i=0}×(Fin N→ List (Equiv.Perm (Fin 2)))

noncomputable def cleanStreamProfile (c : CleanStreamCode r α N) (b : I) : ℕ:=
  c.1.val.length b+∑j,((if c.1.val.source j=b then 1 else 0)+
    (if c.1.val.target j=b then 1 else 0))*(c.2 j).length

theorem cleanStreamEquiv_profile (X : RawCleanUnitState r α N) :
    cleanStreamProfile (cleanStreamEquiv X)=X.length:=by
  funext b
  exact (cleanStreamEquiv_length X b).symm

/-- Any restriction on the entire actual copy profile transports through
    the proved codec, retaining the same stream at both endpoint copies. -/
noncomputable def cleanStreamEquiv_jointLengths (Q : (I→ℕ)→ Prop) :
    {X : RawCleanUnitState r α N // Q X.length}≃
      {c : CleanStreamCode r α N // Q (cleanStreamProfile c)}:=
  cleanStreamEquiv.subtypeEquiv (fun X=>by rw [cleanStreamEquiv_profile])

theorem cleanStreamEquiv_jointLengths_apply (Q : (I→ℕ)→ Prop)
    (X : {X : RawCleanUnitState r α N // Q X.length}) :
    (cleanStreamEquiv_jointLengths Q X).val=cleanStreamEquiv X.val:=rfl

/-- The original exact length fiber is one joint affine constraint. -/
noncomputable def cleanStreamEquiv_fixedLength (l : I→ℕ) :
    {X : RawCleanUnitState r α N // X.length=l}≃
      {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=
  cleanStreamEquiv_jointLengths (fun L=>L=l)

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `stream_base` -/

section

/-! The terminal of the computed stream codec is the actual original
clean affine base. Thus its resource size is measured on the original
word, rather than on an auxiliary contraction history. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteUniformAverage
variable {E V : Type*} [Fintype E] [Fintype V]

omit [Fintype V] in
theorem incidentMode_eq_full_sum (src tgt : E→ V) (base : V→ℕ)
    (v : V) (u : E→ℕ) :
    incidentMode src tgt base v (fun e=>u e)=
      base v+∑e,incidentMultiplicity src tgt v e*u e:=by
  unfold incidentMode
  congr 1
  rw [Finset.sum_coe_sort (incidentCoordinates src tgt v)
    (fun e : E=>incidentMultiplicity src tgt v e*u e)]
  unfold incidentCoordinates
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : src e=v <;> by_cases ht : tgt e=v <;>
    simp [incidentMultiplicity,hs,ht]

end EllipsoidFitting.Graph.FiniteUniformAverage

end

/-! ## `stream_fixed_fiber` -/

section

/-! Finite original length fibers and exact arbitrary signed-kernel
reindexing through the actual coupled clean-stream codec. No Gaussian
weight factorization or source eligibility is inferred from this reindex. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

noncomputable def fixedLengthDataEquiv (l : I→ℕ) :
    {X : RawCleanUnitState r α N // X.length=l}≃
      (ΣP : RawPairing r l,{_E : CleanRunLabels r α l P N // NoSingletonRows r α l P}) where
  toFun:=by
    rintro ⟨⟨k,P,E,hrows⟩,hk⟩
    cases hk
    exact ⟨P,E,hrows⟩
  invFun:=fun ⟨P,E,hrows⟩=>⟨⟨l,P,E,hrows⟩,rfl⟩
  left_inv:=by
    rintro ⟨⟨k,P,E,hrows⟩,hk⟩
    cases hk
    rfl
  right_inv:=by
    rintro ⟨P,E,hrows⟩
    rfl

instance fixedLengthState_finite (l : I→ℕ) :
    Finite {X : RawCleanUnitState r α N // X.length=l}:=
  Finite.of_injective (fixedLengthDataEquiv l) (fixedLengthDataEquiv l).injective

instance fixedLengthStreamCode_finite (l : I→ℕ) :
    Finite {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=
  Finite.of_injective (cleanStreamEquiv_fixedLength l).symm
    (cleanStreamEquiv_fixedLength l).symm.injective

noncomputable local instance (l : I→ℕ) :
    Fintype {X : RawCleanUnitState r α N // X.length=l}:=Fintype.ofFinite _
noncomputable local instance (l : I→ℕ) :
    Fintype {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=Fintype.ofFinite _

/-- All signed values are reindexed before taking any absolute value. -/
theorem sum_fixedLength_cleanStreams {A : Type*} [AddCommMonoid A]
    (l : I→ℕ) (f : {X : RawCleanUnitState r α N // X.length=l}→ A) :
    (∑X,f X)=∑c,f ((cleanStreamEquiv_fixedLength l).symm c):=by
  simpa only [Equiv.symm_apply_apply] using
    (cleanStreamEquiv_fixedLength l).sum_comp (fun c=>f ((cleanStreamEquiv_fixedLength l).symm c))

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `state_signed_multiplicity` -/

section

/-! Exact signed mass of the complete actual oriented-label fiber at
one original copy profile and run count. All 2^N*N! labels are included. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
noncomputable local instance (l : I→ℕ) : Fintype (RawPairing r l):=Fintype.ofFinite _
noncomputable local instance (l : I→ℕ) (P : RawPairing r l) :
    Fintype (CleanRunLabels r α l P N):=Fintype.ofFinite _
noncomputable local instance (l : I→ℕ) :
    Fintype {X : RawCleanUnitState r α N // X.length=l}:=Fintype.ofFinite _

noncomputable local instance (l : I→ℕ) :
    Fintype {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=Fintype.ofFinite _

noncomputable def fixedLengthRaw (l : I→ℕ)
    (X : {X : RawCleanUnitState r α N // X.length=l}) : RawPairing r l:=
  (fixedLengthDataEquiv l X).1

omit [Fintype F] in
private theorem cleanRowsLabel_card (l : I→ℕ) (P : RawPairing r l) :
    Nat.card {_E : CleanRunLabels r α l P N // NoSingletonRows r α l P}=
      if NoSingletonRows r α l P then Nat.card (CleanRunLabels r α l P N) else 0:=by
  by_cases h : NoSingletonRows r α l P
  · have e : {E : CleanRunLabels r α l P N // NoSingletonRows r α l P}≃
        CleanRunLabels r α l P N:=
      ⟨Subtype.val,fun E=>⟨E,h⟩,fun _=>rfl,fun _=>rfl⟩
    simpa only [h,ite_true] using Nat.card_congr e
  · let : IsEmpty {E : CleanRunLabels r α l P N // NoSingletonRows r α l P}:=
      ⟨fun E=>h E.property⟩
    simp only [h,ite_false,Nat.card_of_isEmpty]

theorem sum_fixedLengthRaw_labels (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑X : {X : RawCleanUnitState r α N // X.length=l},f (fixedLengthRaw l X))=
      ((2^N*N.factorial : ℕ) : ℝ)*∑P : RawPairing r l,
        if NoSingletonRows r α l P ∧cleanRunCount r α l P=N then f P else 0:=by
  have hsum : (∑X : {X : RawCleanUnitState r α N // X.length=l},f (fixedLengthRaw l X))=
      ∑P : RawPairing r l,∑E : {E : CleanRunLabels r α l P N // NoSingletonRows r α l P},f P:=by
    calc
      _=∑z : (ΣP : RawPairing r l,{E : CleanRunLabels r α l P N // NoSingletonRows r α l P}),f z.1:=by
        simpa only [fixedLengthRaw,Equiv.apply_symm_apply] using
          ((fixedLengthDataEquiv l).symm.sum_comp
            (fun X : {X : RawCleanUnitState r α N // X.length=l}=>f (fixedLengthRaw l X))).symm
      _=_:=Fintype.sum_sigma _
  rw [hsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
    cleanRowsLabel_card,cleanRunLabels_card_at]
  by_cases hr : NoSingletonRows r α l P <;>
    by_cases hN : N=cleanRunCount r α l P <;>
      simp [hr,hN,eq_comm]

/-- Exact complete signed stream mass on the original joint length fiber. -/
theorem sum_fixedLengthRaw_cleanStreams (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑c : {c : CleanStreamCode r α N // cleanStreamProfile c=l},
      f (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c)))=
      ((2^N*N.factorial : ℕ) : ℝ)*∑P : RawPairing r l,
        if NoSingletonRows r α l P ∧cleanRunCount r α l P=N then f P else 0:=
  (sum_fixedLength_cleanStreams l (fun X=>f (fixedLengthRaw l X))).symm.trans
    (sum_fixedLengthRaw_labels l f)

theorem normalized_sum_fixedLengthRaw_cleanStreams (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑c : {c : CleanStreamCode r α N // cleanStreamProfile c=l},
      f (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c)))/
      ((2^N*N.factorial : ℕ) : ℝ)=
      ∑P : RawPairing r l,if NoSingletonRows r α l P ∧cleanRunCount r α l P=N then f P else 0:=by
  have hf : (((2^N*N.factorial : ℕ) : ℝ))≠0:=by
    exact_mod_cast (Nat.mul_pos (pow_pos (by decide : 0<(2 : ℕ)) N) (Nat.factorial_pos N)).ne'
  rw [sum_fixedLengthRaw_cleanStreams]
  exact mul_div_cancel_left₀ _ hf

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `full_signed_family` -/

section

/-! Complete signed raw-family reindex on the true nonsingleton-row
subdomain, retaining all run counts, all labels and the original joint
copy profile. Actual source/collision kernels stay inside the signed sum. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I}
noncomputable local instance (l : I→ℕ) : Fintype (RawPairing r l):=Fintype.ofFinite _
noncomputable local instance (N : ℕ) (l : I→ℕ) :
    Fintype {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=Fintype.ofFinite _

theorem sum_raw_rows_eq_count_slices (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑P : RawPairing r l,if NoSingletonRows r α l P then f P else 0)=
      ∑n : Fin ((∑b,l b)+1),∑P : RawPairing r l,
        if NoSingletonRows r α l P ∧cleanRunCount r α l P=n.val then f P else 0:=by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P _
  have hb:=twice_cleanRunCount_le_original_length r α l P
  let n0 : Fin ((∑b,l b)+1):=⟨cleanRunCount r α l P,by omega⟩
  have hn (n : Fin ((∑b,l b)+1)) : cleanRunCount r α l P=n.val ↔n=n0:=by
    constructor
    · intro h
      exact Fin.ext h.symm
    · intro h
      subst n
      rfl
  simp_rw [hn]
  by_cases hr : NoSingletonRows r α l P <;> simp [hr]

/-- Every actual labeled stream family is summed before the complete
    original signed raw kernel is compared to an analytic bound. -/
theorem sum_raw_rows_eq_complete_cleanStreams (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑P : RawPairing r l,if NoSingletonRows r α l P then f P else 0)=
      ∑n : Fin ((∑b,l b)+1),
        (∑c : {c : CleanStreamCode r α n.val // cleanStreamProfile c=l},
          f (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c)))/
          ((2^n.val*n.val.factorial : ℕ) : ℝ):=by
  simp_rw [normalized_sum_fixedLengthRaw_cleanStreams]
  exact sum_raw_rows_eq_count_slices l f

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
