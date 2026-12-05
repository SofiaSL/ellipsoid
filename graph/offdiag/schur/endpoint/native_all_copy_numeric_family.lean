import graph.offdiag.schur.endpoint.native
import graph.offdiag.schur.endpoint.singleton
import Mathlib.Data.List.FinRange

/-! Actual complete all-copy native numerical forest. This body
repackages independent local labels and the actual residual numerical
word, then iterates only over distinct original copies. No global
NoLeading field is supplied: it is proved from the local parser and the
literal other-copy interval transport. No source/injective label domain. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval
  (IndependentLeadingGapArray IndependentLeadingGapLabels)
variable {j d m : ℕ}

noncomputable local instance nativeAllCopyEndpointWordFintype
    (L : Fin j→ℕ) (S : Finset (Fin j)) :
    Fintype (EndpointNumericWord L S d m) := Fintype.ofFinite _

/-- The existing exact original per-walk predicate, without replacement. -/
def NativeNoLeadingAt {S : Finset (Fin j)} (L : Fin j→ℕ) (X : EndpointNumericWord L S d m) (b : Fin j) : Prop :=
  MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) L (multiWalkRawEquiv L X.1) b

section LocalRepack
variable (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j))

private noncomputable def nativeNoLeadingSigmaEquiv (q : ℕ) :
    (ΣP : {P : ProperRaw (EndpointInterior.retainedDegree l b)
      (retainedFactorCircle l b) (retainedProjector l b S) q //
        NoLeading (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
          (retainedProjector l b S) P.val P.property},
      NumericSectorLabels (EndpointInterior.rawChart l b q P.val.val) S d m) ≃
    {X : ProperNativeEndpointWord l b S (d:=d) (m:=m) q //
      NoLeading (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
        (retainedProjector l b S) X.1.val X.1.property} where
  toFun X:=⟨⟨X.1.val,X.2⟩,X.1.property⟩
  invFun X:=⟨⟨X.val.1,X.property⟩,X.val.2⟩
  left_inv X:=by rcases X with ⟨⟨P,h⟩,Y⟩;rfl
  right_inv X:=by rcases X with ⟨⟨P,Y⟩,h⟩;rfl

/-- Selected numerical labels give real properness, and the existing
intrinsic/reference iff gives exactly the native raw NoLeading field. -/
noncomputable def selectedNativeNoLeadingWordEquiv (q : ℕ) :
    (ΣP : {P : ProperRaw (EndpointInterior.retainedDegree l b)
      (retainedFactorCircle l b) (retainedProjector l b S) q //
        NoLeading (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
          (retainedProjector l b S) P.val P.property},
      NumericSectorLabels (EndpointInterior.rawChart l b q P.val.val) S d m) ≃
    {X : EndpointNumericWord (setLength l b q) S d m // NativeNoLeadingAt _ X b} :=
  (nativeNoLeadingSigmaEquiv l b S q).trans
    ((endpointNumericWordProperEquiv l b S q).symm.subtypeEquiv (fun X=>by
      change NoLeading (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
        (retainedProjector l b S) X.1.val X.1.property ↔
        MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b q)
          (multiWalkRawEquiv _ (EndpointInterior.rawChart l b q X.1.val)) b
      rw [EndpointInterior.multiWalk_rawChart]
      exact ((MultiWalkSource.OpenClean.noLeadingWalk_reference_iff
        (endpointSourceDegree j) l b q X.1.val).trans
          (StationaryGramSource.IntrinsicLeading.noLeading_iff
            (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
            (retainedProjector l b S) X.1.val X.1.property)).symm))

private theorem selectedNativeNoLeadingWordEquiv_val (q : ℕ)
    (W : ΣP : {P : ProperRaw (EndpointInterior.retainedDegree l b)
      (retainedFactorCircle l b) (retainedProjector l b S) q //
        NoLeading (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
          (retainedProjector l b S) P.val P.property},
      NumericSectorLabels (EndpointInterior.rawChart l b q P.val.val) S d m) :
    (selectedNativeNoLeadingWordEquiv l b S q W).val=
      (⟨EndpointInterior.rawChart l b q W.1.val.val,W.2⟩ :
        EndpointNumericWord (setLength l b q) S d m) := by
  rcases W with ⟨⟨⟨P,hp⟩,hn⟩,Y⟩
  change (⟨EndpointInterior.rawChart l b q P,
    (numericSectorLabelsChartEquiv l b q S P d m).symm
      ((numericSectorLabelsChartEquiv l b q S P d m) Y)⟩ :
        EndpointNumericWord (setLength l b q) S d m)=⟨EndpointInterior.rawChart l b q P,Y⟩
  exact congrArg
    (fun Z=> (⟨EndpointInterior.rawChart l b q P,Z⟩ :
      EndpointNumericWord (setLength l b q) S d m))
    ((numericSectorLabelsChartEquiv l b q S P d m).symm_apply_apply Y)

/-- The local forest metadata has no copy of the retained labels: its
only old word is the actual selected-NoLeading residual at the end. -/
abbrev ParsedNativeEndpointFamily (N : ℕ) :=
  Σq : Fin (N+1),ΣA : IndependentLeadingGapArray (q.val+1) (N-q.val),
    IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A ×
      {X : EndpointNumericWord (setLength l b q.val) S d m //NativeNoLeadingAt _ X b}

noncomputable def nativeLocalMetadataEquiv (N : ℕ) :
    FactoredNativeEndpointForestFamily l b S (d:=d) (m:=m) N ≃
      ParsedNativeEndpointFamily l b S (d:=d) (m:=m) N where
  toFun X:=⟨X.1.1,X.1.2.1,X.2.2,
    selectedNativeNoLeadingWordEquiv l b S X.1.1.val ⟨X.1.2.2,X.2.1⟩⟩
  invFun X:=
    let Y := (selectedNativeNoLeadingWordEquiv l b S X.1.val).symm X.2.2.2
    ⟨⟨X.1,X.2.1,Y.1⟩,Y.2,X.2.2.1⟩
  left_inv X:=by
    rcases X with ⟨⟨q,A,P⟩,Y,G⟩
    exact congrArg
      (fun Z=> (⟨⟨q,A,Z.1⟩,Z.2,G⟩ : FactoredNativeEndpointForestFamily l b S N))
      ((selectedNativeNoLeadingWordEquiv l b S q.val).symm_apply_apply ⟨P,Y⟩)
  right_inv X:=by
    rcases X with ⟨q,A,G,Y⟩
    exact congrArg
      (fun Z=> (⟨q,A,G,Z⟩ : ParsedNativeEndpointFamily l b S N))
      ((selectedNativeNoLeadingWordEquiv l b S q.val).apply_symm_apply Y)

theorem nativeLocalMetadataEquiv_residual (N : ℕ)
    (X : ParsedNativeEndpointFamily l b S (d:=d) (m:=m) N) :
    nativeForestResidualWord l b S N ((nativeLocalMetadataEquiv l b S N).symm X)=X.2.2.2.val := by
  rcases X with ⟨q,A,G,Y⟩
  let W := (selectedNativeNoLeadingWordEquiv l b S q.val).symm Y
  have hval := selectedNativeNoLeadingWordEquiv_val l b S q.val W
  have hY := congrArg Subtype.val
    ((selectedNativeNoLeadingWordEquiv l b S q.val).apply_symm_apply Y)
  change (⟨EndpointInterior.rawChart l b q.val W.1.val.val,W.2⟩ :
    EndpointNumericWord (setLength l b q.val) S d m)=Y.val
  exact hval.symm.trans hY

noncomputable def localNativeEndpointWordEquiv (N : ℕ) :
    ParsedNativeEndpointFamily l b S (d:=d) (m:=m) N≃
      EndpointNumericWord (setLength l b N) S d m :=
  (nativeLocalMetadataEquiv l b S N).symm.trans
    (factoredNativeEndpointForestWordEquiv l b S N)

theorem localNativeEndpointWordEquiv_other_noLeading_iff (N : ℕ) (c : Fin j) (hc : c≠b)
    (X : ParsedNativeEndpointFamily l b S (d:=d) (m:=m) N) :
    NativeNoLeadingAt _ (localNativeEndpointWordEquiv l b S N X) c ↔
      NativeNoLeadingAt _ X.2.2.2.val c := by
  have h := factoredNativeEndpointForest_other_noLeadingWalk_iff l b c hc S N
    ((nativeLocalMetadataEquiv l b S N).symm X)
  rw [nativeLocalMetadataEquiv_residual] at h
  exact h

theorem localNativeEndpointWordEquiv_crosses_iff (N : ℕ)
    (X : ParsedNativeEndpointFamily l b S (d:=d) (m:=m) N) :
    EverySchurEndpointGroupCrosses (localNativeEndpointWordEquiv l b S N X).1 ↔
      EverySchurEndpointGroupCrosses X.2.2.2.val.1 := by
  have h := factoredNativeEndpointForestWordEquiv_crosses_iff l b S N
    ((nativeLocalMetadataEquiv l b S N).symm X)
  rw [nativeLocalMetadataEquiv_residual] at h
  exact h
end LocalRepack

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
