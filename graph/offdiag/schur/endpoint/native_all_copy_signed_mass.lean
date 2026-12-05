import graph.offdiag.schur.endpoint.native_all_copy_numeric_family
import graph.offdiag.schur.endpoint.protected
import graph.vertical.root.pair.native.leading_label_weights

/-!
# Native all copy signed mass

This module collects the following parts, each in its own section:

- `native_normalized_signed_family`: Actual original fixed-projector signed Gaussian normalization through complete native numerical fibers. No absolute value, independent old-label choice, or framed/bottom instantiation is used.
- `native_all_copy_signed_mass`: Actual centered fixed-projector family, parsed over all original copies before the protected singleton profile is applied. Previously parsed copies are transported by their literal intervals. The outp
-/

/-! ## `native_normalized_signed_family` -/

section

/-! Actual original fixed-projector signed Gaussian normalization
through complete native numerical fibers. No absolute value, independent
old-label choice, or framed/bottom instantiation is used. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval
  (IndependentLeadingGapArray IndependentLeadingGapLabels)
variable {j d m : ℕ}
section NativeMass
variable (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j))

private theorem native_sum_setLength_add (n t : ℕ) :
    (∑a,setLength l b (n+t) a)=(∑a,setLength l b n a)+t := by
  induction t with
  | zero=>simp
  | succ t ih=>
    rw [Nat.add_succ,singleton_sum_length_succ,ih]
    omega

theorem nativeWordNormalizer_add (n t : ℕ) :
    protectedWordNormalizer l b S (d:=d) (n+t)=
      protectedWordNormalizer l b S (d:=d) n*(d : ℝ)⁻¹^(2*t) := by
  unfold protectedWordNormalizer
  rw [native_sum_setLength_add]
  rw [show 2*((∑a,setLength l b n a)+t+j)=
    2*((∑a,setLength l b n a)+j)+2*t by omega,pow_add]
  ring

noncomputable local instance nativeMassWordFintype (n : ℕ) :
    Fintype (EndpointNumericWord (setLength l b n) S d m) := Fintype.ofFinite _
noncomputable local instance nativeMassGapLabelsFintype (g total : ℕ)
    (A : IndependentLeadingGapArray g total) :
    Fintype (IndependentLeadingGapLabels d m g total A) :=
  VerticalRootPairGramWick.FreeInterval.independentLeadingGapLabelsFintype d m g total A

end NativeMass
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `native_all_copy_signed_mass` -/

section

/-! Actual centered fixed-projector family, parsed over all
original copies before the protected singleton profile is applied.
Previously parsed copies are transported by their literal intervals.
The output is an exact signed coefficient identity, not an absolute bound. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval
  (IndependentLeadingGapArray IndependentLeadingGapLabels)
variable {j d m : ℕ}

abbrev NativePartialWord (S R : Finset (Fin j)) (L : Fin j→ℕ) :=
  {X : EndpointNumericWord L S d m //EverySchurEndpointGroupCrosses X.1 ∧
    ∀c∈R,NativeNoLeadingAt L X c}

noncomputable local instance nativePartialWordFintype (S R : Finset (Fin j)) (L : Fin j→ℕ) :
    Fintype (NativePartialWord (d:=d) (m:=m) S R L) := Fintype.ofFinite _
noncomputable local instance nativePartialGapLabelsFintype (g total : ℕ)
    (A : IndependentLeadingGapArray g total) :
    Fintype (IndependentLeadingGapLabels d m g total A) :=
  VerticalRootPairGramWick.FreeInterval.independentLeadingGapLabelsFintype d m g total A
noncomputable local instance nativePartialRawFintype (L : Fin j→ℕ) :
    Fintype (SchurEndpointRawPairing L) := Fintype.ofFinite _

noncomputable def nativePartialSignedMass (S R : Finset (Fin j)) (L : Fin j→ℕ) : ℝ :=
  ((-(d : ℝ)⁻¹)^(j-S.card)*(d : ℝ)⁻¹^(2*((∑b,L b)+j)))*
    (Nat.card (NativePartialWord (d:=d) (m:=m) S R L) : ℝ)

section Step
variable (l : Fin j→ℕ) (b : Fin j) (S R : Finset (Fin j)) (hb : b∉R)

abbrev NativePartialIndependentFamily (N : ℕ) :=
  Σq : Fin (N+1),ΣA : IndependentLeadingGapArray (q.val+1) (N-q.val),
    IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A ×
      NativePartialWord (d:=d) (m:=m) S (insert b R) (setLength l b q.val)

private noncomputable def nativePartialMetadataEquiv (N : ℕ) :
    NativePartialIndependentFamily l b S R (d:=d) (m:=m) N≃
      {X : ParsedNativeEndpointFamily l b S (d:=d) (m:=m) N //
        EverySchurEndpointGroupCrosses X.2.2.2.val.1 ∧
          ∀c∈R,NativeNoLeadingAt _ X.2.2.2.val c} where
  toFun X:=⟨⟨X.1,X.2.1,X.2.2.1,
    ⟨X.2.2.2.val,X.2.2.2.property.2 b (Finset.mem_insert_self _ _)⟩⟩,
      X.2.2.2.property.1,fun c hc=>X.2.2.2.property.2 c (Finset.mem_insert_of_mem hc)⟩
  invFun X:=⟨X.val.1,X.val.2.1,X.val.2.2.1,
    ⟨X.val.2.2.2.val,X.property.1,by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl|hc
      · exact X.val.2.2.2.property
      · exact X.property.2 c hc⟩⟩
  left_inv X:=by rcases X with ⟨q,A,G,⟨Y,hc,hn⟩⟩;rfl
  right_inv X:=by rcases X with ⟨⟨q,A,G,⟨Y,hn⟩⟩,hc,hR⟩;rfl

noncomputable def nativePartialIndependentWordEquiv (N : ℕ) :
    NativePartialIndependentFamily l b S R (d:=d) (m:=m) N≃
      NativePartialWord (d:=d) (m:=m) S R (setLength l b N) :=
  (nativePartialMetadataEquiv l b S R hb N).trans
    ((localNativeEndpointWordEquiv l b S N).subtypeEquiv (fun X=>by
      have hc := localNativeEndpointWordEquiv_crosses_iff l b S N X
      have hR : (∀c∈R,NativeNoLeadingAt _ (localNativeEndpointWordEquiv l b S N X) c) ↔
          (∀c∈R,NativeNoLeadingAt _ X.2.2.2.val c) := by
        constructor <;> intro h c hcR
        · have hcb : c≠b := by intro he;subst c;exact hb hcR
          exact (localNativeEndpointWordEquiv_other_noLeading_iff l b S N c hcb X).mp (h c hcR)
        · have hcb : c≠b := by intro he;subst c;exact hb hcR
          exact (localNativeEndpointWordEquiv_other_noLeading_iff l b S N c hcb X).mpr (h c hcR)
      exact (and_congr hc hR).symm))

include hb in
/-- Actual complete normalized numerical mass on the left. All original
properness and already-processed NoLeading selectors have been transported
by the actual numerical/interval inverses before any local labels are summed. -/
theorem nativePartialSignedMass_forest_step_at (N : ℕ) :
    nativePartialSignedMass (d:=d) (m:=m) S R (setLength l b N)=
      ∑q : Fin (N+1),nativePartialSignedMass (d:=d) (m:=m) S (insert b R)
        (setLength l b q.val)*
          PowerSeries.coeff (N-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)) := by
  have hc := Nat.card_congr (nativePartialIndependentWordEquiv l b S R hb (d:=d) (m:=m) N)
  unfold nativePartialSignedMass
  rw [←hc]
  simp only [NativePartialIndependentFamily,Nat.card_sigma,Nat.card_prod,Nat.cast_sum,Nat.cast_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hN := nativeRawForestLengthEq N q
  have hp : protectedWordNormalizer l b S (d:=d) N=
      protectedWordNormalizer l b S (d:=d) q.val*(d : ℝ)⁻¹^(2*(N-q.val)) :=
    (congrArg (protectedWordNormalizer l b S (d:=d)) hN).symm.trans
      (nativeWordNormalizer_add l b S q.val (N-q.val))
  change protectedWordNormalizer l b S (d:=d) N*
    (∑A : IndependentLeadingGapArray (q.val+1) (N-q.val),
      (Nat.card (IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A) : ℝ)*
        (Nat.card (NativePartialWord (d:=d) (m:=m) S (insert b R) (setLength l b q.val)) : ℝ))=_
  rw [Finset.mul_sum]
  calc
    _=(∑A : IndependentLeadingGapArray (q.val+1) (N-q.val),
      (Nat.card (IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A) : ℝ)*
        (d : ℝ)⁻¹^(2*(N-q.val)))*
          (protectedWordNormalizer l b S (d:=d) q.val*
            (Nat.card (NativePartialWord (d:=d) (m:=m) S (insert b R) (setLength l b q.val)) : ℝ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A _
      rw [hp]
      ring
    _=_ := by
      rw [VerticalRootPairGramWick.FreeInterval.independentLeadingGapLabels_normalized_sum]
      unfold protectedWordNormalizer
      ring
end Step

noncomputable def nativeActualForestTransform (T : PowerSeries ℝ) (b : Fin j)
    (f : (Fin j→ℕ)→ℝ) (L : Fin j→ℕ) : ℝ :=
  ∑q : Fin (L b+1),f (setLength L b q.val)*PowerSeries.coeff (L b-q.val) (T^(q.val+1))

noncomputable def nativeActualForestIterate (T : PowerSeries ℝ) :
    List (Fin j)→((Fin j→ℕ)→ℝ)→(Fin j→ℕ)→ℝ
  | [],f,L=>f L
  | b::bs,f,L=>nativeActualForestTransform T b (nativeActualForestIterate T bs f) L

theorem nativePartialSignedMass_forest_step (S R : Finset (Fin j))
    (L : Fin j→ℕ) (b : Fin j) (hb : b∉R) :
    nativePartialSignedMass (d:=d) (m:=m) S R L=
      nativeActualForestTransform (gramLocalTreeWeightSeries d m) b
        (nativePartialSignedMass (d:=d) (m:=m) S (insert b R)) L := by
  simpa only [SchurSourcePhysical.Stationary.setLength_restore,nativeActualForestTransform] using
    (nativePartialSignedMass_forest_step_at L b S R hb (d:=d) (m:=m) (L b))

/-- No source/profile cutoff loss: exact all-copy finite signed iteration. -/
theorem nativePartialSignedMass_forest_iterate (S R : Finset (Fin j))
    (bs : List (Fin j)) (hbs : bs.Nodup) (hR : ∀b∈bs,b∉R) (L : Fin j→ℕ) :
    nativePartialSignedMass (d:=d) (m:=m) S R L=
      nativeActualForestIterate (gramLocalTreeWeightSeries d m) bs
        (nativePartialSignedMass (d:=d) (m:=m) S (R∪bs.toFinset)) L := by
  induction bs generalizing R L with
  | nil=>simp only [List.toFinset_nil,Finset.union_empty,nativeActualForestIterate]
  | cons b bs ih=>
    have hn := List.nodup_cons.mp hbs
    have hb : b∉R := hR b List.mem_cons_self
    have ht : ∀c∈bs,c∉insert b R := by
      intro c hc hi
      rcases Finset.mem_insert.mp hi with he|hR'
      · subst c;exact hn.1 hc
      · exact hR c (List.mem_cons_of_mem _ hc) hR'
    have he : insert b R∪bs.toFinset=R∪(b::bs).toFinset := by
      ext c
      simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
      tauto
    rw [nativePartialSignedMass_forest_step S R L b hb]
    change nativeActualForestTransform _ b _ L=nativeActualForestTransform _ b _ L
    unfold nativeActualForestTransform
    apply Finset.sum_congr rfl
    intro q _
    rw [ih (insert b R) hn.2 ht (setLength L b q.val),he]

/-- The actual root-pair endpoint numerical family is kept centered
throughout. The terminal of this identity is globally NoLeading, which
is precisely the admissibility needed by the next protected strip codec. -/
theorem sum_centered_signedEndpointSectorKernel_eq_all_native_forests
    (S : Finset (Fin j)) (L : Fin j→ℕ) :
    (∑P : SchurEndpointRawPairing L,
      if EverySchurEndpointGroupCrosses P then signedEndpointSectorKernel P S d m else 0)=
      nativeActualForestIterate (gramLocalTreeWeightSeries d m) (List.ofFn id)
        (nativePartialSignedMass (d:=d) (m:=m) S Finset.univ) L := by
  have hs := sum_signedEndpointSectorKernel_eq_word_card (d:=d) (m:=m) L S
    (fun P : SchurEndpointRawPairing L=>EverySchurEndpointGroupCrosses P)
  have he : nativePartialSignedMass (d:=d) (m:=m) S ∅ L=
      ((-(d : ℝ)⁻¹)^(j-S.card)*(d : ℝ)⁻¹^(2*((∑b,L b)+j)))*
        (Nat.card {X : EndpointNumericWord L S d m //EverySchurEndpointGroupCrosses X.1} : ℝ) := by
    simp [nativePartialSignedMass,NativePartialWord]
  rw [←he] at hs
  rw [hs,nativePartialSignedMass_forest_iterate S ∅ (List.ofFn id)
    (List.nodup_ofFn_ofInjective Function.injective_id) (by simp)]
  have hall : (List.ofFn (id : Fin j→ Fin j)).toFinset=Finset.univ := by
    ext b
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact List.mem_ofFn.mpr ⟨b,rfl⟩
  rw [Finset.empty_union,hall]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end
