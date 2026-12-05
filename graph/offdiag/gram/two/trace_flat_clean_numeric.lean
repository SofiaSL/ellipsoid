import graph.offdiag.gram.two.trace_flat_open_clean_labels
import graph.offdiag.gram.two.trace_flat_physical_matchings
import graph.multi.walk.clean.full_signed_family
import graph.finite.strip

/-!
# Trace flat clean numeric

This module collects the following parts, each in its own section:

- `trace_flat_clean_numeric_state`
- `trace_flat_clean_numeric_stream`
-/

/-! ## `trace_flat_clean_numeric_state` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
open SchurSourcePhysical.Stationary (setLength)
open SchurSourcePhysical.TwoWalk (setLengths)
variable {N d m : ℕ}
abbrev State (N : ℕ) := RawCleanUnitState sourceDegree sourceAttachment N
abbrev Numeric (X : State N) (d m : ℕ) := ProperNumericLabels X.length X.raw d m
abbrev Fresh (d m : ℕ) := Fin m × (Fin 2 ↪ Fin d)
noncomputable def Held (X : State N) (a a' : SourceFactor) : Prop :=
  X.raw.val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots X.length) = ⟨.inl a',⟨0,by change 0<1;omega⟩⟩
noncomputable def A (X : State N) : ℕ :=
  MultiWalkSource.twoTraceCrossingCount Prod.fst X.length X.raw

private noncomputable def numericRawEqEquiv {l : Fin 2  →  ℕ}
    {P Q : NativeRaw l} (h : P = Q) :
    ProperNumericLabels l P d m ≃ ProperNumericLabels l Q d m := by
  cases h
  exact Equiv.refl _
private noncomputable def numericLengthCastEquiv {l k : Fin 2  →  ℕ}
    (h : l = k) (P : NativeRaw l) :
    ProperNumericLabels k (rawLengthCast sourceDegree h P) d m ≃
      ProperNumericLabels l P d m := by
  cases h
  exact Equiv.refl _
private theorem held_lengthCast {l k : Fin 2  →  ℕ} (h : l = k)
    (P : NativeRaw l) (a a' : SourceFactor) :
    (rawLengthCast sourceDegree h P).val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots k) = ⟨.inl a',⟨0,by change 0<1;omega⟩⟩  ↔ 
      P.val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots l) = ⟨.inl a',⟨0,by change 0<1;omega⟩⟩ := by
  cases h
  rfl
private theorem noLeading_lengthCast {l k : Fin 2  →  ℕ} (h : l = k)
    (P : NativeRaw l) :
    AllNoLeading sourceDegree k (rawLengthCast sourceDegree h P)  ↔ 
      AllNoLeading sourceDegree l P := by
  cases h
  rfl
private theorem count_lengthCast {l k : Fin 2  →  ℕ} (h : l = k) (P : NativeRaw l) :
    MultiWalkSource.twoTraceCrossingCount Prod.fst k (rawLengthCast sourceDegree h P) =
      MultiWalkSource.twoTraceCrossingCount Prod.fst l P := by
  cases h
  rfl
private noncomputable def numericStateEqEquiv {X Y : State N} (h : X = Y) :
    Numeric X d m ≃ Numeric Y d m := by
  cases h
  exact Equiv.refl _

section ActualOpen
variable (X : State N) (i : Fin N) (hs : X.source i = X.target i)
local notation "b" => openWriterCopy X i
local notation "n" => X.length b
local notation "B" => cleanActiveOpenWriterBoundary sourceDegree sourceAttachment
  X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "P" => cleanActiveOpenWriterRaw sourceDegree sourceAttachment X.length X.raw X.labels i
local notation "hp" => cleanActiveOpenWriter_crossing sourceDegree sourceAttachment
  X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "anchor" => cleanActiveOpenWriterNormalizedAnchor sourceDegree sourceAttachment
  X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "ha" => cleanActiveOpenWriterNormalizedAnchor_selected sourceDegree sourceAttachment
  X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "hr" => cleanActiveOpenWriter_rows sourceDegree sourceAttachment
  X.length X.raw X.labels i X.rows

private theorem open_base_raw :
    FlatTwoPath.OpenClean.rawChart X.length b n P =
      rawLengthCast sourceDegree (setLength_current X.length b) X.raw :=
  (cleanActiveOpenWriterRaw_eq sourceDegree sourceAttachment X.length X.raw X.labels i).symm

private theorem open_written_raw (π : Equiv.Perm (Fin 2)) :
    (writeOpen X i hs π).raw = FlatTwoPath.OpenClean.insertedRaw X.length b B π P := by
  let E0 := MultiWalkSource.OpenClean.rawPairingEquiv sourceDegree X.length b n
  let E1 := MultiWalkSource.OpenClean.rawPairingEquiv sourceDegree X.length b (n+2)
  change E1 (StationaryGramSource.OpenClean.cleanRawInsert
    (FlatTwoPath.OpenClean.retainedDegree X.length b) (B).layout (B).side π
    (E0.symm (E0 P))) = E1 (StationaryGramSource.OpenClean.cleanRawInsert
      (FlatTwoPath.OpenClean.retainedDegree X.length b) (B).layout (B).side π P)
  exact congrArg (fun Q => E1 (StationaryGramSource.OpenClean.cleanRawInsert
    (FlatTwoPath.OpenClean.retainedDegree X.length b) (B).layout (B).side π Q))
    (E0.symm_apply_apply P)

private noncomputable def open_base_numericEquiv :
    ProperNumericLabels (setLength X.length b n)
      (FlatTwoPath.OpenClean.rawChart X.length b n P) d m ≃ Numeric X d m :=
  (numericRawEqEquiv (open_base_raw X i)).trans
    (numericLengthCastEquiv (setLength_current X.length b) X.raw)

noncomputable def writeOpen_numericProductEquiv (π : Equiv.Perm (Fin 2)) :
    Numeric (writeOpen X i hs π) d m ≃ Numeric X d m × Fresh d m :=
  (numericRawEqEquiv (open_written_raw X i hs π)).trans
    ((FlatTwoPath.OpenClean.cleanNumericLabelProductEquiv X.length b B π P hp).trans
      (Equiv.prodCongr (open_base_numericEquiv X i) (Equiv.refl _)))

theorem writeOpen_held_iff (π : Equiv.Perm (Fin 2)) (a a' : SourceFactor) :
    Held (writeOpen X i hs π) a a'  ↔  Held X a a' := by
  change (writeOpen X i hs π).raw.val _ = _  ↔  _
  rw [open_written_raw]
  apply (FlatTwoPath.OpenClean.insertedRaw_source_mate_iff X.length b B π P a a').trans
  have heq := congrArg (fun Q : NativeRaw (setLength X.length b n) =>
    Q.val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (setLength X.length b n)) =
      ⟨.inl a',⟨0,by change 0<1;omega⟩⟩) (open_base_raw X i)
  exact (Iff.of_eq heq).trans (held_lengthCast (setLength_current X.length b) X.raw a a')

theorem writeOpen_allNoLeading_iff_of_numeric (π : Equiv.Perm (Fin 2))
    (Y : Numeric (writeOpen X i hs π) d m) :
    AllNoLeading sourceDegree (writeOpen X i hs π).length (writeOpen X i hs π).raw  ↔ 
      AllNoLeading sourceDegree X.length X.raw := by
  let Y0 := numericRawEqEquiv (open_written_raw X i hs π) Y
  let X0 := (FlatTwoPath.OpenClean.cleanNumericLabelProductEquiv X.length b B π P hp Y0).1
  have h := FlatTwoPath.OpenClean.clean_allNoLeading_iff X.length b B π P hp
    hr (anchor 0) (ha 0) X0 Y0
  have hu := (congrArg (AllNoLeading sourceDegree (setLength X.length b (n+2)))
    (open_written_raw X i hs π)).to_iff
  have hl := (congrArg (AllNoLeading sourceDegree (setLength X.length b n))
    (open_base_raw X i)).to_iff
  exact hu.trans (h.trans (hl.trans
    (noLeading_lengthCast (setLength_current X.length b) X.raw)))

theorem writeOpen_A (π : Equiv.Perm (Fin 2)) : A (writeOpen X i hs π) = A X := by
  change MultiWalkSource.twoTraceCrossingCount Prod.fst
      (setLength X.length b (n+2)) (writeOpen X i hs π).raw = A X
  have hu := congrArg (fun Q : NativeRaw (setLength X.length b (n+2)) =>
    MultiWalkSource.twoTraceCrossingCount Prod.fst (setLength X.length b (n+2)) Q)
      (open_written_raw X i hs π)
  have hl := congrArg (fun Q : NativeRaw (setLength X.length b n) =>
    MultiWalkSource.twoTraceCrossingCount Prod.fst (setLength X.length b n) Q)
      (open_base_raw X i)
  exact hu.trans ((FlatTwoPath.OpenClean.insertedRaw_originalCrossingCount
    X.length b B π P).trans
      (hl.trans (count_lengthCast (setLength_current X.length b) X.raw)))
end ActualOpen

section ActualDistinct
variable (X : State N) (i : Fin N) (hne : X.DistinctAt i)
local notation "b" => distinctSource X i
local notation "c" => distinctTarget X i
local notation "hbc" => distinctCopies_ne X i hne
local notation "n" => X.length b
local notation "k" => X.length c
local notation "e" => distinctSourceEdge X i
local notation "f" => distinctTargetEdge X i
local notation "side" => distinctBaseSide X i hne
local notation "P" => distinctStationaryRaw X i hne
local notation "hp" => distinctBase_crossMates X i hne

private theorem distinct_base_raw :
    DistinctSelected.rawChart X.length b c hbc n k P =
      rawLengthCast sourceDegree (distinctBaseLength_eq X i).symm X.raw :=
  distinctBaseRaw_eq X i hne

private theorem distinct_written_raw (π : Equiv.Perm (Fin 2)) :
    (distinctWrite X i hne π).raw =
      DistinctSelected.insertedRaw X.length b c hbc e f side π P := by
  let E0 := MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree X.length b c hbc n k
  let E1 := MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree X.length b c hbc (n+1) (k+1)
  change E1 (StationaryTwoWalkSource.rawInsert (DistinctSelected.retainedDegree X.length b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (E0.symm (E0 P))) =
      E1 (StationaryTwoWalkSource.rawInsert (DistinctSelected.retainedDegree X.length b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)
  exact congrArg (fun Q => E1 (StationaryTwoWalkSource.rawInsert
    (DistinctSelected.retainedDegree X.length b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π Q)) (E0.symm_apply_apply P)

private noncomputable def distinct_base_numericEquiv :
    ProperNumericLabels (setLengths X.length b c n k)
      (DistinctSelected.rawChart X.length b c hbc n k P) d m ≃ Numeric X d m :=
  (numericRawEqEquiv (distinct_base_raw X i hne)).trans
    (numericLengthCastEquiv (distinctBaseLength_eq X i).symm X.raw)

noncomputable def distinctWrite_numericProductEquiv (π : Equiv.Perm (Fin 2)) :
    Numeric (distinctWrite X i hne π) d m ≃ Numeric X d m × Fresh d m :=
  (numericRawEqEquiv (distinct_written_raw X i hne π)).trans
    ((DistinctSelected.cleanNumericLabelProductEquiv X.length b c hbc e f side π P hp).trans
      (Equiv.prodCongr (distinct_base_numericEquiv X i hne) (Equiv.refl _)))

theorem distinctWrite_held_iff (π : Equiv.Perm (Fin 2)) (a a' : SourceFactor) :
    Held (distinctWrite X i hne π) a a'  ↔  Held X a a' := by
  change (distinctWrite X i hne π).raw.val _ = _  ↔  _
  rw [distinct_written_raw]
  apply (DistinctSelected.insertedRaw_source_mate_iff X.length b c hbc e f side π P a a').trans
  rw [distinct_base_raw]
  exact held_lengthCast (distinctBaseLength_eq X i).symm X.raw a a'

theorem distinctWrite_allNoLeading_iff (π : Equiv.Perm (Fin 2)) :
    AllNoLeading sourceDegree (distinctWrite X i hne π).length (distinctWrite X i hne π).raw  ↔ 
      AllNoLeading sourceDegree X.length X.raw := by
  have h := DistinctSelected.clean_allNoLeading_iff X.length b c hbc e f side π P hp
  have hu := (congrArg (AllNoLeading sourceDegree (setLengths X.length b c (n+1) (k+1)))
    (distinct_written_raw X i hne π)).to_iff
  have hl := (congrArg (AllNoLeading sourceDegree (setLengths X.length b c n k))
    (distinct_base_raw X i hne)).to_iff
  exact hu.trans (h.trans (hl.trans
    (noLeading_lengthCast (distinctBaseLength_eq X i).symm X.raw)))

theorem distinctWrite_A (π : Equiv.Perm (Fin 2)) :
    A (distinctWrite X i hne π) = A X + 4 := by
  change MultiWalkSource.twoTraceCrossingCount Prod.fst
      (setLengths X.length b c (n+1) (k+1)) (distinctWrite X i hne π).raw = A X + 4
  have hu := congrArg (fun Q : NativeRaw (setLengths X.length b c (n+1) (k+1)) =>
    MultiWalkSource.twoTraceCrossingCount Prod.fst (setLengths X.length b c (n+1) (k+1)) Q)
      (distinct_written_raw X i hne π)
  have hl := congrArg (fun Q : NativeRaw (setLengths X.length b c n k) =>
    MultiWalkSource.twoTraceCrossingCount Prod.fst (setLengths X.length b c n k) Q)
      (distinct_base_raw X i hne)
  exact hu.trans ((DistinctSelected.insertedRaw_originalCrossingCount
    X.length b c hbc e f side π P).trans
      (congrArg (fun x => x+4)
        (hl.trans (count_lengthCast (distinctBaseLength_eq X i).symm X.raw))))
end ActualDistinct

section ActualUnit
variable (X : State N) (i : Fin N) (π : Equiv.Perm (Fin 2))
noncomputable def unitEquiv_numericProductEquiv :
    Numeric (unitWritten X i π) d m ≃ Numeric X d m × Fresh d m := by
  by_cases h : X.DistinctAt i
  · exact (numericStateEqEquiv (unitEquiv_apply_distinct i π X h)).trans
      (distinctWrite_numericProductEquiv X i h π)
  · have hs : X.source i = X.target i := not_not.mp h
    exact (numericStateEqEquiv (unitEquiv_apply_same i π X hs)).trans
      (writeOpen_numericProductEquiv X i hs π)

theorem unitEquiv_held_iff (a a' : SourceFactor) :
    Held (unitWritten X i π) a a'  ↔  Held X a a' := by
  by_cases h : X.DistinctAt i
  · change Held ((unitEquiv i) (π,X)).val a a'  ↔  _
    rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_held_iff X i h π a a'
  · have hs : X.source i = X.target i := not_not.mp h
    change Held ((unitEquiv i) (π,X)).val a a'  ↔  _
    rw [unitEquiv_apply_same i π X hs]
    exact writeOpen_held_iff X i hs π a a'

theorem unitEquiv_allNoLeading_iff_of_numeric (Y : Numeric (unitWritten X i π) d m) :
    AllNoLeading sourceDegree (unitWritten X i π).length (unitWritten X i π).raw  ↔ 
      AllNoLeading sourceDegree X.length X.raw := by
  by_cases h : X.DistinctAt i
  · change AllNoLeading sourceDegree ((unitEquiv i) (π,X)).val.length
      ((unitEquiv i) (π,X)).val.raw  ↔  _
    rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_allNoLeading_iff X i h π
  · have hs : X.source i = X.target i := not_not.mp h
    have Y0 : Numeric (writeOpen X i hs π) d m :=
      numericStateEqEquiv (unitEquiv_apply_same i π X hs) Y
    change AllNoLeading sourceDegree ((unitEquiv i) (π,X)).val.length
      ((unitEquiv i) (π,X)).val.raw  ↔  _
    rw [unitEquiv_apply_same i π X hs]
    exact writeOpen_allNoLeading_iff_of_numeric X i hs π Y0

theorem unitEquiv_A :
    A (unitWritten X i π) = A X + if X.source i  ≠  X.target i then 4 else 0 := by
  by_cases h : X.DistinctAt i
  · have hw : unitWritten X i π = distinctWrite X i h π :=
      unitEquiv_apply_distinct i π X h
    calc
      _ = A (distinctWrite X i h π) := congrArg A hw
      _ = A X + 4 := distinctWrite_A X i h π
      _ = _ := by
        have hn : X.source i ≠ X.target i := h
        rw [ite_eq_left hn]
  · have hs : X.source i = X.target i := not_not.mp h
    have hw : unitWritten X i π = writeOpen X i hs π :=
      unitEquiv_apply_same i π X hs
    calc
      _ = A (writeOpen X i hs π) := congrArg A hw
      _ = A X := writeOpen_A X i hs π
      _ = _ := by
        rw [ite_eq_right (show ¬ X.source i ≠ X.target i from fun hn => hn hs),Nat.add_zero]
end ActualUnit

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric

end

/-! ## `trace_flat_clean_numeric_stream` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {N d m : ℕ}

/-- The actual original-copy crossing count depends on the complete
stream length profile, not on letters, fresh labels or their coincidences. -/
theorem relation_A {T X : State N}
    {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).Relation T L X) :
    A X = A T + 4 * (∑i : Fin N,if T.source i  ≠  T.target i then (L i).length else 0) := by
  have he := h.degree A (fun Z i => if Z.source i  ≠  Z.target i then 4 else 0)
    (fun i π a => unitEquiv_A a.val i π)
    (fun i π a j => by
      change (if ((unitEquiv i) (π,a.val)).val.source j ≠
        ((unitEquiv i) (π,a.val)).val.target j then 4 else 0) = _
      rw [unitEquiv_source,unitEquiv_target])
  apply he.trans
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (if T.source i ≠ T.target i then 4 else 0)*(L i).length =
    4*(if T.source i ≠ T.target i then (L i).length else 0)
  split_ifs <;> omega

abbrev StreamCode (N : ℕ) :=
  {T : State N // ∀i,T.units i = 0} × (Fin N  →  List (Equiv.Perm (Fin 2)))

theorem cleanStream_A (X : State N) :
    A X = A (cleanStreamEquiv X).1.val +
      4 * (∑i : Fin N,if (cleanStreamEquiv X).1.val.source i  ≠ 
        (cleanStreamEquiv X).1.val.target i then ((cleanStreamEquiv X).2 i).length else 0) :=
  relation_A ((cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).encodeEquiv_relation X)

section ActualFiniteProfile
noncomputable local instance numericStream78FixedStateFintype (l : Fin 2  →  ℕ) :
    Fintype {X : State N // X.length = l} := Fintype.ofFinite _
noncomputable local instance numericStream78ProfileCodeFintype (l : Fin 2  →  ℕ) :
    Fintype {c : StreamCode N // cleanStreamProfile c = l} := Fintype.ofFinite _
noncomputable local instance numericStream78ProperFintype (X : State N) (d m : ℕ) :
    Fintype (Numeric X d m) := Fintype.ofFinite _

end ActualFiniteProfile

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric

end
