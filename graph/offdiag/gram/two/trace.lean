import graph.offdiag.gram.glued.sample
import graph.wick.copy_partition
import graph.offdiag.gram.opened

/-!
# Trace

This module collects the following parts, each in its own section:

- `trace_leading_anchor_invariance`: INERT74, UNCOMPILED. Concrete covariance-survivor and protected-cut transport through deletion of ONE genuinely mate-closed original interval in copy0. All original H1 Gaussian slots/colors, actual pr
- `trace_shared_root_numeric_gluing`: INERT74, UNCOMPILED. Actual proper numerical gluing at ONE shared sample root. All original H1 slots, numerical labels and proper pairs stay literal. The external matching is the computed oldRaw, not 
-/

/-! ## `trace_leading_anchor_invariance` -/

section

/-! INERT74, UNCOMPILED. Concrete covariance-survivor and protected-cut
transport through deletion of ONE genuinely mate-closed original interval
in copy0. All original H1 Gaussian slots/colors, actual proper numerical
labels and both cyclic copies are retained. The external matching is
COMPUTED by restriction through the existing original cyclic slot map;
no supplied decoder/conjugacy/invariance callback is assumed.

An actual native leading interval supplies the literal mate-closure and
sample-closing hypotheses below. Zero local/exterior lengths are included
as carriers; an existing cross-copy anchor itself forces a nonempty
exterior. No H2 endpoint singleton exclusion is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof

abbrev Slots (k ell : ℕ) := GramWickSlot k ⊕ GramWickSlot ell
abbrev Factors (k ell : ℕ) := GramTraceFactor k ⊕ GramTraceFactor ell

def color {k ell : ℕ} : Slots k ell→ Factors k ell := Sum.map Sigma.fst Sigma.fst
def copy {k ell : ℕ} : Slots k ell→ Fin 2 := Sum.elim (fun _=>0) (fun _=>1)
abbrev Raw (k ell : ℕ) := Wick.Pairing (color (k:=k) (ell:=ell))

def intervalHit {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) :
    Slots k ell→ Prop
  | .inl z=>z.1.1∈gramLocalCyclicEdges hk a hn
  | .inr _=>False

def IntervalClosed {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) : Prop := ∀z,intervalHit hk a hn z→ intervalHit hk a hn (P.val z)

def Crossing {k ell : ℕ} (P : Raw k ell) (z : Slots k ell) : Prop := copy (P.val z)≠copy z

theorem intervalHit_copy {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (z : Slots k ell) (hz : intervalHit hk a hn z) : copy z=0 := by
  cases z with
  | inl z=>rfl
  | inr z=>exact False.elim hz

def numericCoordinate {k ell d m : ℕ} (X : GramWickLabeling k d m) (Y : GramWickLabeling ell d m) :
    Slots k ell→ Fin m×Fin d := Sum.elim (fun z=>X.numericCoordinate z.1) (fun z=>Y.numericCoordinate z.1)

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end

/-! ## `trace_shared_root_numeric_gluing` -/

section

/-! INERT74, UNCOMPILED. Actual proper numerical gluing at ONE shared
sample root. All original H1 slots, numerical labels and proper pairs stay
literal. The external matching is the computed oldRaw, not supplied data.
The exact local scalar remains an explicit rooted numeric fiber here;
its later identification with rooted leading T mass is separate. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof
variable {k n ell d m : ℕ}

abbrev PairLabels (k ell d m : ℕ) := GramWickLabeling k d m × GramWickLabeling ell d m
abbrev NumericLabels (P : Raw k ell) (d m : ℕ) :=
  {L : PairLabels k ell d m //Wick.PreservesPartition (numericCoordinate L.1 L.2) P}

def localSlot (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (z : GramWickSlot n) : Slots k ell :=
  .inl (gramLocalCyclicSlot hk a hn z)

theorem localSlot_injective (hk : 0 < k) (a : Fin k) (hn : n ≤ k) :
    Function.Injective (localSlot (ell:=ell) hk a hn) :=
  fun _ _ h=>gramLocalCyclicSlot_injective hk a hn (Sum.inl.inj h)

theorem localSlot_range_iff (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (z : Slots k ell) :
    (∃w,localSlot hk a hn w=z)↔intervalHit hk a hn z := by
  cases z with
  | inl z=>
    constructor
    · rintro ⟨w,h⟩
      exact (gramLocalCyclicSlot_range_iff hk a hn z).mp ⟨w,Sum.inl.inj h⟩
    · intro h
      obtain ⟨w,hw⟩ := (gramLocalCyclicSlot_range_iff hk a hn z).mpr h
      exact ⟨w,congrArg Sum.inl hw⟩
  | inr z=>
    constructor
    · rintro ⟨w,hw⟩
      exact False.elim (Sum.inl_ne_inr hw)
    · intro h
      exact False.elim h

noncomputable def localMate (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (z : GramWickSlot n) : GramWickSlot n :=
  Classical.choose ((localSlot_range_iff hk a hn (P.val (localSlot hk a hn z))).mpr
    (hP _ ((localSlot_range_iff hk a hn _).mp ⟨z,rfl⟩)))

@[simp] theorem localMate_original (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (z : GramWickSlot n) :
    localSlot hk a hn (localMate hk a hn P hP z)=P.val (localSlot hk a hn z) :=
  Classical.choose_spec ((localSlot_range_iff hk a hn (P.val (localSlot hk a hn z))).mpr
    (hP _ ((localSlot_range_iff hk a hn _).mp ⟨z,rfl⟩)))

noncomputable def localRaw (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) : GramRawPairing n := by
  let f:=localMate hk a hn P hP
  have hf : Function.Involutive f := by
    intro z
    apply localSlot_injective hk a hn
    rw [localMate_original,localMate_original,P.property.1]
  refine ⟨⟨f,f,hf,hf⟩,hf,?_⟩
  intro z hz
  have he:=congrArg (fun c : GramTraceFactor n=>(.inl (gramLocalCyclicFactor hk a hn c) : Factors k ell)) hz
  change color (localSlot hk a hn (f z))=color (localSlot hk a hn z) at he
  rw [localMate_original] at he
  exact P.property.2 _ he

@[simp] theorem localRaw_original (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (z : GramWickSlot n) :
    localSlot hk a hn ((localRaw hk a hn P hP).val z)=P.val (localSlot hk a hn z) :=
  localMate_original hk a hn P hP z

section Split
variable (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
  (P : Raw k ell) (hP : IntervalClosed hk a hn P)

noncomputable local instance numericFamilyFintype (q r d m : ℕ) (Q : Raw q r) :
    Fintype (NumericLabels Q d m) := Fintype.ofFinite _
end Split

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end
