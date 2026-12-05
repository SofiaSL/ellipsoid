import graph.stationary.source_native_forest_family
import graph.stationary.source_maximal_forest_gap_arrays
import graph.offdiag.schur.stationary.source
import graph.vertical.root.pair.free.interval_local_pattern
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.native.leading_label_weights

/-!
# Leading

This module collects the following parts, each in its own section:

- `copy_chart`: The existing stationary leading interval parser in the canonical actual copy chart. All other source factors, degrees and output roots remain original; this adds no decoder or matching metadata.
- `other_transport`: Exact other-copy leading interval and no-leading transport under the actual stationary graft and its complete independent native array. The slot/source/mate laws in the proofs are computed, not hypoth
-/

/-! ## `copy_chart` -/

section

/-! The existing stationary leading interval parser in the canonical
actual copy chart. All other source factors, degrees and output roots
remain original; this adds no decoder or matching metadata. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
open StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {d m : ℕ} {l L : I → ℕ}

omit [Fintype I] in
theorem setLength_restore (l : I → ℕ) (b : I) : setLength l b (l b)=l:=by
  funext c
  by_cases hc : c=b
  · subst c
    exact setLength_same l b (l b)
  · exact setLength_other l b c (l b) hc

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `other_transport` -/

section

/-! Exact other-copy leading interval and no-leading transport under the
actual stationary graft and its complete independent native array. The
slot/source/mate laws in the proofs are computed, not hypotheses of the
public graph theorems. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval (IndependentLeadingGapArray)
variable {I : Type} [Fintype I] {n t : ℕ}

private theorem embedded_closed_iff {F G : Type} {n N : ℕ}
    (dgr : F → ℕ) (dgr' : G → ℕ) (I : Site n) (J : Site N)
    (P : StationaryGramSource.RawPairing dgr n) (Q : StationaryGramSource.RawPairing dgr' N)
    (H : GlobalSlots (StationaryGramSource.degree dgr n) ↪GlobalSlots (StationaryGramSource.degree dgr' N))
    (E : GramWickSlot J.length≃GramWickSlot I.length)
    (hslot : ∀z,slot dgr' J z=H (slot dgr I (E z))) (hm : ∀z,Q.val (H z)=H (P.val z)) :
    Closed dgr' J Q ↔ Closed dgr I P:=by
  constructor
  · intro h z
    obtain ⟨w,hw⟩:=h (E.symm z)
    refine ⟨E w,?_⟩
    rw [hslot,hslot,hm] at hw
    have hh:=H.injective hw
    simpa only [E.apply_symm_apply] using hh
  · intro h z
    obtain ⟨w,hw⟩:=h (E z)
    refine ⟨E.symm w,?_⟩
    rw [hslot,hslot,hm,E.apply_symm_apply]
    exact congrArg H hw

private theorem embedded_raw {F G : Type} {n N : ℕ}
    (dgr : F → ℕ) (dgr' : G → ℕ) (I : Site n) (J : Site N)
    (P : StationaryGramSource.RawPairing dgr n) (Q : StationaryGramSource.RawPairing dgr' N)
    (H : GlobalSlots (StationaryGramSource.degree dgr n) ↪GlobalSlots (StationaryGramSource.degree dgr' N))
    (hL : J.length=I.length)
    (hslot : ∀z,slot dgr' J z=H (slot dgr I (gramWickSlotLengthCast hL z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) (hc : Closed dgr I P) (hc' : Closed dgr' J Q) :
    gramRawLengthCast hL (raw dgr' J Q hc')=raw dgr I P hc:=by
  let E:=gramWickSlotLengthCast hL
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩:=E.surjective z
  have hh:=raw_original dgr' J Q hc' w
  rw [hslot,hslot,hm] at hh
  have he:=H.injective hh
  rw [gramRawLengthCast_mate]
  exact slot_injective dgr I (he.trans (raw_original dgr I P hc (E w)).symm)

theorem embedded_leading_iff {F G C D : Type} {n N : ℕ}
    (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (dgr' : G → ℕ) (fc' : G → D) (V' : Setoid D)
    (I : Site n) (J : Site N) (P : StationaryGramSource.RawPairing dgr n) (Q : StationaryGramSource.RawPairing dgr' N)
    (H : GlobalSlots (StationaryGramSource.degree dgr n) ↪GlobalSlots (StationaryGramSource.degree dgr' N))
    (hL : J.length=I.length)
    (hslot : ∀z,slot dgr' J z=H (slot dgr I (gramWickSlotLengthCast hL z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) (hp : GramProper dgr fc V P) (hp' : GramProper dgr' fc' V' Q) :
    Leading dgr' fc' V' J Q hp' ↔ Leading dgr fc V I P hp:=by
  have hc:=embedded_closed_iff dgr dgr' I J P Q H (gramWickSlotLengthCast hL) hslot hm
  have hd (h : Closed dgr I P) (h' : Closed dgr' J Q) :
      gramDimensionDeficit (pattern dgr' fc' V' J Q hp' h')=gramDimensionDeficit (pattern dgr fc V I P hp h):=by
    have hr : HEq (raw dgr' J Q h') (raw dgr I P h):=
      (gramRawLengthCast_heq hL _).trans (heq_of_eq (embedded_raw dgr dgr' I J P Q H hL hslot hm h h'))
    exact gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern dgr' fc' V' J Q hp' h') (pattern dgr fc V I P hp h)
      (pairing dgr' fc' V' J Q hp' h') (pairing dgr fc V I P hp h)
      (minimal dgr' fc' V' J Q hp' h') (minimal dgr fc V I P hp h) hL hr
  constructor
  · rintro ⟨h',hδ⟩
    exact ⟨hc.mp h',(hd (hc.mp h') h').symm.trans hδ⟩
  · rintro ⟨h,hδ⟩
    exact ⟨hc.mpr h,(hd h (hc.mpr h)).trans hδ⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
