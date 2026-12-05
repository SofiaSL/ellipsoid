import graph.offdiag.gram.core.source_root_slices
import graph.offdiag.gram.normalization_mark_maps
import graph.offdiag.gram.whole.unit_normalization_transport
import graph.offdiag.gram.sample.attachment_normalization_step
import graph.offdiag.gram.general

/-!
# Core normalization exists

This module collects the following parts, each in its own section:

- `core_normalization_code`: Faithful finite histories with an actual all-core terminal word
- `core_marked_normalization`: A terminating actual normalization retaining every enriched mark
- `core_normalization_exists`: Every positive-deficit generated word has an actual all-core terminal
-/

/-! ## `core_normalization_code` -/

section

/-! # Faithful finite histories with an actual all-core terminal word

The terminal is a genuine generated minimum, retaining its original raw
mate and all of its enriched structure. The two reconstruction operations
record the real original interval and singleton charts. This history has
no sharp counting or independent-family assertion.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

inductive GramAllCoreNormalizationCode : ℕ → Type
  | terminal {k : ℕ} (C : GramMinimalConfiguration k) (positive : 0< k)
      (allCore : ∀v : GramIntrinsicDamagedVertex C.1,GramIntrinsicBridgeCore C.1 v) :
      GramAllCoreNormalizationCode k
  | leading {k n : ℕ} (hk : 0< k) (start : Fin k) (bound : n≤ k)
      (positive : 0< n) (remainder : 0< k-n) (localWord : GramRawPairing n)
      (child : GramAllCoreNormalizationCode (k-n)) : GramAllCoreNormalizationCode k
  | unit {k n : ℕ} (hk : 0< k) (start : Fin k) (bound : n≤ k)
      (exteriorLength : 2≤ k-n) (localWord : GramRawPairing n) (position : Fin (k-n))
      (π : Equiv.Perm (Fin 2)) (child : GramAllCoreNormalizationCode (k-n-1)) :
      GramAllCoreNormalizationCode k

noncomputable def GramAllCoreNormalizationCode.decodeRaw :
    {k : ℕ} → GramAllCoreNormalizationCode k → GramRawPairing k
  | _,.terminal C _ _ => C.2.val.val
  | _,.leading hk a hn _ _ P child => gramClosedIntervalGlue hk a hn P child.decodeRaw
  | _,.unit hk a hn hq P i π child => gramClosedIntervalGlue hk a hn P
      (gramOriginalSingletonReinsert hq i π child.decodeRaw)

def GramAllCoreNormalizationCode.terminalLength :
    {k : ℕ} → GramAllCoreNormalizationCode k → ℕ
  | k,.terminal _ _ _ => k
  | _,.leading _ _ _ _ _ _ child => child.terminalLength
  | _,.unit _ _ _ _ _ _ _ child => child.terminalLength

noncomputable def GramAllCoreNormalizationCode.terminalConfiguration :
    {k : ℕ} → (R : GramAllCoreNormalizationCode k) → GramMinimalConfiguration R.terminalLength
  | _,.terminal C _ _ => C
  | _,.leading _ _ _ _ _ _ child => child.terminalConfiguration
  | _,.unit _ _ _ _ _ _ _ child => child.terminalConfiguration

theorem GramAllCoreNormalizationCode.terminalLength_pos {k : ℕ}
    (R : GramAllCoreNormalizationCode k) : 0< R.terminalLength := by
  induction R with
  | terminal C hk hfull => exact hk
  | leading hk a hn hn0 hq P child ih => exact ih
  | unit hk a hn hq P i π child ih => exact ih

def GramAllCoreNormalizationCode.terminalSourceEmbedding :
    {k : ℕ} → (R : GramAllCoreNormalizationCode k) → Fin R.terminalLength ↪ Fin k
  | _,.terminal _ _ _ => Function.Embedding.refl _
  | _,@GramAllCoreNormalizationCode.leading k n hk a _ _ _ _ child =>
      child.terminalSourceEmbedding.trans
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))
  | _,@GramAllCoreNormalizationCode.unit k n hk a _ hq _ i _ child =>
      (child.terminalSourceEmbedding.trans (gramOriginalSingletonRetainedEdge hq i)).trans
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_marked_normalization` -/

section

/-! # A terminating actual normalization retaining every enriched mark

The stronger induction composes the genuine local graph, attachment and
tagged-port maps. It does not infer stability from raw equality. The
terminal remains a nonempty actual generated minimum with the same deficit,
true cyclic source image and every original tagged endpoint retained.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance allCoreResultQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance allCoreResultVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_normalization_exists` -/

section

/-! # Every positive-deficit generated word has an actual all-core terminal

Strong induction uses the genuine two bipartite erasure boundaries. Dirty
block endpoints are protected, so the whole-unit case is genuinely clean.
The history reconstructs every original colored mate and retains the exact
cyclic source image and dimension deficit. The terminal need not be bare
and its enriched attachments need not be empty. Enriched mark transport is
not inferred from raw equality in this module.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem exists_gramAllCoreNormalizationCode (k : ℕ) :
    ∀ (p : GramWickPattern k) (W : GramPatternPairing p),
      gramMinimalPattern W=p → 0< k → 0< gramDimensionDeficit p →
      ∃ R : GramAllCoreNormalizationCode k,
        R.decodeRaw=W.val ∧
        gramIntrinsicCoreSourcePorts p=Finset.univ.image R.terminalSourceEmbedding ∧
        gramDimensionDeficit p=gramDimensionDeficit R.terminalConfiguration.1 := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p W hmin hk hδ
    have hcoord : gramCoordinateSetoid W.val=p.coordinate :=
      congrArg GramWickPattern.coordinate hmin
    by_cases hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v
    · let R : GramAllCoreNormalizationCode k := .terminal ⟨p,W,hmin⟩ hk hfull
      refine ⟨R,rfl,?_,rfl⟩
      rw [gramIntrinsicCoreSourcePorts_eq_univ p hfull]
      change (Finset.univ : Finset (Fin k))=Finset.univ.image id
      exact Finset.image_id.symm
    · obtain ⟨v0⟩ := gramIntrinsicCore_nonempty_of_positive_deficit_general p W hcoord hk hδ
      rcases gramIntrinsicCore_erasure_boundary_cases p hk v0 hfull with hsample|hblock
      · obtain ⟨a,b,hab,ha,hb⟩ := hsample
        let I := gramIntrinsicSampleAttachmentClosedInterval p W hk a (.inr b) hab ha hb
        let V := I.exteriorPairing p W hk a (.inr b) hab ha hb
        have hlt : I.length< k := I.length_lt p W hmin hk a (.inr b) hab ha hb
        have hsmall : k-I.length< k := by have hp := I.positive;omega
        have hpos : 0< k-I.length := by omega
        have hδchild : 0< gramDimensionDeficit (gramMinimalPattern V) := by
          rw [←I.deficit_eq_exterior p W hmin hk a (.inr b) hab ha hb]
          exact hδ
        obtain ⟨child,hraw,hports,hδterm⟩ := ih (k-I.length) hsmall (gramMinimalPattern V)
          (gramMinimalPairing V) rfl hpos hδchild
        let R : GramAllCoreNormalizationCode k :=
          .leading hk I.start I.bound I.positive hpos
            (I.pairing p W hk a (.inr b) hab ha hb).val child
        refine ⟨R,?_,?_,?_⟩
        · change gramClosedIntervalGlue hk I.start I.bound
            (I.pairing p W hk a (.inr b) hab ha hb).val child.decodeRaw=W.val
          rw [hraw]
          exact I.rebuild_raw p W hk a (.inr b) hab ha hb
        · rw [I.coreSourcePorts_eq_image p W hmin hk a (.inr b) hab ha hb,hports,
            Finset.image_image]
          rfl
        · exact (I.deficit_eq_exterior p W hmin hk a (.inr b) hab ha hb).trans hδterm
      · obtain ⟨b,a,hba,hb,ha⟩ := hblock
        obtain ⟨B,hB⟩ := gramIntrinsicCore_block_offsample_is_clean p W hcoord hk b
          (Quotient.mk p.sample a) hba ha
        subst b
        have hbridge : (gramIntrinsicDamagedGraph p).IsBridge
            s(Sum.inl (Quotient.mk p.sample a),Sum.inr (Sum.inl B)) := by
          simpa only [Sym2.eq_swap] using gramIntrinsicCore_boundary_isBridge p _ _ hba ha
        let I := gramWholeOffcoreSampleInterval p W hk a (.inl B) hba.symm hbridge
        let V := I.unitErasedPairing p W hmin hk a B hba hb ha
        have hqlen := I.exterior_length_two_le p W hk a B hba hb ha hmin
        have hsmall : k-I.length-1< k := by have hp := I.length_lt;omega
        have hpos : 0< k-I.length-1 := by omega
        have hδchild : 0< gramDimensionDeficit (I.unitErasedPattern p W hmin hk a B hba hb ha) := by
          rw [←I.unit_deficit_eq_all p W hmin hk a B hba hb ha]
          exact hδ
        obtain ⟨child,hraw,hports,hδterm⟩ := ih (k-I.length-1) hsmall
          (I.unitErasedPattern p W hmin hk a B hba hb ha) V
          (I.unitErasedPairing_minimal p W hmin hk a B hba hb ha) hpos hδchild
        have hraw' : child.decodeRaw=I.unitErasedRaw p W hmin hk a B hba hb ha :=
          hraw.trans (I.unitErasedPairing_raw p W hmin hk a B hba hb ha)
        let qroot : Fin (k-I.length) := ⟨0,Nat.sub_pos_of_lt I.length_lt⟩
        let R : GramAllCoreNormalizationCode k :=
          .unit hk I.start (Nat.le_of_lt I.length_lt) hqlen
            (I.pairing p W hk a (.inl B) hba hb ha).val qroot
            (I.unitOrientation p W hmin hk a B hba hb ha) child
        refine ⟨R,?_,?_,?_⟩
        · change gramClosedIntervalGlue hk I.start (Nat.le_of_lt I.length_lt)
            (I.pairing p W hk a (.inl B) hba hb ha).val
            (gramOriginalSingletonReinsert hqlen qroot
              (I.unitOrientation p W hmin hk a B hba hb ha) child.decodeRaw)=W.val
          rw [hraw']
          exact I.unit_rebuild_raw p W hmin hk a B hba hb ha
        · rw [I.unit_coreSourcePorts_eq_image p W hmin hk a B hba hb ha,hports,
            Finset.image_image]
          rfl
        · exact (I.unit_deficit_eq_all p W hmin hk a B hba hb ha).trans hδterm

end EllipsoidFitting.Graph.CompressedLiftGram

end
