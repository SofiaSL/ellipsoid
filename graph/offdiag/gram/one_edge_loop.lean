import graph.offdiag.gram.piece_boundary_core
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import graph.offdiag.gram.clean.coordinate_classes
import graph.offdiag.gram.canonical.noncrossing_euler
import graph.offdiag.gram.minimal
import graph.offdiag.gram.zero.deficit_minimal
import graph.offdiag.gram.intrinsic.damaged_incidence

/-!
# One edge loop

This module collects the following parts, each in its own section:

- `enriched_boundary`: Literal dirty boundaries, including collapsed self-loops
- `one_edge_loop`: The literal one-edge Gram sample loop
-/

/-! ## `enriched_boundary` -/

section

/-! # Literal dirty boundaries, including collapsed self-loops

Both endpoints of every dirty non-tree anchor and every removed dirty
block are retained. A dirty self-loop has two original endpoint ports but
one simple incidence, so it is recorded explicitly rather than assigned
false even degree in the simple damaged tree.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance enrichedQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `one_edge_loop` -/

section

/-! # The literal one-edge Gram sample loop

Its four original factors pair outgoing/incoming at the same coordinate
port. Every actual one-edge Gram pairing is this same colored involution.
This is a genuine local unit, not a general block-closure assertion.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance oneLoopQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramOnePattern_coordinate_eq (p : GramWickPattern 1) :
    p.coordinate=Setoid.ker (fun c : GramCoordinateOccurrence 1 => c.2) := by
  apply Setoid.ext
  rintro ⟨i,u⟩ ⟨j,v⟩
  have hij : i=j := Subsingleton.elim _ _
  subst j
  change p.coordinate.r (i,u) (i,v) ↔ u=v
  constructor
  · intro h
    exact gramCoordinateClass_port_injective p i (Quotient.sound h)
  · intro h
    subst v
    exact p.coordinate.refl _

noncomputable def gramOneCoordinateQuotientEquiv (p : GramWickPattern 1) :
    Quotient p.coordinate ≃ Fin 2 :=
  (Quotient.congrRight (Setoid.ext_iff.mp (gramOnePattern_coordinate_eq p))).trans
    (Setoid.quotientKerEquivOfSurjective (fun c : GramCoordinateOccurrence 1 => c.2)
      (fun u => ⟨((0 : Fin 1),u),rfl⟩))

@[simp] theorem gramOneCoordinateQuotientEquiv_mk (p : GramWickPattern 1)
    (c : GramCoordinateOccurrence 1) : gramOneCoordinateQuotientEquiv p (Quotient.mk _ c)=c.2 := rfl

theorem gramOnePattern_sample_card (p : GramWickPattern 1) : Nat.card (Quotient p.sample)=1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quotient.mk _ (0 : Fin 1),?_⟩
  intro C
  induction C using Quotient.inductionOn with
  | h i => exact congrArg (Quotient.mk p.sample) (Subsingleton.elim i (0 : Fin 1))

theorem gramOnePattern_coordinate_card (p : GramWickPattern 1) : Nat.card (Quotient p.coordinate)=2 := by
  rw [Nat.card_congr (gramOneCoordinateQuotientEquiv p),Nat.card_fin]

noncomputable def gramOneLoopRawPairing : GramRawPairing 1 :=
  gramCanonicalRawPairing (⊤ : Setoid (Fin 1))

noncomputable def gramOneLoopPattern : GramWickPattern 1 :=
  gramCanonicalPattern (⊤ : Setoid (Fin 1))

@[simp] theorem gramOneLoopRawPairing_outgoing (u : Fin 2) :
    gramOneLoopRawPairing.val (gramOutgoingSlot (0 : Fin 1) u)=gramIncomingSlot (0 : Fin 1) u := by
  rw [gramOneLoopRawPairing,gramCanonicalRawPairing_outgoing]
  exact congrArg (fun i : Fin 1 => gramIncomingSlot i u) (Subsingleton.elim _ _)

@[simp] theorem gramOneLoopRawPairing_incoming (u : Fin 2) :
    gramOneLoopRawPairing.val (gramIncomingSlot (0 : Fin 1) u)=gramOutgoingSlot (0 : Fin 1) u := by
  rw [gramOneLoopRawPairing,gramCanonicalRawPairing_incoming]
  exact congrArg (fun i : Fin 1 => gramOutgoingSlot i u) (Subsingleton.elim _ _)

theorem gramOneLoopGenerated_sample_card :
    Nat.card (Quotient (gramSampleSetoid gramOneLoopRawPairing))=1 := by
  change Nat.card (Quotient (gramSampleSetoid (gramCanonicalRawPairing (⊤ : Setoid (Fin 1)))))=1
  rw [gramSampleSetoid_canonical_eq]
  exact gramOnePattern_sample_card gramOneLoopPattern

theorem gramOneLoopGenerated_coordinate_card :
    Nat.card (Quotient (gramCoordinateSetoid gramOneLoopRawPairing))=2 :=
  gramOnePattern_coordinate_card gramOneLoopPattern

end EllipsoidFitting.Graph.CompressedLiftGram

end
