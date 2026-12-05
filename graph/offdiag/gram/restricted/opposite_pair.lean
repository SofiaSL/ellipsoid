import graph.offdiag.gram.core.path_sample_relations
import graph.offdiag.gram.core.path
import graph.offdiag.gram.physical_boundary_mates
import graph.offdiag.gram.two.clean_neighbor
import graph.offdiag.gram.mate.endpoint_pair

/-!
# Opposite pair

This module collects the following parts, each in its own section:

- `old_pattern`: A genuine proper generated old pattern after clean-unit erasure
- `opposite_pair`: Actual retained raw endpoint pair after erasing a clean unit
-/

/-! ## `old_pattern` -/

section

/-! # A genuine proper generated old pattern after clean-unit erasure

The auxiliary envelope has the universal sample relation and the literal
pullback of the original proper coordinate relation. Exact old-slot mate
restriction preserves this coordinate relation. Its actual generated
minimum therefore supplies the old proper pattern and pairing, without
assuming an old clean block or any desired sample-kernel identity.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- This envelope is used only to certify actual coordinate distinctness;
its universal sample relation makes no claim about generated old samples. -/
def gramCorePathRestrictedOldEnvelope {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) : GramWickPattern k where
  sample := ⊤
  coordinate := Setoid.comap (gramCorePathOldCoordinate L) p.coordinate
  coordinate_distinct e h := by
    change p.coordinate.r (FiniteDoubleGap.old L e,0) (FiniteDoubleGap.old L e,1) at h
    exact p.coordinate_distinct (FiniteDoubleGap.old L e) h

@[simp] theorem gramCorePathRestrictedOldEnvelope_sample {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) :
    (gramCorePathRestrictedOldEnvelope L p).sample=⊤ := rfl

@[simp] theorem gramCorePathRestrictedOldEnvelope_coordinate {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) :
    (gramCorePathRestrictedOldEnvelope L p).coordinate=
      Setoid.comap (gramCorePathOldCoordinate L) p.coordinate := rfl

/-- The original restricted raw pairing preserves the actual inherited
coordinate relation. Sample preservation in the envelope is automatic. -/
noncomputable def gramCorePathRestrictedOldEnvelopePairing {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    GramPatternPairing (gramCorePathRestrictedOldEnvelope L p) := by
  refine ⟨gramCorePathRestrictedOldRaw L p W N hN,?_⟩
  intro x
  apply Prod.ext
  · apply Quotient.sound
    change (⊤ : Setoid (Fin k)).r _ _
    trivial
  · apply Quotient.sound
    change p.coordinate.r
      (gramCorePathOldCoordinate L (gramFactorCoordinate ((gramCorePathRestrictedOldRaw L p W N hN).val x).1))
      (gramCorePathOldCoordinate L (gramFactorCoordinate x.1))
    have hh := congrArg Prod.snd (W.property (gramCorePathOldSlot L x))
    change Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val (gramCorePathOldSlot L x)).1)=
      Quotient.mk p.coordinate (gramFactorCoordinate (gramCorePathOldSlot L x).1) at hh
    rw [gramCorePathRestrictedOldRaw_mates L p W N hN x,
      gramCorePathOldSlot_coordinate,gramCorePathOldSlot_coordinate] at hh
    exact Quotient.exact hh

@[simp] theorem gramCorePathRestrictedOldEnvelopePairing_val {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    (gramCorePathRestrictedOldEnvelopePairing L p W N hN).val=gramCorePathRestrictedOldRaw L p W N hN := rfl

/-- This is the true generated old pattern, rather than the sample envelope. -/
noncomputable def gramCorePathRestrictedOldPattern {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    GramWickPattern k :=
  gramMinimalPattern (gramCorePathRestrictedOldEnvelopePairing L p W N hN)

noncomputable def gramCorePathRestrictedOldPairing {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    GramPatternPairing (gramCorePathRestrictedOldPattern L p W N hN) :=
  gramMinimalPairing (gramCorePathRestrictedOldEnvelopePairing L p W N hN)

@[simp] theorem gramCorePathRestrictedOldPattern_sample {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    (gramCorePathRestrictedOldPattern L p W N hN).sample=
      gramSampleSetoid (gramCorePathRestrictedOldRaw L p W N hN) := rfl

@[simp] theorem gramCorePathRestrictedOldPattern_coordinate {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    (gramCorePathRestrictedOldPattern L p W N hN).coordinate=
      gramCoordinateSetoid (gramCorePathRestrictedOldRaw L p W N hN) := rfl

@[simp] theorem gramCorePathRestrictedOldPairing_val {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    (gramCorePathRestrictedOldPairing L p W N hN).val=gramCorePathRestrictedOldRaw L p W N hN := rfl

theorem gramCorePathRestrictedOldCoordinateSetoid_le {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    gramCoordinateSetoid (gramCorePathRestrictedOldRaw L p W N hN)≤
      Setoid.comap (gramCorePathOldCoordinate L) p.coordinate :=
  gramCoordinateSetoid_le (gramCorePathRestrictedOldEnvelopePairing L p W N hN)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `opposite_pair` -/

section

/-! # Actual retained raw endpoint pair after erasing a clean unit

The opposite global endpoints are retained because the two original clean
supports are disjoint. Original Wick mates cross them. Exact old-slot
restriction transports this law to the old raw pairing, which need not
have an intrinsic clean support at the merged sample. Sorting only these
two literal endpoints constructs an actual raw endpoint-pair boundary.
No equality of its forward layout/side is asserted here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance restrictedOppositePairQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end
