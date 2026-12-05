import graph.reference.marked_strata_count
import graph.native_mirrored_literal_mark
import graph.actual.wick_finite_label_realization
import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.block.peak_existence
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.coefficient_contraction
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import graph.core.prefix_supported_streams
import graph.cycle_ownership
import graph.square.endpoint_balance
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.unrestricted_wick_pairing_count
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.cut.partition
import graph.finite.exceptional_count
import graph.partial_matching_contraction
import graph.regular.wick_partition
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import graph.core.square
import graph.core.circle
import graph.core.exceptional_encoding
import Mathlib.Data.Fintype.Vector
import graph.variance.seminorm
import Mathlib.Data.Finset.Sort
import graph.counting
import Mathlib.Algebra.Order.Chebyshev
import graph.proper.correction
import graph.sparse
import graph.critical.repeated_circle_completion
import graph.critical.zero_circle_root
import graph.parent_pairs
import Mathlib.Algebra.CharP.Two
import graph.block.closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import graph.defect_port_cut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import graph.exceptional.square_excess
import graph.minimal
import graph.critical.boundary
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Complex.ExponentialBounds
import graph.reference.global_weighted_mass
import graph.walk_bridge_single_excursion
import graph.low
import graph.horizontal.refined_tail_tags

/-! # Actual marked aggregation with the source at either known endpoint

All F/R tags remain in the chronological order of the one original pattern.
The fixed copy orientation changes only its free source position and its
contiguous injective-tail restriction. The word/S/mark and quotient-extension
counts are identical to the source-first counts.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative MarkedCopyWords SegmentedTailTags

noncomputable def orientedReferenceMarkedFRWords (q n δ0 : ℕ) {flip : Fin (2*q) → Bool} :
    Finset (Fin (2*q*(n+2)) → Bool × Bool) :=
  (Finset.range (2*(δ0-q)+1)).biUnion (fun r =>
    Finset.univ.biUnion (fun S : AddressedCopyHittingSet (2*q*(n+2)) (2*q) r (referenceRectangularCopy q n) =>
      orientedGlobalThresholdWords flip (orientedCopyTailPositions flip S.val)))

theorem actual_word_mem_orientedReferenceMarkedFRWords {q n d δ0 : ℕ} {flip : Fin (2*q) → Bool}
    (ts : Fin (2*q*(n+2)) → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0)
    (hδ : dimensionDeficit ts p ≤ (δ0 : ℤ))
    (hgap : ∀ c : Fin (2*q), ∃ i, referenceRectangularCopy q n i = c ∧ MiddleBlockStep p i)
    (htail : blockFRWord p ∈ orientedGlobalThresholdWords flip
      (orientedCopyTailPositions flip (Finset.univ.filter (MiddleBlockStep p)))) :
    blockFRWord p ∈ orientedReferenceMarkedFRWords q n δ0 (flip := flip) := by
  let S := actualMiddleCopySupport p (referenceRectangularCopy q n) hgap
  have hr := actualMiddleCopySupport_excess_le ts d p hp hδ (referenceRectangularCopy q n) hgap
  apply Finset.mem_biUnion.mpr
  refine ⟨middleStepCount p-2*q,Finset.mem_range.mpr (by omega),?_⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨S,Finset.mem_univ _,htail⟩

open Quantitative MinimalMarkedWick MarkedCopyWords SegmentedTailTags

structure OrientedReferenceMarkedSurvivorProperty {f : DerivationTree →₀ ℝ} {q n d δ : ℕ} {flip : Fin (2*q) → Bool}
    {A : Type*}
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n))
    (X : SupportedOriginalWickInput f (2*q*(n+2))) : Prop where
  nonzero : overlapMoment d X.pattern ≠ 0
  deficit : dimensionDeficit X.trees X.pattern = (δ : ℤ)
  marked : ∃ a : A, ∃ hM : (marks a X.trees).Realized X.pattern,
    (∀ c : Fin (2*q), ∃ i, referenceRectangularCopy q n i=c ∧
      MiddleBlockStep (MinimalMarkedWick.pattern X.witness (marks a X.trees) hM) i) ∧
    blockFRWord (MinimalMarkedWick.pattern X.witness (marks a X.trees) hM) ∈
      orientedGlobalThresholdWords flip (orientedCopyTailPositions flip (Finset.univ.filter
        (MiddleBlockStep (MinimalMarkedWick.pattern X.witness (marks a X.trees) hM))))

abbrev OrientedReferenceMarkedSurvivorInput (f : DerivationTree →₀ ℝ) (q n d δ : ℕ) {flip : Fin (2*q) → Bool}
    {A : Type*}
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :=
  {X : SupportedOriginalWickInput f (2*q*(n+2)) // OrientedReferenceMarkedSurvivorProperty (flip := flip) (d := d) (δ := δ) marks X}

noncomputable instance orientedReferenceMarkedSurvivorInputFintype
    (f : DerivationTree →₀ ℝ) (q n d δ : ℕ) {flip : Fin (2*q) → Bool} {A : Type*}
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    Fintype (OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks) := Fintype.ofFinite _

abbrev OrientedReferenceMarkedStratumIndex (q n δ : ℕ) {flip : Fin (2*q) → Bool} (A : Type*) :=
  Σ _a : A, Σ δ0 : {r : Fin (δ+1) // q ≤ r.val},
    {mr : Fin (2*δ0.val.val+1) × Fin (8*δ0.val.val+1) //
      2*mr.1.val+mr.2.val ≤ 4*q+8*(δ0.val.val-q)} ×
      {w : Fin (2*q*(n+2)) → Bool × Bool // w ∈ orientedReferenceMarkedFRWords q n δ0.val.val (flip := flip)}

noncomputable instance orientedReferenceMarkedStratumIndexFintype (q n δ : ℕ) {flip : Fin (2*q) → Bool} (A : Type*) [Fintype A] :
    Fintype (OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) := Sigma.instFintype

namespace OrientedReferenceMarkedStratumIndex
abbrev deficit {q n δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} (I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) : ℕ := I.2.1.val.val
abbrev middle {q n δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} (I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) : ℕ := I.2.2.1.val.1.val
abbrev reference {q n δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} (I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) : ℕ := I.2.2.1.val.2.val
abbrev word {q n δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} (I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) := I.2.2.2.val
end OrientedReferenceMarkedStratumIndex

abbrev OrientedReferenceStratifiedOriginalInput (f : DerivationTree →₀ ℝ) (q n d δ : ℕ) {flip : Fin (2*q) → Bool}
    {A : Type*}
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :=
  Σ I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A,
    ActualMarkedOriginalExtensionInput f (2*q*(n+2)) d I.deficit (δ-I.deficit)
      I.middle I.reference I.word (marks I.1)

noncomputable def encodeOrientedReferenceMarkedSurvivor
    {f : DerivationTree →₀ ℝ} {q n d δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} (hd : 0 < d)
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)}
    (X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks) : OrientedReferenceStratifiedOriginalInput f q n d δ (flip := flip) marks := by
  let a := Classical.choose X.property.marked
  let hM := Classical.choose (Classical.choose_spec X.property.marked)
  have hprops := Classical.choose_spec (Classical.choose_spec X.property.marked)
  let p0 := MinimalMarkedWick.pattern X.val.witness (marks a X.val.trees) hM
  let W0 := MinimalMarkedWick.witness X.val.witness (marks a X.val.trees) hM
  have h0 : overlapMoment d p0 ≠ 0 := overlapMoment_ne_zero_of_witness X.val.trees hd p0 W0
  let δ0 := (dimensionDeficit X.val.trees p0).toNat
  have hdef0 : dimensionDeficit X.val.trees p0 = (δ0 : ℤ) :=
    (Int.toNat_of_nonneg (dimensionDeficit_nonneg X.val.trees d p0 h0)).symm
  have hgap : ∀ c : Fin (2*q), ∃ i, referenceRectangularCopy q n i=c ∧ MiddleBlockStep p0 i := hprops.1
  have hqZ := traceOrder_le_dimensionDeficit_of_copy_S_steps X.val.trees d p0 h0
    (referenceRectangularCopy q n) hgap
  have hq0 : q ≤ δ0 := by
    change (q : ℤ) ≤ dimensionDeficit X.val.trees p0 at hqZ
    rw [hdef0] at hqZ
    exact_mod_cast hqZ
  have hmin := dimensionDeficit_pattern_le X.val.trees X.val.witness (marks a X.val.trees) hM
  have hupper : δ0 ≤ δ := by
    change dimensionDeficit X.val.trees p0 ≤ dimensionDeficit X.val.trees X.val.pattern at hmin
    rw [X.property.deficit,hdef0] at hmin
    exact_mod_cast hmin
  let word0 := blockFRWord p0
  let core : ActualReferenceCoreInput f (2*q*(n+2)) d δ0 word0 :=
    ⟨X.val.1,⟨⟨p0,W0⟩,h0,rfl,hdef0⟩⟩
  let M := (middleOccurrences p0.square Sigma.fst).card
  let R := (criticalReferenceSlots p0).card
  have hMbound : M ≤ 2*δ0 := core.middle_count_le
  have hRbound : R ≤ 8*δ0 := core.reference_count_le
  have hSbound : 2*q ≤ middleStepCount p0 := by
    have hh := card_copies_le_middleStepCount p0 (referenceRectangularCopy q n) hgap
    simpa only [Fintype.card_fin] using hh
  have hdegree : 2*M+R ≤ 4*q+8*(δ0-q) := core.joint_address_degree_le q hSbound
  have hword : word0 ∈ orientedReferenceMarkedFRWords q n δ0 (flip := flip) :=
    actual_word_mem_orientedReferenceMarkedFRWords X.val.trees p0 h0 hdef0.le hgap hprops.2
  let δindex : {r : Fin (δ+1) // q ≤ r.val} := ⟨⟨δ0,Nat.lt_succ_of_le hupper⟩,hq0⟩
  let mr : {mr : Fin (2*δ0+1) × Fin (8*δ0+1) // 2*mr.1.val+mr.2.val ≤ 4*q+8*(δ0-q)} :=
    ⟨(⟨M,Nat.lt_succ_of_le hMbound⟩,⟨R,Nat.lt_succ_of_le hRbound⟩),hdegree⟩
  let I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A := ⟨a,δindex,mr,⟨word0,hword⟩⟩
  have hloss : weightedClassLoss p0 X.val.pattern = δ-δ0 := by
    have hh := dimensionDeficit_sub_pattern X.val.trees X.val.witness (marks a X.val.trees) hM
    change dimensionDeficit X.val.trees X.val.pattern-dimensionDeficit X.val.trees p0 =
      (weightedClassLoss p0 X.val.pattern : ℤ) at hh
    rw [X.property.deficit,hdef0] at hh
    omega
  exact ⟨I,⟨X.val,X.property.nonzero,hM,rfl,hdef0,rfl,rfl,hloss⟩⟩

open Quantitative MinimalMarkedWick MarkedCopyWords SegmentedTailTags

open Quantitative MinimalMarkedWick ProperRecursion

open Quantitative MinimalMarkedWick ProperRecursion

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
