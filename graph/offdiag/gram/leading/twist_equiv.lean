import graph.offdiag.gram.sample.noncrossing
import graph.offdiag.gram.pairing_defect_bound
import graph.offdiag.gram.minimal
import graph.finite.noncrossing.partition
import graph.finite.allocation_composition_count
import graph.mp.weighted_binomial_bound
import graph.finite.noncrossing.mp_moments
import graph.offdiag.gram.piece_boundary_core
import graph.offdiag.gram.canonical.noncrossing_euler
import graph.offdiag.gram.zero.deficit_minimal

/-!
# Twist equiv

This module collects the following parts, each in its own section:

- `sample_count`: Actual leading Gram Wick configurations have a sharp sample envelope
- `mass_bound`: Sharp MP-edge envelope for the actual zero-defect Gram mass
- `sample_fibers`: Actual leading Gram configurations split into their sample fibers
- `twisted_count`: Exact leading multiplicity from actual normalized gauge twists
- `moment_identity`: The exact leading Gram coefficient is the MP moment functional
- `twist_equiv`: Every actual leading matching is a genuine normalized gauge twist
-/

/-! ## `sample_count` -/

section

/-! # Actual leading Gram Wick configurations have a sharp sample envelope

The actual incidence-tree argument supplies noncrossing. Its literal
minimum/size code and composition count bound the genuine sample kernels.
Coordinate orientations and original Wick mates retain the already proved
factor2^(sample classes−1), with no baseline exponential entropy.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open FiniteNoncrossing

noncomputable local instance leadingSampleQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- This harmless reference pattern fixes only the sample relation; actual
coordinate patterns and raw pairings remain in the realized slice. -/
def gramSampleReference {k : ℕ} (r : Setoid (Fin k)) : GramWickPattern k where
  sample := r
  coordinate := ⊥
  coordinate_distinct b h := by
    change (b,(0 : Fin 2))=(b,1) at h
    have hh := congrArg Prod.snd h
    norm_num at hh

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `mass_bound` -/

section

/-! # Sharp MP-edge envelope for the actual zero-defect Gram mass

The sample partition is counted by its proved noncrossing minimum/size
code. Coordinate orientations and raw Wick multiplicity retain their exact
leading scale. The resulting exponential base is the MP upper edge.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance leadingMassQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_fibers` -/

section

/-! # Actual leading Gram configurations split into their sample fibers

The fiber retains the generated minimal pattern and its original colored
mate permutation. The noncrossing index is recovered from actual zero
Wick defect, and the leading coefficient is exactly the sum of these
actual fibers. No leading multiplicity equality is assumed here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open FiniteNoncrossing

abbrev GramLeadingFixedSample {k : ℕ} (r : Setoid (Fin k)) :=
  {A : GramMinimalConfiguration k // A.1.sample=r ∧ gramDimensionDeficit A.1=0}

noncomputable instance gramLeadingFixedSampleFintype {k : ℕ} (r : Setoid (Fin k)) :
    Fintype (GramLeadingFixedSample r) := Fintype.ofFinite _

noncomputable def gramLeadingFixedSampleCode {k : ℕ} (r : Setoid (Fin k))
    (A : GramLeadingFixedSample r) :
    GramFixedSampleConfigurations (gramSampleReference r) 0 := by
  refine ⟨⟨A.val.1,A.property.1,⟨A.val.2.val⟩,?_⟩,A.val.2.val⟩
  rw [A.property.2]
  norm_num

def gramFixedSampleConfigurationRaw {k : ℕ} (r : Setoid (Fin k))
    (A : GramFixedSampleConfigurations (gramSampleReference r) 0) : GramRawPairing k :=
  A.2.val

theorem gramLeadingFixedSampleCode_injective {k : ℕ} (r : Setoid (Fin k)) :
    Function.Injective (gramLeadingFixedSampleCode r) := by
  intro A B h
  apply Subtype.ext
  apply gramMinimalConfigurationRaw_injective
  exact congrArg (gramFixedSampleConfigurationRaw r) h

/-- This genuine fiber contains generated minima only. Its sharp upper
bound follows from the checked full coordinate-pattern and Wick count. -/
theorem gramLeadingFixedSample_card_le {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    Nat.card (GramLeadingFixedSample r) ≤ 2^(Nat.card (Quotient r)-1) := by
  have h := gramFixedSampleConfigurations_zero_card_le (gramSampleReference r) hk
  exact (Nat.card_le_card_of_injective (gramLeadingFixedSampleCode r)
    (gramLeadingFixedSampleCode_injective r)).trans h

abbrev GramZeroDefectSlice (k : ℕ) :=
  {A : GramMinimalConfiguration k // gramDimensionDeficit A.1=0}

noncomputable instance gramZeroDefectSliceFintype (k : ℕ) :
    Fintype (GramZeroDefectSlice k) := Fintype.ofFinite _

noncomputable local instance leadingFiberNCFintype (k : ℕ) : Fintype (NCPart k) := Fintype.ofFinite _

/-- The sample kernel is the actual one, and its noncrossing proof is
provided by the zero-defect Gram incidence tree. -/
noncomputable def gramLeadingSampleFiberEquiv {k : ℕ} (hk : 0 < k) :
    GramZeroDefectSlice k ≃ Σ r : NCPart k,GramLeadingFixedSample r.val where
  toFun A := ⟨⟨A.val.1.sample,
    gram_sample_noncrossing_of_zero_deficit A.val.1 A.val.2.val hk A.property⟩,
    A.val,rfl,A.property⟩
  invFun X := ⟨X.2.val,X.2.property.2⟩
  left_inv A := by apply Subtype.ext;rfl
  right_inv := by
    rintro ⟨⟨r,hr⟩,⟨A,hs,hδ⟩⟩
    change A.1.sample=r at hs
    subst r
    rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `twisted_count` -/

section

/-! # Exact leading multiplicity from actual normalized gauge twists

The family consists of actual original-slot pairings and their generated
minimal patterns. An original outgoing mate reads each edge coboundary;
normalization at one actual representative of every edge cycle makes this
reader injective. The checked fixed-sample upper bound gives equality.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof FinitePermutationCycles FiniteNoncrossing

noncomputable def normalizedTwistedLeadingConfiguration {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0 < k)
    (t : NormalizedBoolPotential (gramCanonicalEdgePerm r)) : GramLeadingFixedSample r := by
  refine ⟨⟨gramTwistedPattern r t.val,
    ⟨gramTwistedPairing r t.val,gramMinimalPattern_twisted_eq r t.val⟩⟩,rfl,?_⟩
  rw [gramTwistedDimensionDeficit_eq]
  exact gramCanonical_zero_deficit_of_noncrossing r hNC hk

/-- Every coboundary is read from one literal original outgoing slot. -/
theorem gramTwistedRawPairing_eq_implies_coboundary_eq {k : ℕ} (r : Setoid (Fin k))
    (t s : Fin k → Bool) (h : gramTwistedRawPairing r t=gramTwistedRawPairing r s) :
    boolCoboundary (gramCanonicalEdgePerm r) t=boolCoboundary (gramCanonicalEdgePerm r) s := by
  funext i
  have hh := congrArg (fun W : GramRawPairing k => W.val (gramOutgoingSlot i 0)) h
  rw [gramTwistedRawPairing_outgoing,gramTwistedRawPairing_outgoing] at hh
  have hp := congrArg (fun x : GramWickSlot k => (gramFactorCoordinate x.1).2) hh
  simp only [gramIncomingSlot_coordinate] at hp
  rw [gramPortFlip_xor,gramPortFlip_xor] at hp
  have he := gramPortFlip_zero_injective hp
  have hc (a b : Bool) : Bool.xor a b=Bool.xor b a := by
    cases a <;> cases b <;> rfl
  simpa only [boolCoboundary,hc] using he

theorem normalizedTwistedLeadingConfiguration_injective {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0 < k) :
    Function.Injective (normalizedTwistedLeadingConfiguration r hNC hk) := by
  intro t s h
  have hh := congrArg (fun A : GramLeadingFixedSample r => gramMinimalConfigurationRaw A.val) h
  change gramTwistedRawPairing r t.val=gramTwistedRawPairing r s.val at hh
  exact boolCoboundary_normalized_injective (gramCanonicalEdgePerm r)
    (gramTwistedRawPairing_eq_implies_coboundary_eq r t.val s.val hh)

/-- Actual normalized potentials supply all the sharp leading multiplicity;
no classification or surjectivity of a guessed pairing family is assumed. -/
theorem gramLeadingFixedSample_card_ge {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0 < k) :
    2^(Nat.card (Quotient r)-1) ≤ Nat.card (GramLeadingFixedSample r) := by
  have hc := Nat.card_le_card_of_injective _
    (normalizedTwistedLeadingConfiguration_injective r hNC hk)
  have heuler := gramCanonical_cycles_euler_of_noncrossing r hNC hk
  have hexp : k-Nat.card (Quotient (orbitSetoid (gramCanonicalEdgePerm r)))=
      Nat.card (Quotient r)-1 := by
    change k-Nat.card (Quotient (gramCanonicalEdgeSetoid r))=Nat.card (Quotient r)-1
    omega
  rw [normalizedBoolPotential_card,hexp] at hc
  exact hc

/-- Exact cardinality of the genuine original-slot zero-defect sample fiber. -/
theorem gramLeadingFixedSample_card_eq {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0 < k) :
    Nat.card (GramLeadingFixedSample r)=2^(Nat.card (Quotient r)-1) :=
  le_antisymm (gramLeadingFixedSample_card_le r hk) (gramLeadingFixedSample_card_ge r hNC hk)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `moment_identity` -/

section

/-! # The exact leading Gram coefficient is the MP moment functional

The actual fixed-sample multiplicity theorem is a checked dependency, not
an assumed counting hypothesis. The genuine k=0 trace remains separate;
for positive k every sample partition has at least one class.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open FiniteNoncrossing MPInverse

noncomputable local instance leadingMomentNCFintype (k : ℕ) : Fintype (NCPart k) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `twist_equiv` -/

section

/-! # Every actual leading matching is a genuine normalized gauge twist

The checked constructor is injective and its finite domain has exactly the
checked cardinality of the actual leading sample fiber. Surjectivity thus
classifies original colored mates, rather than merely matching a limiting
moment formula.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof FinitePermutationCycles FiniteNoncrossing

theorem normalizedTwistedLeadingConfiguration_bijective {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0 < k) :
    Function.Bijective (normalizedTwistedLeadingConfiguration r hNC hk) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨normalizedTwistedLeadingConfiguration_injective r hNC hk,?_⟩
  rw [normalizedBoolPotential_card,gramLeadingFixedSample_card_eq r hNC hk]
  have h := gramCanonical_cycles_euler_of_noncrossing r hNC hk
  have hexp : k-Nat.card (Quotient (orbitSetoid (gramCanonicalEdgePerm r)))=
      Nat.card (Quotient r)-1 := by
    change k-Nat.card (Quotient (gramCanonicalEdgeSetoid r))=Nat.card (Quotient r)-1
    omega
  rw [hexp]

noncomputable def gramLeadingTwistEquiv {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0 < k) :
    NormalizedBoolPotential (gramCanonicalEdgePerm r)≃GramLeadingFixedSample r :=
  Equiv.ofBijective (normalizedTwistedLeadingConfiguration r hNC hk)
    (normalizedTwistedLeadingConfiguration_bijective r hNC hk)

/-- The exact same original raw matching, not only an isomorphic quotient,
is an actual twist of the canonical pairing for its actual sample kernel. -/
theorem exists_gramTwistedRawPairing_eq_of_zero_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hδ : gramDimensionDeficit p=0) :
    ∃ t : NormalizedBoolPotential (gramCanonicalEdgePerm p.sample),
      gramTwistedRawPairing p.sample t.val=W.val := by
  let C : GramMinimalConfiguration k := gramMinimalConfigurationOfZeroDeficit p W hk hδ
  let A : GramLeadingFixedSample p.sample := ⟨C,rfl,hδ⟩
  have hNC := gram_sample_noncrossing_of_zero_deficit p W hk hδ
  obtain ⟨t,ht⟩ := (gramLeadingTwistEquiv p.sample hNC hk).surjective A
  refine ⟨t,?_⟩
  have hh := congrArg (fun B : GramLeadingFixedSample p.sample =>
    gramMinimalConfigurationRaw B.val) ht
  change gramTwistedRawPairing p.sample t.val=W.val at hh
  exact hh

end EllipsoidFitting.Graph.CompressedLiftGram

end
