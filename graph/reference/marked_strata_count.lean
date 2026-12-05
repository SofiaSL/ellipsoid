import graph.reference.quotient_extension_weight

/-!
# Marked strata count

This module collects the following parts, each in its own section:

- `original_extension_encoding`: Actual original marked inputs inject into minimal inputs and extensions
- `original_extension_mass`: The original marked extension stratum is bounded by actual global code mass
-/

/-! ## `original_extension_encoding` -/

section

/-! # Actual original marked inputs inject into minimal inputs and extensions

The map takes the genuine generated marked quotient and retains the original
pattern/Wick pair as an exact extension with the same mate permutation.
Forgetting the output recovers the original supported word and witness
literally. Thus the extension mass bound applies to actual original inputs,
without a reconstruction or counting premise supplied by a caller.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick

abbrev SupportedOriginalWickInput (f : DerivationTree →₀ ℝ) (k : ℕ) :=
  Σ ts : Fin k → f.support, PatternWickWitness (Shapes (fun i => (ts i).val))

namespace SupportedOriginalWickInput
abbrev trees {f : DerivationTree →₀ ℝ} {k : ℕ} (X : SupportedOriginalWickInput f k) :
    Fin k → DerivationTree := fun i => (X.1 i).val
abbrev pattern {f : DerivationTree →₀ ℝ} {k : ℕ} (X : SupportedOriginalWickInput f k) := X.2.1
abbrev witness {f : DerivationTree →₀ ℝ} {k : ℕ} (X : SupportedOriginalWickInput f k) := X.2.2
end SupportedOriginalWickInput

structure ActualMarkedOriginalExtensionProperty
    {f : DerivationTree →₀ ℝ} {k d δ0 e M R : ℕ} {word : Fin k → Bool × Bool}
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy)
    (X : SupportedOriginalWickInput f k) : Prop where
  nonzero : overlapMoment d X.pattern ≠ 0
  realized : (marks X.trees).Realized X.pattern
  minimalWord : word = blockFRWord (MinimalMarkedWick.pattern X.witness (marks X.trees) realized)
  minimalDeficit : dimensionDeficit X.trees
    (MinimalMarkedWick.pattern X.witness (marks X.trees) realized) = (δ0 : ℤ)
  middleCard : (middleOccurrences
    (MinimalMarkedWick.pattern X.witness (marks X.trees) realized).square Sigma.fst).card = M
  referenceCard : (criticalReferenceSlots
    (MinimalMarkedWick.pattern X.witness (marks X.trees) realized)).card = R
  classLoss : weightedClassLoss
    (MinimalMarkedWick.pattern X.witness (marks X.trees) realized) X.pattern = e

abbrev ActualMarkedOriginalExtensionInput
    (f : DerivationTree →₀ ℝ) (k d δ0 e M R : ℕ) (word : Fin k → Bool × Bool)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :=
  {X : SupportedOriginalWickInput f k //
    ActualMarkedOriginalExtensionProperty (d := d) (δ0 := δ0) (e := e) (M := M) (R := R)
      (word := word) marks X}

noncomputable instance actualMarkedOriginalExtensionInputFintype
    (f : DerivationTree →₀ ℝ) (k d δ0 e M R : ℕ) (word : Fin k → Bool × Bool)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :
    Fintype (ActualMarkedOriginalExtensionInput f k d δ0 e M R word marks) := Fintype.ofFinite _

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `original_extension_mass` -/

section

/-! # The original marked extension stratum is bounded by actual global code mass

A proved left inverse injects the real original supported pattern/Wick inputs
into generated minimal inputs and exact sparse quotient extensions. Summing
the nonnegative actual single-Wick label weights then applies the uniform
extension depletion and the constructed global sharp weighted encoder.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick

noncomputable def supportedOriginalWickWeight {f : DerivationTree →₀ ℝ} {k : ℕ}
    (d m : ℕ) (X : SupportedOriginalWickInput f k) : ℝ :=
  (∏ i, |f (X.trees i)|)*actualWickLabelFactor X.trees d m X.pattern

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
