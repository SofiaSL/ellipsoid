import graph.vertical.initial.row.deficit
import graph.minimal
import graph.finite.surjection_anchors
import graph.finite.setoid

/-!
# Weight bound

This module collects the following parts, each in its own section:

- `pattern`: Genuine root/source overlap patterns for initial vertical collisions
- `extensions`: Sparse excess encodings for genuine rooted patterns
- `weight_bound`: Actual normalized rooted-pattern label weights
-/

/-! ## `pattern` -/

section

/-! # Genuine root/source overlap patterns for initial vertical collisions

Source rows and circles remain injective within each original source. The
separate root row and two outer ports may coincide with source vertices.
Original Hermite factor colors are retained on their active slots.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof

abbrev CircleOccurrence {K : ℕ} (τ : Fin K → FramedShape) :=
  Σ b : Fin K,Fin ((τ b).interior+2) ⊕ Fin 2

def sourceCircle {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K)
    (u : Fin ((τ b).interior+2)) : CircleOccurrence τ := ⟨b,Sum.inl u⟩

def outerCircle {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K)
    (u : Fin 2) : CircleOccurrence τ := ⟨b,Sum.inr u⟩

def rootCircle (τ : FramedShape) : Fin 4 → Fin (τ.interior+2) ⊕ Fin 2 :=
  ![Sum.inr 0,Sum.inr 1,Sum.inl τ.toShape.left,Sum.inl τ.toShape.right]

def factorCircle {K : ℕ} (τ : Fin K → FramedShape) : CopyFactor τ → CircleOccurrence τ :=
  fun x => match x.2 with
  | Sum.inl y => sourceCircle τ x.1 y.2
  | Sum.inr u => ⟨x.1,rootCircle (τ x.1) u⟩

def circleLabel {K d : ℕ} (τ : Fin K → FramedShape)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d) :
    CircleOccurrence τ → Fin d := fun x => match x.2 with
  | Sum.inl u => c x.1 u
  | Sum.inr u => ![i x.1,j x.1] u

/-- The constraints of a rooted pattern: source rows and source circles are injective within each
copy, the two outer ports of a copy are distinct, and each copy's outgoing port is the next copy's
incoming port. Unlike an overlap pattern on the whole wrapped shape, the root is not required to be
distinct from the source. -/
def rootedConstraints {K : ℕ} (τ : Fin K → FramedShape) :
    GraphMatrix.OverlapConstraints (RowOccurrence τ) (CircleOccurrence τ) where
  squareDistinct x y := ∃ b u v, u ≠ v ∧ x = Sum.inl ⟨b,u⟩ ∧ y = Sum.inl ⟨b,v⟩
  circleDistinct x y := (∃ b u v, u ≠ v ∧ x = sourceCircle τ b u ∧ y = sourceCircle τ b v) ∨
    ∃ b, x = outerCircle τ b 0 ∧ y = outerCircle τ b 1
  squareGlue _ _ := False
  circleGlue x y := ∃ b, x = outerCircle τ b 1 ∧ y = outerCircle τ (nextIndex b) 0

/-- A rooted overlap pattern. Both outer entry ports are retained. -/
abbrev Pattern {K : ℕ} (τ : Fin K → FramedShape) := GraphMatrix.OverlapPattern (rootedConstraints τ)

namespace Pattern
variable {K : ℕ} {τ : Fin K → FramedShape}

theorem source_square_injective (p : Pattern τ) (b : Fin K) (u v : Fin (τ b).squares)
    (h : p.square.r (Sum.inl ⟨b,u⟩) (Sum.inl ⟨b,v⟩)) : u=v :=
  by_contra fun huv => p.square_distinct _ _ ⟨b,u,v,huv,rfl,rfl⟩ h

theorem source_circle_injective (p : Pattern τ) (b : Fin K) (u v : Fin ((τ b).interior+2))
    (h : p.circle.r (sourceCircle τ b u) (sourceCircle τ b v)) : u=v :=
  by_contra fun huv => p.circle_distinct _ _ (Or.inl ⟨b,u,v,huv,rfl,rfl⟩) h

theorem outer_distinct (p : Pattern τ) (b : Fin K) :
    ¬p.circle.r (outerCircle τ b 0) (outerCircle τ b 1) :=
  p.circle_distinct _ _ (Or.inr ⟨b,rfl,rfl⟩)

theorem trace_boundary (p : Pattern τ) (b : Fin K) :
    p.circle.r (outerCircle τ b 1) (outerCircle τ (nextIndex b) 0) :=
  p.circle_glue _ _ ⟨b,rfl,rfl⟩

theorem ext {p q : Pattern τ} (hs : p.square=q.square) (hc : p.circle=q.circle) : p=q :=
  GraphMatrix.OverlapPattern.ext hs hc

end Pattern

/-- Active Hermite factors retain their exact original color. Coordinate
classes only constrain mate endpoints; they do not merge factor colors. -/
def coordinateClass {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (x : CopyFactor τ) : Quotient p.square × Quotient p.circle :=
  (Quotient.mk p.square (factorRow τ x),Quotient.mk p.circle (factorCircle τ x))

abbrev Pairing {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5) :=
  {P : Wick.Pairing (fun x : GlobalSlots (copyDegree τ k) => x.1) //
    Wick.PreservesPartition (fun x : GlobalSlots (copyDegree τ k) => coordinateClass p x.1) P}

noncomputable def dimensionDeficit {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) : ℤ :=
  1+2*(∑ b : Fin K,((τ b).squares+1) : ℕ)-
    2*(Nat.card (Quotient p.square) : ℤ)-(Nat.card (Quotient p.circle) : ℤ)

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `extensions` -/

section

/-! # Sparse excess encodings for genuine rooted patterns

Only identifications above a fixed rooted pattern are encoded. The same
sparse anchor record recovers both rooted setoids while preserving the
original source-injectivity and outer-port record fields.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open OriginalEstimatesProof

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `weight_bound` -/

section

/-! # Actual normalized rooted-pattern label weights

The two injective class-label multiplicities are bounded by powers of their
literal label pools. Exact dimension arithmetic then retains the signed
integer deficit; no lower bound on this deficit is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick

end EllipsoidFitting.Graph.InitialRootedWick

end
