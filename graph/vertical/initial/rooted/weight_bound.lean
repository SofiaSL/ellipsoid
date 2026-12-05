import graph.vertical.initial.row.deficit
import graph.minimal
import graph.finite.surjection_anchors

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

/-- Unlike an overlap pattern on the whole wrapped shape, the root is not
required to be distinct from the source. Both outer entry ports are retained. -/
structure Pattern {K : ℕ} (τ : Fin K → FramedShape) where
  square : Setoid (RowOccurrence τ)
  circle : Setoid (CircleOccurrence τ)
  source_square_injective : ∀ b u v,
    square.r (Sum.inl ⟨b,u⟩) (Sum.inl ⟨b,v⟩) → u=v
  source_circle_injective : ∀ b u v,
    circle.r (sourceCircle τ b u) (sourceCircle τ b v) → u=v
  outer_distinct : ∀ b,¬circle.r (outerCircle τ b 0) (outerCircle τ b 1)
  trace_boundary : ∀ b,circle.r (outerCircle τ b 1) (outerCircle τ (nextIndex b) 0)

theorem Pattern.ext {K : ℕ} {τ : Fin K → FramedShape} {p q : Pattern τ}
    (hs : p.square=q.square) (hc : p.circle=q.circle) : p=q := by
  cases p
  cases q
  cases hs
  cases hc
  rfl

private instance finiteSetoidRooted (α : Type*) [Finite α] : Finite (Setoid α) := by
  apply Finite.of_injective (fun s : Setoid α => s.r)
  intro s t h
  cases s
  cases t
  cases h
  rfl

private instance finitePattern {K : ℕ} (τ : Fin K → FramedShape) : Finite (Pattern τ) := by
  apply Finite.of_injective (fun p : Pattern τ => (p.square,p.circle))
  intro p q h
  exact Pattern.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance {K : ℕ} (τ : Fin K → FramedShape) : Fintype (Pattern τ) :=
  Fintype.ofFinite _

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

noncomputable local instance rootedExtensionQuotientFintype
    {α : Type*} [Finite α] (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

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

/-- Exact Gaussian normalization for the actual rooted row/circle class
counts, retaining a possibly negative integer dimension deficit. -/
theorem normalized_class_powers_identity {K d m : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hd : 0 < d) :
    (m : ℝ)^Nat.card (Quotient p.square) * (d : ℝ)^Nat.card (Quotient p.circle) *
        (d : ℝ)⁻¹^(2*(∑ b : Fin K,((τ b).squares+1))) =
      ((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient p.square) *
        (d : ℝ)^(1-dimensionDeficit p) := by
  let R := Nat.card (Quotient p.square)
  let C := Nat.card (Quotient p.circle)
  let S := ∑ b : Fin K,((τ b).squares+1)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hmd : (m : ℝ)=((m : ℝ)/(d : ℝ)^2)*(d : ℝ)^2 :=
    (div_mul_cancel₀ (m : ℝ) (pow_ne_zero 2 hdR)).symm
  have hexp : (1-dimensionDeficit p : ℤ)=
      ((2*R+C : ℕ) : ℤ)-((2*S : ℕ) : ℤ) := by
    dsimp only [dimensionDeficit,R,C,S]
    push_cast
    ring
  change (m : ℝ)^R*(d : ℝ)^C*(d : ℝ)⁻¹^(2*S)=
    ((m : ℝ)/(d : ℝ)^2)^R*(d : ℝ)^(1-dimensionDeficit p)
  rw [hexp,zpow_natCast_sub_natCast₀ hdR]
  calc
    (m : ℝ)^R*(d : ℝ)^C*(d : ℝ)⁻¹^(2*S) =
        ((m : ℝ)/(d : ℝ)^2)^R*((d : ℝ)^(2*R+C)/(d : ℝ)^(2*S)) := by
      conv_lhs => rw [hmd,mul_pow,←pow_mul]
      rw [pow_add]
      simp only [div_eq_mul_inv,inv_pow]
      ring
    _ = _ := rfl

end EllipsoidFitting.Graph.InitialRootedWick

end
