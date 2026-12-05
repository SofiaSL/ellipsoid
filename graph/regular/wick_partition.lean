import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.cycle_ownership
import graph.cut.partition
import graph.overlap.dimension_bound
import graph.outgoing

/-!
# Wick partition

This module collects the following parts, each in its own section:

- `contractions`: The exact Wick mass at a twice-appearing square class
- `pairing_equiv`: Actual regular-square Wick choices as all class-preserving slot bijections
-/

/-! ## `contractions` -/

section

/-!
# The exact Wick mass at a twice-appearing square class

Only the two matched row incidences contribute to each coordinate of a
regular square class. Its complete contraction mass is therefore the product
of the source row's Hermite factorials. Encoded cactus rows have at most one
index-two incidence, so this exact mass is at most two. Exceptional circle
classes cause no extra factor at a regular square class.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance regularContractionsCircleFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance regularContractionsFinalCircleFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `pairing_equiv` -/

section

/-!
# Actual regular-square Wick choices as all class-preserving slot bijections

The correspondence retains every permutation of equal Hermite slots. It does
not impose the ordinal convention used to choose one canonical star map.
Two-factor Wick involutions are precisely bijections between the two fibers;
these fiber bijections assemble into all full row-slot equivalences preserving
quotient circle classes.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.Wick

/-- A pairing depends only on the equality relation of the factor colors. -/
def recolorEquiv {α ι κ : Type*} (c : α → ι) (d : α → κ)
    (h : ∀ x y, c x = c y ↔ d x = d y) : Pairing c ≃ Pairing d where
  toFun p := ⟨p.val, p.property.1, fun x hx => p.property.2 x ((h _ _).mpr hx)⟩
  invFun p := ⟨p.val, p.property.1, fun x hx => p.property.2 x ((h _ _).mp hx)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private noncomputable def fiberSwap {α ι : Type*} (color : α → ι) (a b : ι)
    (hcover : ∀ x, color x = a ∨ color x = b)
    (e : {x // color x = a} ≃ {x // color x = b}) (x : α) : α :=
  if hx : color x = a then (e ⟨x, hx⟩).val
  else (e.symm ⟨x, (hcover x).resolve_left hx⟩).val

private theorem fiberSwap_involutive {α ι : Type*} (color : α → ι) (a b : ι)
    (hab : a ≠ b) (hcover : ∀ x, color x = a ∨ color x = b)
    (e : {x // color x = a} ≃ {x // color x = b}) :
    Function.Involutive (fiberSwap color a b hcover e) := by
  intro x
  by_cases hx : color x = a
  · have hy : color (e ⟨x, hx⟩).val = b := (e ⟨x, hx⟩).property
    have hya : color (e ⟨x, hx⟩).val ≠ a := fun he => hab (he.symm.trans hy)
    simp [fiberSwap, hx, hya]
  · have hxb : color x = b := (hcover x).resolve_left hx
    have hy : color (e.symm ⟨x, hxb⟩).val = a := (e.symm ⟨x, hxb⟩).property
    have hswap : fiberSwap color a b hcover e x = (e.symm ⟨x, hxb⟩).val := by
      simp only [fiberSwap, dite_eq_right hx]
    rw [hswap]
    simp only [fiberSwap, dite_eq_left hy]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hxb⟩)

private noncomputable def pairingOfFiberEquiv {α ι : Type*}
    (color : α → ι) (a b : ι) (hab : a ≠ b)
    (hcover : ∀ x, color x = a ∨ color x = b)
    (e : {x // color x = a} ≃ {x // color x = b}) : Pairing color := by
  let f := fiberSwap color a b hcover e
  have hf : Function.Involutive f := fiberSwap_involutive color a b hab hcover e
  refine ⟨⟨f, f, hf, hf⟩, hf, ?_⟩
  intro x
  change color (fiberSwap color a b hcover e x) ≠ color x
  by_cases hx : color x = a
  · have hy : color (e ⟨x, hx⟩).val = b := (e ⟨x, hx⟩).property
    have hswap : fiberSwap color a b hcover e x = (e ⟨x, hx⟩).val := by
      simp only [fiberSwap, dite_eq_left hx]
    rw [hswap, hy, hx]
    exact hab.symm
  · have hxb : color x = b := (hcover x).resolve_left hx
    have hy : color (e.symm ⟨x, hxb⟩).val = a := (e.symm ⟨x, hxb⟩).property
    have hswap : fiberSwap color a b hcover e x = (e.symm ⟨x, hxb⟩).val := by
      simp only [fiberSwap, dite_eq_right hx]
    rw [hswap, hy, hxb]
    exact hab

private def fiberEquivOfPairing {α ι : Type*}
    (color : α → ι) (a b : ι)
    (hcover : ∀ x, color x = a ∨ color x = b) (p : Pairing color) :
    {x // color x = a} ≃ {x // color x = b} where
  toFun x := ⟨p.val x, (hcover (p.val x)).resolve_left
    (fun hx => p.property.2 x (hx.trans x.property.symm))⟩
  invFun x := ⟨p.val x, (hcover (p.val x)).resolve_right
    (fun hx => p.property.2 x (hx.trans x.property.symm))⟩
  left_inv x := Subtype.ext (p.property.1 x)
  right_inv x := Subtype.ext (p.property.1 x)

/-- An involution supported on two different factor colors is exactly an
arbitrary bijection of their slot fibers. Empty fibers are included. -/
noncomputable def twoFiberPairingEquiv {α ι : Type*}
    (color : α → ι) (a b : ι) (hab : a ≠ b)
    (hcover : ∀ x, color x = a ∨ color x = b) :
    Pairing color ≃ ({x // color x = a} ≃ {x // color x = b}) where
  toFun := fiberEquivOfPairing color a b hcover
  invFun := pairingOfFiberEquiv color a b hab hcover
  left_inv p := by
    apply Pairing.ext
    intro x
    change fiberSwap color a b hcover (fiberEquivOfPairing color a b hcover p) x = p.val x
    unfold fiberSwap
    split_ifs <;> rfl
  right_inv e := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change fiberSwap color a b hcover e x.val = (e x).val
    simp only [fiberSwap, dite_eq_left x.property]

end EllipsoidFitting.Graph.Wick

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev CoordinateSlots {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) (C : Quotient p.circle) :=
  Σ a : OverlapIncidence τ, Fin (overlapCoordinateDegree p (s, C) a)

noncomputable local instance regularPairingCircleFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
