import graph.vertical.root.pair.free.interval_label_coordinates
import graph.offdiag.gram.rooted.local_word_family

/-!
# Interval local pattern

Exact independent rooted forest factor of a mixed interval
-/

/-! ## `interval_rooted_family` -/

section

/-! # Exact independent rooted forest factor of a mixed interval

The shared root has its value supplied by the actual shorter word. Every
other local generated sample class is arbitrary, and local proper circle
labels are independent of all retained labels. The resulting finite
factor is the genuine rooted leading Gram weight, with no depletion or
power-basis approximation.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {t d m : ℕ}
namespace FreeInterval

abbrev RootedIntervalLabels (g : GramWickPattern t) (W : GramPatternPairing g) (ht : 0 < t)
    (d m : ℕ) :=
  ({R : Quotient g.sample // R ≠ localRowRoot g ht} → Fin m) ×
    GramGeneratedCoordinateClassLabels W.val d

section Family
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0 < t)

theorem rootedIntervalLabels_card (hδ : gramDimensionDeficit g=0) :
    Nat.card (RootedIntervalLabels g W ht d m)=Nat.card (GramRootedGeneratedClassLabels W.val ht d m) := by
  have hs : gramSampleSetoid W.val=g.sample:=
    congrArg GramWickPattern.sample (gramMinimalPattern_eq_of_zero_deficit g W ht hδ)
  rw [gramRootedGeneratedClassLabels_card]
  rw [RootedIntervalLabels,Nat.card_prod,Nat.card_fun,Nat.card_fin,natCard_ne_point,hs]

end Family

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
