import graph.regular.wick_partition
import graph.partial_matching_contraction

/-!
# Actual global Wick witnesses and their Fourier-slot mates

A witness consists of one legal original-incidence pairing at every actual
sample-coordinate class. Its cardinal is exactly `overlapContractionCount`.
The coordinate tag is uniquely determined by an original Fourier slot, so the
coordinate involutions assemble into one permutation of the actual positive
Fourier slots. Mates preserve both vertex classes and lie in different blocks.
No global encoding or counting assumption is introduced.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance overlapWickSquareFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance overlapWickCircleFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- An original Fourier slot; index-zero incidences contribute no elements. -/
abbrev FourierSlotOccurrence {k : ℕ} (τ : Fin k → BipartiteShape) :=
  Σ a : OverlapIncidence τ, Fin ((τ a.1).index a.2.1 a.2.2)

abbrev TaggedCoordinateSlot {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :=
  Σ q : OverlapCoordinate p, CoordinateSlots p q.1 q.2

theorem coordinateSlot_coordinate {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) (a : CoordinateSlots p q.1 q.2) :
    overlapCoordinateOf p a.1 = q := by
  have hh := a.2.isLt
  unfold overlapCoordinateDegree at hh
  split_ifs at hh with he
  · exact he
  · omega

private def coordinateSlotToActual {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) (a : CoordinateSlots p q.1 q.2) :
    FourierSlotOccurrence τ :=
  ⟨a.1, ⟨a.2.val, by
    have hh := a.2.isLt
    unfold overlapCoordinateDegree at hh
    split_ifs at hh
    · exact hh
    · omega⟩⟩

private def taggedSlotToActual {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (a : TaggedCoordinateSlot p) : FourierSlotOccurrence τ :=
  coordinateSlotToActual p a.1 a.2

private theorem taggedSlotToActual_coordinate {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (a : TaggedCoordinateSlot p) :
    overlapCoordinateOf p (taggedSlotToActual p a).1 = a.1 :=
  coordinateSlot_coordinate p a.1 a.2

private theorem taggedSlotToActual_bijective {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Function.Bijective (taggedSlotToActual p) := by
  constructor
  · intro a b hab
    have hq : a.1 = b.1 := (taggedSlotToActual_coordinate p a).symm.trans
      ((congrArg (fun c : FourierSlotOccurrence τ => overlapCoordinateOf p c.1) hab).trans
        (taggedSlotToActual_coordinate p b))
    rcases a with ⟨q, a⟩
    rcases b with ⟨r, b⟩
    change q = r at hq
    subst r
    have hi : a.1 = b.1 :=
      congrArg (fun c : FourierSlotOccurrence τ => c.1) hab
    have hv : a.2.val = b.2.val :=
      congrArg (fun c : FourierSlotOccurrence τ => c.2.val) hab
    rcases a with ⟨a, u⟩
    rcases b with ⟨b, v⟩
    change a = b at hi
    subst b
    have huv : u = v := Fin.ext hv
    exact congrArg (fun x => (⟨q, ⟨a, x⟩⟩ : TaggedCoordinateSlot p)) huv
  · intro a
    let q := overlapCoordinateOf p a.1
    let c : CoordinateSlots p q.1 q.2 := ⟨a.1, ⟨a.2.val, by
      simp [overlapCoordinateDegree, q]⟩⟩
    refine ⟨⟨q, c⟩, ?_⟩
    apply Sigma.ext rfl
    exact heq_of_eq (Fin.ext rfl)

/-- Coordinate-tagged slots are exactly the original positive Fourier slots;
the coordinate tag is not additional combinatorial data. -/
noncomputable def actualCoordinateSlotEquiv {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : TaggedCoordinateSlot p ≃ FourierSlotOccurrence τ :=
  Equiv.ofBijective (taggedSlotToActual p) (taggedSlotToActual_bijective p)

/-- One actual Wick involution at each coordinate class. All factor colors
are the original block incidences, not a relabeled surrogate. -/
abbrev OverlapWickWitness {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :=
  ∀ q : OverlapCoordinate p,
    Wick.Pairing (fun a : CoordinateSlots p q.1 q.2 => a.1)

/-- The witness type counts exactly the contraction multiplicity already used
in the exact Gaussian overlap expansion. -/
theorem overlapWickWitness_card {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Nat.card (OverlapWickWitness p) = overlapContractionCount p := by
  rw [OverlapWickWitness, Nat.card_pi]
  rfl

namespace OverlapWickWitness

/-- The global mate permutation on original Fourier slots. -/
noncomputable def mate {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) :
    Equiv.Perm (FourierSlotOccurrence τ) :=
  (actualCoordinateSlotEquiv p).symm.trans
    ((Equiv.sigmaCongrRight (fun q => (W q).val)).trans (actualCoordinateSlotEquiv p))

@[simp] theorem mate_tagged {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    (q : OverlapCoordinate p) (a : CoordinateSlots p q.1 q.2) :
    W.mate (actualCoordinateSlotEquiv p ⟨q, a⟩) =
      actualCoordinateSlotEquiv p ⟨q, (W q).val a⟩ := by
  change actualCoordinateSlotEquiv p
    ((Equiv.sigmaCongrRight (fun q => (W q).val))
      ((actualCoordinateSlotEquiv p).symm (actualCoordinateSlotEquiv p ⟨q, a⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem mate_involutive {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) : Function.Involutive W.mate := by
  intro a
  obtain ⟨⟨q, a⟩, rfl⟩ := (actualCoordinateSlotEquiv p).surjective a
  rw [mate_tagged, mate_tagged, (W q).property.1 a]

theorem mate_coordinate {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    overlapCoordinateOf p (W.mate a).1 = overlapCoordinateOf p a.1 := by
  obtain ⟨⟨q, a⟩, rfl⟩ := (actualCoordinateSlotEquiv p).surjective a
  rw [mate_tagged]
  exact (taggedSlotToActual_coordinate p ⟨q, (W q).val a⟩).trans
    (taggedSlotToActual_coordinate p ⟨q, a⟩).symm

theorem mate_factor_ne {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    (W.mate a).1 ≠ a.1 := by
  obtain ⟨⟨q, a⟩, rfl⟩ := (actualCoordinateSlotEquiv p).surjective a
  rw [mate_tagged]
  change ((W q).val a).1 ≠ a.1
  exact (W q).property.2 a

private theorem factor_eq_of_coordinate_eq_of_block_eq
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (a b : FourierSlotOccurrence τ)
    (hcoord : overlapCoordinateOf p a.1 = overlapCoordinateOf p b.1)
    (hblock : a.1.1 = b.1.1) : a.1 = b.1 := by
  have hs := congrArg Prod.fst hcoord
  have hc := congrArg Prod.snd hcoord
  rcases a with ⟨⟨i, ⟨u, c⟩⟩, r⟩
  rcases b with ⟨⟨j, ⟨v, e⟩⟩, q⟩
  change i = j at hblock
  subst j
  have huv : u = v := p.square_injective i u v (Quotient.exact hs)
  have hce : c = e := p.circle_injective i c e (Quotient.exact hc)
  subst v
  subst e
  rfl

/-- Within-block injectivity upgrades different incidence colors to different
blocks. An actual Wick mate is always a second block occurrence. -/
theorem mate_block_ne {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    (W.mate a).1.1 ≠ a.1.1 := by
  intro hblock
  exact W.mate_factor_ne a (factor_eq_of_coordinate_eq_of_block_eq p
    (W.mate a) a (W.mate_coordinate a) hblock)

/-- The actual square endpoint class is preserved by every mate. -/
theorem mate_square_class {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    Quotient.mk p.square ⟨(W.mate a).1.1, (W.mate a).1.2.1⟩ =
      Quotient.mk p.square ⟨a.1.1, a.1.2.1⟩ :=
  congrArg Prod.fst (W.mate_coordinate a)

/-- The actual circle endpoint class is preserved by every mate. -/
theorem mate_circle_class {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    Quotient.mk p.circle ⟨(W.mate a).1.1, (W.mate a).1.2.2⟩ =
      Quotient.mk p.circle ⟨a.1.1, a.1.2.2⟩ :=
  congrArg Prod.snd (W.mate_coordinate a)

end OverlapWickWitness
end EllipsoidFitting.Graph.OriginalEstimatesProof
