import refactor.graph_matrices.partition
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Overlap patterns

An overlap pattern of a family of vertex occurrences records which occurrences receive the same
label. It is a pair of equivalence relations, one on the square (sample) occurrences `X` and one on
the circle (coordinate) occurrences `Y`, subject to constraints:

* pairs that must stay distinct (labelings are injective within a copy);
* pairs that must be identified (a product or trace glues boundaries).

A labeling assigns labels to the occurrences under the same constraints. Every labeling is uniquely
its overlap pattern together with an injective label of each class (`classLabelingEquiv`). So a sum
over labelings is a sum over patterns of sums over injective class labels
(`sum_overlapLabelings`), and a sum of a function of the pattern alone picks up two descending
factorials (`sum_overlapLabelings_pattern`).

For a shape, a sum over the constrained labelings of its vertices of the boundary-indicated weight
is the sum over patterns of the graph matrices of the quotient shapes
(`Shape.sum_overlapLabelings_matrix`). This is the engine behind the product and trace identities.
-/

open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

/-- The constraints of an overlap pattern on square occurrences `X` and circle occurrences `Y`. -/
structure OverlapConstraints (X Y : Type*) where
  /-- Square occurrences that must receive different labels. -/
  squareDistinct : X → X → Prop
  /-- Circle occurrences that must receive different labels. -/
  circleDistinct : Y → Y → Prop
  /-- Square occurrences that must receive the same label. -/
  squareGlue : X → X → Prop
  /-- Circle occurrences that must receive the same label. -/
  circleGlue : Y → Y → Prop

variable {X Y : Type*} (D : OverlapConstraints X Y)

/-- An overlap pattern: which square and which circle occurrences share a label. -/
structure OverlapPattern where
  square : Setoid X
  circle : Setoid Y
  square_distinct : ∀ x y, D.squareDistinct x y → ¬square.r x y
  circle_distinct : ∀ x y, D.circleDistinct x y → ¬circle.r x y
  square_glue : ∀ x y, D.squareGlue x y → square.r x y
  circle_glue : ∀ x y, D.circleGlue x y → circle.r x y

/-- A labeling of the occurrences with `m` square labels and `d` circle labels. -/
structure OverlapLabeling (d m : ℕ) where
  square : X → Fin m
  circle : Y → Fin d
  square_distinct : ∀ x y, D.squareDistinct x y → square x ≠ square y
  circle_distinct : ∀ x y, D.circleDistinct x y → circle x ≠ circle y
  square_glue : ∀ x y, D.squareGlue x y → square x = square y
  circle_glue : ∀ x y, D.circleGlue x y → circle x = circle y

variable {D}

theorem OverlapPattern.ext {p q : OverlapPattern D} (hs : p.square = q.square)
    (hc : p.circle = q.circle) : p = q := by
  cases p; cases q; cases hs; cases hc; rfl

theorem OverlapLabeling.ext {d m : ℕ} {l r : OverlapLabeling D d m}
    (hs : l.square = r.square) (hc : l.circle = r.circle) : l = r := by
  cases l; cases r; cases hs; cases hc; rfl

instance OverlapPattern.finite [Finite X] [Finite Y] : Finite (OverlapPattern D) :=
  Finite.of_injective (fun p : OverlapPattern D => (p.square, p.circle))
    fun _ _ h => OverlapPattern.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance [Finite X] [Finite Y] : Fintype (OverlapPattern D) := Fintype.ofFinite _

instance OverlapLabeling.finite [Finite X] [Finite Y] (d m : ℕ) : Finite (OverlapLabeling D d m) :=
  Finite.of_injective (fun l : OverlapLabeling D d m => (l.square, l.circle))
    fun _ _ h => OverlapLabeling.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance [Finite X] [Finite Y] (d m : ℕ) : Fintype (OverlapLabeling D d m) :=
  Fintype.ofFinite _

/-- The overlap pattern of a labeling: occurrences are identified when their labels agree. -/
def OverlapLabeling.pattern {d m : ℕ} (l : OverlapLabeling D d m) : OverlapPattern D where
  square := Setoid.ker l.square
  circle := Setoid.ker l.circle
  square_distinct x y h := l.square_distinct x y h
  circle_distinct x y h := l.circle_distinct x y h
  square_glue x y h := l.square_glue x y h
  circle_glue x y h := l.circle_glue x y h

/-- The labeling of a pattern with an injective label of each class. -/
def OverlapPattern.ofClassLabels {d m : ℕ} (p : OverlapPattern D)
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d) : OverlapLabeling D d m where
  square x := s (Quotient.mk p.square x)
  circle y := c (Quotient.mk p.circle y)
  square_distinct x y h he := p.square_distinct x y h (Quotient.exact (s.injective he))
  circle_distinct x y h he := p.circle_distinct x y h (Quotient.exact (c.injective he))
  square_glue x y h := congrArg s (Quotient.sound (p.square_glue x y h))
  circle_glue x y h := congrArg c (Quotient.sound (p.circle_glue x y h))

@[simp] theorem OverlapPattern.ofClassLabels_pattern {d m : ℕ} (p : OverlapPattern D)
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d) :
    (p.ofClassLabels s c).pattern = p := by
  apply OverlapPattern.ext
  · apply Setoid.ext
    intro a b
    change (s (Quotient.mk p.square a) = s (Quotient.mk p.square b)) ↔ p.square.r a b
    rw [s.injective.eq_iff, Quotient.eq]
  · apply Setoid.ext
    intro a b
    change (c (Quotient.mk p.circle a) = c (Quotient.mk p.circle b)) ↔ p.circle.r a b
    rw [c.injective.eq_iff, Quotient.eq]

variable (D) in
/-- Each labeling is uniquely its overlap pattern together with an injective label of each square
and circle class. -/
noncomputable def classLabelingEquiv (d m : ℕ) :
    (Σ p : OverlapPattern D, (Quotient p.square ↪ Fin m) × (Quotient p.circle ↪ Fin d)) ≃
      OverlapLabeling D d m :=
  Equiv.ofBijective (fun l => l.1.ofClassLabels l.2.1 l.2.2) (by
    constructor
    · intro x y h
      rcases x with ⟨p, s, c⟩
      rcases y with ⟨q, s', c'⟩
      have hp : p = q := by
        have he := congrArg OverlapLabeling.pattern h
        simpa only [OverlapPattern.ofClassLabels_pattern] using he
      cases hp
      have hs : s = s' := by
        apply Function.Embedding.ext
        intro a
        induction a using Quotient.inductionOn with
        | h a => exact congrFun (congrArg OverlapLabeling.square h) a
      have hc : c = c' := by
        apply Function.Embedding.ext
        intro a
        induction a using Quotient.inductionOn with
        | h a => exact congrFun (congrArg OverlapLabeling.circle h) a
      cases hs
      cases hc
      rfl
    · intro l
      refine ⟨⟨l.pattern, ⟨Setoid.kerLift l.square, Setoid.kerLift_injective _⟩,
        ⟨Setoid.kerLift l.circle, Setoid.kerLift_injective _⟩⟩, ?_⟩
      exact OverlapLabeling.ext rfl rfl)

noncomputable instance overlapClassFintype {α : Type*} [Finite α] (r : Setoid α) :
    Fintype (Quotient r) := Fintype.ofFinite _

noncomputable instance overlapClassDecEq {α : Type*} (r : Setoid α) : DecidableEq (Quotient r) :=
  Classical.decEq _

variable (D) in
/-- **Sums over constrained labelings.** A sum over labelings is a sum over overlap patterns of sums
over injective labels of the classes. -/
theorem sum_overlapLabelings [Finite X] [Finite Y] {M : Type*} [AddCommMonoid M] (d m : ℕ)
    (F : (X → Fin m) → (Y → Fin d) → M) :
    (∑ l : OverlapLabeling D d m, F l.square l.circle) =
      ∑ p : OverlapPattern D, ∑ s : Quotient p.square ↪ Fin m, ∑ c : Quotient p.circle ↪ Fin d,
        F (s ∘ Quotient.mk p.square) (c ∘ Quotient.mk p.circle) := by
  rw [← (classLabelingEquiv D d m).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_prod_type]
  rfl

variable (D) in
/-- A sum over labelings of a function of the pattern alone is a sum over patterns, each counted by
the descending factorials of its numbers of square and circle classes. -/
theorem sum_overlapLabelings_pattern [Finite X] [Finite Y] (d m : ℕ) (F : OverlapPattern D → ℝ) :
    (∑ l : OverlapLabeling D d m, F l.pattern) =
      ∑ p : OverlapPattern D, (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * F p := by
  rw [← (classLabelingEquiv D d m).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ x : (Quotient p.square ↪ Fin m) × (Quotient p.circle ↪ Fin d),
    F (p.ofClassLabels x.1 x.2).pattern) = _
  simp only [OverlapPattern.ofClassLabels_pattern, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin,
    Nat.card_eq_fintype_card, Nat.cast_mul]

namespace Shape

variable (τ : Shape) {m d : ℕ}

/-- **Constrained labelings of a shape.** For constraints that make labelings injective within the
shape, the sum over constrained labelings of the boundary-indicated weight is the sum, over overlap
patterns, of the graph matrices of the quotient shapes. -/
theorem sum_overlapLabelings_matrix (E : OverlapConstraints τ.S τ.C) (v : Fin m → Fin d → ℝ)
    (r : τ.L → Label m d) (q : τ.R → Label m d) :
    (∑ l : OverlapLabeling E d m, if τ.leftLabel l.square l.circle = r ∧
        τ.rightLabel l.square l.circle = q then τ.weight v l.square l.circle else 0) =
      ∑ p : OverlapPattern E, (τ.quotient p.square p.circle).matrix v r q := by
  rw [sum_overlapLabelings E d m (fun s c => if τ.leftLabel s c = r ∧ τ.rightLabel s c = q then
    τ.weight v s c else 0)]
  apply Finset.sum_congr rfl
  intro p _
  rw [matrix_quotient_apply]

/-- The total-value version of `sum_overlapLabelings_matrix`. -/
theorem sum_overlapLabelings_value (E : OverlapConstraints τ.S τ.C) (v : Fin m → Fin d → ℝ) :
    (∑ l : OverlapLabeling E d m, τ.weight v l.square l.circle) =
      ∑ p : OverlapPattern E, (τ.quotient p.square p.circle).value v := by
  rw [sum_overlapLabelings E d m (fun s c => τ.weight v s c)]
  apply Finset.sum_congr rfl
  intro p _
  unfold value
  symm
  apply Fintype.sum_equiv (Equiv.refl _)
  intro s
  apply Fintype.sum_equiv (Equiv.refl _)
  intro c
  exact weight_quotient τ p.square p.circle v s c

end Shape

end EllipsoidFitting.GraphMatrix
