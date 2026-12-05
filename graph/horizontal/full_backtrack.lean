import graph.horizontal.join

/-!
# Full backtrack

Actual isolated full-backtrack products
-/

/-! ## `full_backtrack` -/

section

/-!
# Actual isolated full-backtrack products

A backtrack is witnessed by a boundary-reversing graph isomorphism and
literal agreement of both vertex-label maps. This is a property of the
original pair labels, not an additional counted orientation. Its complete
Hermite factor product is exactly a square, times the untouched tail when
present. No Gaussian constant extraction or small-error bound is assumed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

theorem labelingWeight_eq_of_labels {τ μ : BipartiteShape} (e : Iso τ μ) {d m : ℕ}
    (v : Fin m → Fin d → ℝ)
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin μ.squares ↪ Fin m) (c' : Fin μ.circles ↪ Fin d)
    (hs : ∀ a, s a=s' (e.square a)) (hc : ∀ b, c b=c' (e.circle b)) :
    τ.labelingWeight v s c = μ.labelingWeight v s' c' := by
  unfold BipartiteShape.labelingWeight
  apply Fintype.prod_equiv e.square
  intro a
  apply Fintype.prod_equiv e.circle
  intro b
  rw [e.edge,hs a,hc b]

/-- All source labels coincide with one reversed full target graph. The
isomorphism is an existential witness, not a separately counted code field. -/
def PairLabeling.Backtracks {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) : Prop :=
  ∃ e : Iso τ.toShape.transpose μ.toShape,
    (∀ a, L.leftSquare a=L.rightSquare (e.square a)) ∧
      (∀ b, L.leftCircle b=L.rightCircle (e.circle b))

theorem PairLabeling.backtracks_outer_eq {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) (h : L.Backtracks) :
    L.leftCircle τ.toShape.left = L.rightCircle μ.toShape.right := by
  obtain ⟨e,hs,hc⟩ := h
  have hh := hc τ.toShape.left
  change L.leftCircle τ.toShape.left = L.rightCircle (e.circle τ.toShape.transpose.right) at hh
  rw [e.right] at hh
  exact hh

theorem PairLabeling.backtracks_not_fresh {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) (hτ : 0<τ.squares) (h : L.Backtracks) : ¬L.Fresh := by
  obtain ⟨e,hs,hc⟩ := h
  intro hf
  let a : Fin τ.toShape.squares := ⟨0,hτ⟩
  exact hf.1 a (e.square a) (hs a)

/-- The original factor product of an isolated full backtrack is the exact
square of the target's actual injective-label Hermite product. -/
theorem PairLabeling.backtracks_weight_eq_square {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) (h : L.Backtracks) (v : Fin m → Fin d → ℝ) :
    L.weight v = (μ.toShape.labelingWeight v L.rightSquare L.rightCircle)^2 := by
  obtain ⟨e,hs,hc⟩ := h
  have hh := labelingWeight_eq_of_labels e v L.leftSquare L.leftCircle
    L.rightSquare L.rightCircle hs hc
  change τ.toShape.labelingWeight v L.leftSquare L.leftCircle =
    μ.toShape.labelingWeight v L.rightSquare L.rightCircle at hh
  unfold PairLabeling.weight
  rw [hh,pow_two]

/-- A full backtrack against the first actual piece of a longer joined
chain. No condition is imposed on the tail's graph type. -/
def PairLabeling.BacktracksFirst {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) : Prop :=
  ∃ e : Iso τ.toShape.transpose μ.toShape,
    (∀ a, L.leftSquare a=L.rightSquare ((joinLeftEmbedding μ ν).square (e.square a))) ∧
      (∀ b, L.leftCircle b=L.rightCircle ((joinLeftEmbedding μ ν).circle (e.circle b)))

theorem PairLabeling.backtracksFirst_outer_eq_tail_left {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (h : L.BacktracksFirst) :
    L.leftCircle τ.toShape.left =
      L.rightCircle ((joinRightEmbedding μ ν).circle ν.toShape.left) := by
  obtain ⟨e,hs,hc⟩ := h
  have hh := hc τ.toShape.left
  change L.leftCircle τ.toShape.left =
    L.rightCircle ((joinLeftEmbedding μ ν).circle (e.circle τ.toShape.transpose.right)) at hh
  rw [e.right] at hh
  exact hh

theorem PairLabeling.backtracksFirst_not_fresh {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (hτ : 0<τ.squares)
    (h : L.BacktracksFirst) : ¬L.Fresh := by
  obtain ⟨e,hs,hc⟩ := h
  intro hf
  let a : Fin τ.toShape.squares := ⟨0,hτ⟩
  exact hf.1 a ((joinLeftEmbedding μ ν).square (e.square a)) (hs a)

/-- Full-backtrack extraction leaves precisely the original target-piece
Hermite square multiplied by the untouched original tail weight. -/
theorem PairLabeling.backtracksFirst_weight_eq_square_mul_tail
    {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (h : L.BacktracksFirst)
    (v : Fin m → Fin d → ℝ) :
    L.weight v =
      (μ.toShape.labelingWeight v ((joinLeftEmbedding μ ν).square.trans L.rightSquare)
        ((joinLeftEmbedding μ ν).circle.trans L.rightCircle))^2 *
      ν.toShape.labelingWeight v ((joinRightEmbedding μ ν).square.trans L.rightSquare)
        ((joinRightEmbedding μ ν).circle.trans L.rightCircle) := by
  obtain ⟨e,hs,hc⟩ := h
  have hh := labelingWeight_eq_of_labels e v L.leftSquare L.leftCircle
    ((joinLeftEmbedding μ ν).square.trans L.rightSquare)
    ((joinLeftEmbedding μ ν).circle.trans L.rightCircle) hs hc
  change τ.toShape.labelingWeight v L.leftSquare L.leftCircle =
    μ.toShape.labelingWeight v ((joinLeftEmbedding μ ν).square.trans L.rightSquare)
      ((joinLeftEmbedding μ ν).circle.trans L.rightCircle) at hh
  unfold PairLabeling.weight
  rw [labelingWeight_join,hh]
  ring

end EllipsoidFitting.Graph.HorizontalJoin

end
