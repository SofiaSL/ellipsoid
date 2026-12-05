import graph.middle.gap_budget
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.cycle_ownership
import graph.cut.partition

/-!
# Reuse

This module collects the following parts, each in its own section:

- `reuse_matching`: Exact coordinate matching at an F block's first R reuse
- `reuse_boundary_closure`: A first R reuse touching an outer receiver circle fills the receiver
-/

/-! ## `reuse_matching` -/

section

/-!
# Exact coordinate matching at an F block's first R reuse

A positive source coordinate cannot occur before its F source, between its
source and first reuse, or after its R receiver. Zero-index incidences at the
same two quotient vertices may still occur in intermediate blocks; they are
kept and contribute the constant Hermite factor one. Orthogonality therefore
forces equality of the two actual nonzero Fourier indices. An R first reuse
also contains every active source coordinate, by the partial-reuse separator.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Two-block orthogonality requires exclusivity only of positive incidences.
Other occurrences of the same endpoint classes with index zero contribute one
and do not invalidate the matching conclusion. -/
theorem twoBlock_positive_coordinate_index_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (c : Fin (τ i).circles)
    (b' : Fin (τ j).squares) (c' : Fin (τ j).circles)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (hc : Quotient.mk p.circle ⟨j, c'⟩ = Quotient.mk p.circle ⟨i, c⟩)
    (honly : ∀ t a e, 0 < (τ t).index a e →
      Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨i, c⟩ → t = i ∨ t = j) :
    (τ i).index b c = (τ j).index b' c' := by
  classical
  have hprod (x : ℝ) :
      (∏ t, ∏ a : Fin (τ t).squares, ∏ e : Fin (τ t).circles,
        if Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ ∧
          Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨i, c⟩
        then (sampleHermite d ((τ t).index a e)).eval x else 1) =
      (sampleHermite d ((τ i).index b c)).eval x *
        (sampleHermite d ((τ j).index b' c')).eval x := by
    rw [Finset.prod_eq_mul_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij]
    · rw [coordinateBlockProduct_eq d p i b c _ _ rfl rfl,
        coordinateBlockProduct_eq d p j b' c' _ _ hs hc]
    · intro t _ hti
      apply Finset.prod_eq_one
      intro a _
      apply Finset.prod_eq_one
      intro e _
      split_ifs with he
      · by_cases hz : (τ t).index a e = 0
        · simp only [hz, sampleHermite_zero, Polynomial.eval_one]
        · exact False.elim ((honly t a e (Nat.pos_of_ne_zero hz) he.1 he.2).elim hti.1 hti.2)
      · rfl
  by_contra hne
  have hz : overlapCoordinateMoment d p (Quotient.mk p.square ⟨i, b⟩)
      (Quotient.mk p.circle ⟨i, c⟩) = 0 := by
    unfold overlapCoordinateMoment
    simp_rw [hprod]
    have hfin : (⟨(τ i).index b c, by have := hindex i b c; omega⟩ : Fin 3) ≠
        ⟨(τ j).index b' c', by have := hindex j b' c'; omega⟩ := by
      intro heq
      exact hne (congrArg Fin.val heq)
    simpa only [hfin, ite_false] using sampleHermite_orthogonal d
      (⟨(τ i).index b c, by have := hindex i b c; omega⟩ : Fin 3)
      (⟨(τ j).index b' c', by have := hindex j b' c'; omega⟩ : Fin 3)
  exact overlapCoordinateMoment_ne_zero p h _ _ hz

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `reuse_boundary_closure` -/

section

/-!
# A first R reuse touching an outer receiver circle fills the receiver

A row-closed encoded cactus embedding containing one target boundary is
surjective. The target root forces both target boundaries into the image;
column degrees then close the image under all incidences. Consequently an
actual first R receiver touched at its boundary has the source's cost.
This criterion requires no cost equality as an input.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
namespace BoundaryReuse

/-- One target boundary in the image of a row-closed cactus embedding
forces both vertex maps to be onto. -/
theorem rowClosed_surjective_of_boundary_image {t u : Quantitative.DerivationTree}
    (e : BipartiteShape.Embedding (Cactus.encode t).toShape (Cactus.encode u).toShape)
    (hrow : e.RowSurjective)
    (c0 : Fin (Cactus.encode t).toShape.circles) (hc0 : (e.circle c0).val < 2) :
    Function.Surjective e.square ∧ Function.Surjective e.circle := by
  have hboundary (c : Fin (Cactus.encode t).toShape.circles)
      (hc : (e.circle c).val < 2) : c.val < 2 := by
    have hh := EllipsoidFitting.Graph.OriginalEstimatesProof.embedding_sum_le e.square
      (fun a => (Cactus.encode u).toShape.index a (e.circle c))
    simp_rw [e.edge] at hh
    rw [EllipsoidFitting.Graph.OriginalEstimatesProof.encoded_column_sum, EllipsoidFitting.Graph.OriginalEstimatesProof.encoded_column_sum, ite_eq_left hc] at hh
    split_ifs at hh with hh' <;> omega
  have hc0' := hboundary c0 hc0
  have hrootpos : 0 < (Cactus.encode t).toShape.squares := by
    simpa only [FramedShape.toShape_squares, Cactus.encode_squares] using t.cost_pos
  let root : Fin (Cactus.encode t).toShape.squares := ⟨0,hrootpos⟩
  have hsource : (Cactus.encode t).toShape.index root c0 = 1 := by
    have hc : c0 = (Cactus.encode t).toShape.left ∨
        c0 = (Cactus.encode t).toShape.right := by
      have hv : c0.val = 0 ∨ c0.val = 1 := by omega
      exact hv.imp (fun hv => Fin.ext hv) (fun hv => Fin.ext hv)
    rcases hc with rfl | rfl
    · simpa only [FramedShape.toShape, root, Fin.val_mk, ite_true] using
        (Cactus.encode_rootedBoundary t 0).1
    · simpa only [FramedShape.toShape, root, Fin.val_mk, ite_true] using
        (Cactus.encode_rootedBoundary t 0).2
  have hroot : (e.square root).val = 0 := by
    have hc : e.circle c0 = (Cactus.encode u).toShape.left ∨
        e.circle c0 = (Cactus.encode u).toShape.right := by
      have hv : (e.circle c0).val = 0 ∨ (e.circle c0).val = 1 := by omega
      exact hv.imp (fun hv => Fin.ext hv) (fun hv => Fin.ext hv)
    have hh := (e.edge root c0).trans hsource
    rcases hc with hc | hc
    · rw [hc] at hh
      have hb := (Cactus.encode_rootedBoundary u (e.square root).val).1
      change (Cactus.encode u).toShape.index (e.square root)
        (Cactus.encode u).toShape.left = if (e.square root).val = 0 then 1 else 0 at hb
      rw [hb] at hh
      split_ifs at hh with hz
      omega
    · rw [hc] at hh
      have hb := (Cactus.encode_rootedBoundary u (e.square root).val).2
      change (Cactus.encode u).toShape.index (e.square root)
        (Cactus.encode u).toShape.right = if (e.square root).val = 0 then 1 else 0 at hb
      rw [hb] at hh
      split_ifs at hh with hz
      omega
  have hleftPos : (Cactus.encode u).toShape.index (e.square root)
      (Cactus.encode u).toShape.left ≠ 0 := by
    have hb := (Cactus.encode_rootedBoundary u (e.square root).val).1
    change (Cactus.encode u).toShape.index (e.square root)
      (Cactus.encode u).toShape.left = if (e.square root).val = 0 then 1 else 0 at hb
    rw [hb, ite_eq_left hroot]
    decide
  have hrightPos : (Cactus.encode u).toShape.index (e.square root)
      (Cactus.encode u).toShape.right ≠ 0 := by
    have hb := (Cactus.encode_rootedBoundary u (e.square root).val).2
    change (Cactus.encode u).toShape.index (e.square root)
      (Cactus.encode u).toShape.right = if (e.square root).val = 0 then 1 else 0 at hb
    rw [hb, ite_eq_left hroot]
    decide
  obtain ⟨cL,hcL⟩ := hrow root _ hleftPos
  obtain ⟨cR,hcR⟩ := hrow root _ hrightPos
  have hcLb : cL.val < 2 := hboundary cL (by rw [hcL]; change (0 : ℕ) < 2; decide)
  have hcRb : cR.val < 2 := hboundary cR (by rw [hcR]; change (1 : ℕ) < 2; decide)
  have hne : cL ≠ cR := by
    intro hh
    rw [hh, hcR] at hcL
    exact EllipsoidFitting.Graph.OriginalEstimatesProof.encoded_boundaries_ne u hcL.symm
  have hvalne : cL.val ≠ cR.val := fun hh => hne (Fin.ext hh)
  have hiff (c : Fin (Cactus.encode t).toShape.circles) :
      c.val < 2 ↔ (e.circle c).val < 2 := by
    refine ⟨?_,hboundary c⟩
    intro hc
    have he : c = cL ∨ c = cR := by
      have hh : c.val = cL.val ∨ c.val = cR.val := by omega
      exact hh.imp (fun hv => Fin.ext hv) (fun hv => Fin.ext hv)
    rcases he with rfl | rfl
    · rw [hcL]; change (0 : ℕ) < 2; decide
    · rw [hcR]; change (1 : ℕ) < 2; decide
  have hcolsum (c) :
      (∑ a : Fin (Cactus.encode t).toShape.squares,
        (Cactus.encode u).toShape.index (e.square a) (e.circle c)) =
      ∑ a : Fin (Cactus.encode u).toShape.squares,
        (Cactus.encode u).toShape.index a (e.circle c) := by
    simp_rw [e.edge]
    rw [EllipsoidFitting.Graph.OriginalEstimatesProof.encoded_column_sum, EllipsoidFitting.Graph.OriginalEstimatesProof.encoded_column_sum]
    by_cases hc : c.val < 2
    · rw [ite_eq_left hc, ite_eq_left ((hiff c).mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun he => hc ((hiff c).mpr he))]
  have hcol (c b) (hb : (Cactus.encode u).toShape.index b (e.circle c) ≠ 0) :
      ∃ a, e.square a = b :=
    EllipsoidFitting.Graph.OriginalEstimatesProof.embedding_sum_saturated e.square
      (fun a => (Cactus.encode u).toShape.index a (e.circle c)) (hcolsum c) b hb
  exact EllipsoidFitting.Graph.OriginalEstimatesProof.closed_embedding_surjective e hrow hcol ⟨cL,hcL⟩

end BoundaryReuse

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
