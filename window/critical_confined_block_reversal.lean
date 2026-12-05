import window.critical_first_copy_orientation
import graph.first.reuse

/-!
# A block whose coordinates recur only in one other block is that block reversed

Let block `i` of a nonzero encoded trace overlap have every positive coordinate recurring only
in block `j`, and let one boundary circle of `i` be identified with the opposite boundary
circle of `j`. Then the class identity is an isomorphism from the transpose of `i` onto `j`.
Every vertex of `i` lies in `j`, Hermite orthogonality forces equal indices, and degree four
at every row together with one boundary in the image makes the embedding onto
(`BoundaryReuse.rowClosed_surjective_of_boundary_image`).

The main statement is the reversal itself (`confined_block_reversed`).
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Window.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof

private theorem column_sum (t : DerivationTree) (c : Fin (Cactus.encode t).toShape.circles) :
    (∑ s : Fin (Cactus.encode t).toShape.squares, (Cactus.encode t).toShape.index s c) =
      if c.val < 2 then 1 else 2 := by
  have hc : c.val < (Cactus.encode t).interior + 2 := c.isLt
  have hcol := Cactus.encode_regularColumns t c.val
  simp [FramedShape.column, FramedShape.value, hc] at hcol
  simp [FramedShape.toShape]
  convert hcol using 1; congr!

private theorem boundary_cases {t : DerivationTree} (c : Fin (Cactus.encode t).toShape.circles)
    (hc : c.val < 2) :
    c = (Cactus.encode t).toShape.left ∨ c = (Cactus.encode t).toShape.right := by
  have hv : c.val = 0 ∨ c.val = 1 := by omega
  exact hv.imp (fun hv => Fin.ext hv) (fun hv => Fin.ext hv)

private theorem left_ne_right (t : DerivationTree) :
    (Cactus.encode t).toShape.left ≠ (Cactus.encode t).toShape.right := by
  intro h
  have hv := congrArg Fin.val h
  change 0 = 1 at hv
  omega

/-- If all incidences of one block embed in the partner's corresponding
coordinates with at least their original multiplicities, a common opposite
boundary forces reversal. All other blocks may have overlaps. -/
theorem block_reversed_of_incidence_embedding {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape)) (i j : Fin k)
    (hmatch : ∀ b c, 0 < (Cactus.encode (ts i)).toShape.index b c →
      ∃ b' c', (Cactus.encode (ts i)).toShape.index b c ≤ (Cactus.encode (ts j)).toShape.index b' c' ∧
        Quotient.mk p.square ⟨j,b'⟩ = Quotient.mk p.square ⟨i,b⟩ ∧
        Quotient.mk p.circle ⟨j,c'⟩ = Quotient.mk p.circle ⟨i,c⟩)
    (hglue : p.circle.r ⟨i, (Cactus.encode (ts i)).toShape.right⟩
        ⟨j, (Cactus.encode (ts j)).toShape.left⟩ ∨
      p.circle.r ⟨i, (Cactus.encode (ts i)).toShape.left⟩
        ⟨j, (Cactus.encode (ts j)).toShape.right⟩) :
    ∃ e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape.transpose
        (Cactus.encode (ts j)).toShape,
      (∀ b, p.square.r ⟨i, b⟩ ⟨j, e.square b⟩) ∧ ∀ c, p.circle.r ⟨i, c⟩ ⟨j, e.circle c⟩ := by
  classical
  set A := (Cactus.encode (ts i)).toShape
  set B := (Cactus.encode (ts j)).toShape
  have hs (b : Fin A.squares) :
      ∃ b', Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩ := by
    obtain ⟨c, hc⟩ := Cactus.encode_square_not_isolated (ts i) b
    obtain ⟨b', c', _, hb', _⟩ := hmatch b c (Nat.pos_of_ne_zero hc)
    exact ⟨b', hb'⟩
  have hc (c : Fin A.circles) :
      ∃ c', Quotient.mk p.circle ⟨j, c'⟩ = Quotient.mk p.circle ⟨i, c⟩ := by
    obtain ⟨b, hb⟩ := Cactus.encode_circle_not_isolated (ts i) c
    obtain ⟨b', c', _, _, hc'⟩ := hmatch b c (Nat.pos_of_ne_zero hb)
    exact ⟨c', hc'⟩
  let s : Fin A.squares ↪ Fin B.squares :=
    ⟨fun b => (hs b).choose, by
      intro a b hab
      apply p.square_injective i a b
      apply Quotient.exact
      exact ((hs a).choose_spec.symm.trans
        (congrArg (fun v => Quotient.mk p.square ⟨j, v⟩) hab)).trans (hs b).choose_spec⟩
  let c : Fin A.circles ↪ Fin B.circles :=
    ⟨fun a => (hc a).choose, by
      intro a b hab
      apply p.circle_injective i a b
      apply Quotient.exact
      exact ((hc a).choose_spec.symm.trans
        (congrArg (fun v => Quotient.mk p.circle ⟨j, v⟩) hab)).trans (hc b).choose_spec⟩
  have hsq (b) : Quotient.mk p.square ⟨j, s b⟩ = Quotient.mk p.square ⟨i, b⟩ :=
    (hs b).choose_spec
  have hci (a) : Quotient.mk p.circle ⟨j, c a⟩ = Quotient.mk p.circle ⟨i, a⟩ :=
    (hc a).choose_spec
  have hle (b a) : A.index b a ≤ B.index (s b) (c a) := by
    by_cases ha : A.index b a = 0
    · simp only [ha, Nat.zero_le]
    · obtain ⟨b',c',h,hs',hc'⟩ := hmatch b a (Nat.pos_of_ne_zero ha)
      have hb : b' = s b := p.square_injective j _ _ (Quotient.exact (hs'.trans (hsq b).symm))
      have hc : c' = c a := p.circle_injective j _ _ (Quotient.exact (hc'.trans (hci a).symm))
      exact hb ▸ hc ▸ h
  have hrowA (b) : (∑ a, A.index b a) = 4 := Cactus.encode_row_sum (ts i) b
  have hrowB (b) : (∑ a, B.index b a) = 4 := Cactus.encode_row_sum (ts j) b
  have hsum (b) : (∑ a, B.index (s b) (c a)) = ∑ a, B.index (s b) a := by
    have hlow := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hle b a)
    have hupp := embedding_sum_le c (fun a => B.index (s b) a)
    have := hrowA b
    have := hrowB (s b)
    omega
  have hedge (b a) : B.index (s b) (c a) = A.index b a := by
    have heq : (∑ a, A.index b a) = ∑ a, B.index (s b) (c a) := by
      rw [hsum, hrowA, hrowB]
    exact ((Finset.sum_eq_sum_iff_of_le (fun a (_ : a ∈ Finset.univ) => hle b a)).mp
      heq a (Finset.mem_univ _)).symm
  let e : BipartiteShape.Embedding A B := { square := s, circle := c, edge := hedge }
  have hrow : e.RowSurjective := by
    intro b a ha
    exact embedding_sum_saturated c (fun a => B.index (s b) a) (hsum b) a ha
  have himage (x : Fin A.circles) (y : Fin B.circles)
      (hxy : p.circle.r ⟨i, x⟩ ⟨j, y⟩) : c x = y :=
    p.circle_injective j _ _ (Quotient.exact ((hci x).trans (Quotient.sound hxy)))
  have hbd : ∃ c0, (c c0).val < 2 := by
    rcases hglue with hg | hg
    · exact ⟨A.right, by rw [himage _ _ hg]; change (0 : ℕ) < 2; decide⟩
    · exact ⟨A.left, by rw [himage _ _ hg]; change (1 : ℕ) < 2; decide⟩
  obtain ⟨c0, hc0⟩ := hbd
  obtain ⟨hsurj, hcsurj⟩ :=
    BoundaryReuse.rowClosed_surjective_of_boundary_image (t := ts i) (u := ts j) e hrow c0 hc0
  -- column sums are preserved, so boundary circles go to boundary circles
  have hcol (x : Fin A.circles) : (c x).val < 2 → x.val < 2 := by
    intro hx
    have hh : (∑ a, B.index (s a) (c x)) = ∑ b, B.index b (c x) :=
      Function.Bijective.sum_comp ⟨s.injective, hsurj⟩ (fun b => B.index b (c x))
    simp_rw [hedge] at hh
    rw [column_sum, column_sum, ite_eq_left hx] at hh
    split_ifs at hh with hh' <;> omega
  let sq : Fin A.squares ≃ Fin B.squares := Equiv.ofBijective s ⟨s.injective, hsurj⟩
  let ci : Fin A.circles ≃ Fin B.circles := Equiv.ofBijective c ⟨c.injective, hcsurj⟩
  have hother (x y : Fin A.circles) (u v : Fin B.circles) (hxy : x ≠ y) (huv : u ≠ v)
      (hxv : x.val < 2) (hyv : y.val < 2) (hu : u.val < 2) (hv : v.val < 2) (hcx : c x = u) :
      c y = v := by
    obtain ⟨z, hz⟩ := hcsurj v
    have hzb := hcol z (by rw [hz]; exact hv)
    have hzx : z ≠ x := by rintro rfl; exact huv (hcx.symm.trans hz)
    have hzy : z = y := by
      rcases boundary_cases z hzb with h1 | h1 <;>
        rcases boundary_cases x hxv with h2 | h2 <;>
        rcases boundary_cases y hyv with h3 | h3 <;>
        first
        | exact h1.trans h3.symm
        | exact (hzx (h1.trans h2.symm)).elim
        | exact (hxy (h2.trans h3.symm)).elim
    rw [← hzy, hz]
  have hAlr := left_ne_right (ts i)
  have hBlr := left_ne_right (ts j)
  have hlv (t : DerivationTree) : (Cactus.encode t).toShape.left.val < 2 := by
    change (0 : ℕ) < 2; decide
  have hrv (t : DerivationTree) : (Cactus.encode t).toShape.right.val < 2 := by
    change (1 : ℕ) < 2; decide
  have hlr : c A.right = B.left ∧ c A.left = B.right := by
    rcases hglue with hg | hg
    · have h1 := himage _ _ hg
      exact ⟨h1, hother _ _ _ _ (Ne.symm hAlr) hBlr (hrv _) (hlv _) (hlv _) (hrv _) h1⟩
    · have h1 := himage _ _ hg
      exact ⟨hother _ _ _ _ hAlr (Ne.symm hBlr) (hlv _) (hrv _) (hrv _) (hlv _) h1, h1⟩
  refine ⟨{ square := sq, circle := ci, left := hlr.1, right := hlr.2, edge := hedge }, ?_, ?_⟩
  · intro b
    exact Quotient.exact (hsq b).symm
  · intro x
    exact Quotient.exact (hci x).symm

/-- A block whose positive coordinates recur only in block `j`, glued to `j` at opposite
boundaries, is the transpose of `j` under the class identity. -/
theorem confined_block_reversed {k : ℕ} (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (hconf : ∀ b c t a e, 0 < (Cactus.encode (ts i)).toShape.index b c →
      0 < (Cactus.encode (ts t)).toShape.index a e →
      Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨i, c⟩ → t = i ∨ t = j)
    (hglue : p.circle.r ⟨i, (Cactus.encode (ts i)).toShape.right⟩
        ⟨j, (Cactus.encode (ts j)).toShape.left⟩ ∨
      p.circle.r ⟨i, (Cactus.encode (ts i)).toShape.left⟩
        ⟨j, (Cactus.encode (ts j)).toShape.right⟩) :
    ∃ e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape.transpose
        (Cactus.encode (ts j)).toShape,
      (∀ b, p.square.r ⟨i, b⟩ ⟨j, e.square b⟩) ∧ ∀ c, p.circle.r ⟨i, c⟩ ⟨j, e.circle c⟩ := by
  apply block_reversed_of_incidence_embedding ts p i j _ hglue
  intro b c hbc
  obtain ⟨t,hti,b',c',hp,hs,hc⟩ := active_coordinate_repeats d p
    (fun t => Cactus.encode_index_le_two (ts t)) h i b c hbc
  rcases hconf b c t b' c' hbc hp hs hc with rfl | rfl
  · exact (hti rfl).elim
  · exact ⟨b',c',(twoBlock_positive_coordinate_index_eq d p
      (fun t => Cactus.encode_index_le_two (ts t)) h i _ hij b c b' c' hs hc
      (fun t a e ht ha he => hconf b c t a e hbc ht ha he)).le,hs,hc⟩

/-! ## Transport to the native copy sector -/

section Transport
open CorePhysical ActualMixedCollision HorizontalJoin

private def isoTranspose {τ σ : BipartiteShape} (e : BipartiteShape.Iso τ σ) :
    BipartiteShape.Iso τ.transpose σ.transpose :=
  ⟨e.square, e.circle, e.right, e.left, e.edge⟩

end Transport

/-! ## Survivors -/

section Survivors
open CorePhysical ActualMixedCollision HorizontalJoin

private theorem fpe_val {q : ℕ} (i : Fin (2*q)) (j : Fin (0+2)) :
    (finProdFinEquiv (i, j)).val = j.val + (0+2) * i.val := rfl

end Survivors

end EllipsoidFitting.Window.ShortCollision
