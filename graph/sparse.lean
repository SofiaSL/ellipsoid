import graph.nonadjacent_peak_gap
import graph.overlap.dimension_bound
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Vector
import graph.core.circle
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Sparse

Counting literal sparse supports with one reference at each source
-/

/-! ## `anchor_count` -/

section

/-!
# Counting literal sparse supports with one reference at each source

A support of at most `r` physical nodes and one ambient reference per
support node is polynomial-size data. Its alphabet is bounded by
`(r+1) * max(1,N)^(2*r)`, where `N` is the ambient node count.
This counts the support and its references together; no Boolean relation
row over all ambient nodes is stored.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev ExactAnchorRecord (α : Type*) (j : ℕ) :=
  Σ s : {s : Finset α // s.card = j}, (s.val → α)

abbrev SparseAnchorRecord (α : Type*) (r : ℕ) :=
  Σ s : {s : Finset α // s.card ≤ r}, (s.val → α)

theorem exactAnchorRecord_card (α : Type*) [Fintype α] (j : ℕ) :
    Fintype.card (ExactAnchorRecord α j) =
      (Fintype.card α).choose j * (Fintype.card α) ^ j := by
  classical
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _s : {s : Finset α // s.card = j}, (Fintype.card α) ^ j := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [Fintype.card_fun, Fintype.card_coe, s.property]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_finset_len, smul_eq_mul]

/-- Splitting by the support size adds only `r+1` strata. -/
noncomputable def sparseAnchorRecordEquiv (α : Type*) (r : ℕ) :
    SparseAnchorRecord α r ≃ Σ j : Fin (r + 1), ExactAnchorRecord α j.val where
  toFun x := ⟨⟨x.1.val.card, by have h := x.1.property; omega⟩,
    ⟨⟨x.1.val, rfl⟩, x.2⟩⟩
  invFun x := ⟨⟨x.2.1.val, by
    have h := x.1.isLt
    rw [x.2.1.property]
    omega⟩, x.2.2⟩
  left_inv := by rintro ⟨⟨s, hs⟩, f⟩; rfl
  right_inv := by
    rintro ⟨⟨j, hj⟩, ⟨⟨s, hs⟩, f⟩⟩
    dsimp at hs
    subst j
    rfl

theorem sparseAnchorRecord_card (α : Type*) [Fintype α] (r : ℕ) :
    Fintype.card (SparseAnchorRecord α r) =
      ∑ j : Fin (r + 1), (Fintype.card α).choose j.val * (Fintype.card α) ^ j.val := by
  rw [Fintype.card_congr (sparseAnchorRecordEquiv α r), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  exact exactAnchorRecord_card α j.val

/-- This bound remains valid for the empty ambient type, including `r=0`. -/
theorem sparseAnchorRecord_card_le (α : Type*) [Fintype α] (r : ℕ) :
    Fintype.card (SparseAnchorRecord α r) ≤
      (r + 1) * (max 1 (Fintype.card α)) ^ (2 * r) := by
  rw [sparseAnchorRecord_card]
  let B := max 1 (Fintype.card α)
  have hB : 1 ≤ B := le_max_left _ _
  have hN : Fintype.card α ≤ B := le_max_right _ _
  calc
    _ ≤ ∑ _j : Fin (r + 1), B ^ (2 * r) := by
      apply Finset.sum_le_sum
      intro j _
      have hj : j.val ≤ r := by have h := j.isLt; omega
      calc
        _ ≤ (Fintype.card α) ^ j.val * (Fintype.card α) ^ j.val :=
          Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
        _ = (Fintype.card α) ^ (2 * j.val) := by rw [two_mul, pow_add]
        _ ≤ B ^ (2 * j.val) := Nat.pow_le_pow_left hN _
        _ ≤ B ^ (2 * r) := Nat.pow_le_pow_right hB (Nat.mul_le_mul_left 2 hj)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, B]

/-- The same bound through `Nat.card`, so specializing a large physical
alphabet does not require comparing concrete enumeration instances. -/
theorem sparseAnchorRecord_natCard_le (α : Type*) [Fintype α] (r : ℕ) :
    Nat.card (SparseAnchorRecord α r) ≤
      (r + 1) * (max 1 (Nat.card α)) ^ (2 * r) := by
  simpa only [Nat.card_eq_fintype_card] using sparseAnchorRecord_card_le α r

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
