import graph.horizontal.interval_labels
import Mathlib.Order.Fin.Basic
import graph.sparse

/-!
# Global tail tag alphabet

This module collects the following parts, each in its own section:

- `segmented_tail_tags`: Polynomial F/R alphabets between actual middle steps
- `global_tail_tag_alphabet`: A polynomial full-copy tag alphabet with free source tags
-/

/-! ## `segmented_tail_tags` -/

section

/-!
# Polynomial F/R alphabets between actual middle steps

Fixing the locations of the S steps divides an injective tail into at most
`S.card + 1` runs. An F/R peak cannot occur inside such a run, so one threshold
per run determines every remaining tag. This removes the exponential binary
word factor from collision tails.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof
namespace SegmentedTailTags

/-- Number of marked positions up to and including a location. -/
noncomputable def runIndex {n : ℕ} (S : Finset (Fin (n+1))) (t : Fin (n+1)) :
    Fin (S.card+1) :=
  ⟨(S.filter (fun s => s ≤ t)).card,
    Nat.lt_succ_of_le (Finset.card_filter_le S _)⟩

theorem runIndex_monotone {n : ℕ} (S : Finset (Fin (n+1))) :
    Monotone (runIndex S) := by
  intro u v huv
  apply Finset.card_le_card
  intro s hs
  rcases Finset.mem_filter.mp hs with ⟨hs,hst⟩
  exact Finset.mem_filter.mpr ⟨hs,hst.trans huv⟩

theorem not_mem_of_runIndex_eq_of_lt {n : ℕ} (S : Finset (Fin (n+1)))
    {u v : Fin (n+1)} (huv : u < v) (hr : runIndex S u = runIndex S v) :
    v ∉ S := by
  intro hv
  have hsub : S.filter (fun s => s ≤ u) ⊆ S.filter (fun s => s ≤ v) := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs,hst⟩
    exact Finset.mem_filter.mpr ⟨hs,hst.trans huv.le⟩
  have hcard : (S.filter (fun s => s ≤ u)).card =
      (S.filter (fun s => s ≤ v)).card := congrArg Fin.val hr
  have heq := Finset.eq_of_subset_of_card_le hsub (Nat.le_of_eq hcard.symm)
  have hmem : v ∈ S.filter (fun s => s ≤ u) :=
    heq.symm ▸ Finset.mem_filter.mpr ⟨hv,le_rfl⟩
  exact (not_le_of_gt huv) (Finset.mem_filter.mp hmem).2

/-- F is upward closed within each run, including runs separated by S steps. -/
theorem first_monotone_on_run {n : ℕ} (S : Finset (Fin (n+1)))
    (F R : Fin (n+1) → Prop)
    (hS : ∀ t, t ∈ S ↔ ¬F t ∧ ¬R t)
    (hNoFR : ∀ t : Fin n, F t.castSucc → R t.succ → False)
    {u v : Fin (n+1)} (huv : u ≤ v) (hr : runIndex S u = runIndex S v)
    (hu : F u) : F v := by
  classical
  have hNoS (t : Fin (n+1)) (ht : t ∉ S) : F t ∨ R t := by
    by_cases hF : F t
    · exact Or.inl hF
    · exact Or.inr (by
        by_contra hR
        exact ht ((hS t).mpr ⟨hF,hR⟩))
  let H (q : Fin (S.card+1)) (t : Fin (n+1)) : Prop :=
    q < runIndex S t ∨ (q = runIndex S t ∧ F t)
  have hmono (q : Fin (S.card+1)) : Monotone (H q) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro t ht
    have hrank := runIndex_monotone S t.castSucc_le_succ
    by_cases hlt : q < runIndex S t.succ
    · exact Or.inl hlt
    · obtain ⟨hq,hF⟩ : q = runIndex S t.castSucc ∧ F t.castSucc := by
        rcases ht with ht | ht
        · exact False.elim (hlt (lt_of_lt_of_le ht hrank))
        · exact ht
      have heq : runIndex S t.castSucc = runIndex S t.succ := by
        apply le_antisymm hrank
        exact (not_lt.mp hlt).trans_eq hq
      have hnS := not_mem_of_runIndex_eq_of_lt S t.castSucc_lt_succ heq
      refine Or.inr ⟨hq.trans heq,?_⟩
      rcases hNoS t.succ hnS with hF' | hR'
      · exact hF'
      · exact False.elim (hNoFR t hF hR')
  have hv := hmono (runIndex S u) huv (Or.inr ⟨rfl,hu⟩)
  rcases hv with hv | hv
  · exact False.elim ((ne_of_lt hv) hr)
  · exact hv.2

/-- There is a threshold for each S-free run. -/
theorem exists_thresholds {n : ℕ} (S : Finset (Fin (n+1)))
    (F R : Fin (n+1) → Prop)
    (hS : ∀ t, t ∈ S ↔ ¬F t ∧ ¬R t)
    (hNoFR : ∀ t : Fin n, F t.castSucc → R t.succ → False) :
    ∃ cut : Fin (S.card+1) → Fin (n+2), ∀ t,
      F t ↔ t ∉ S ∧ (cut (runIndex S t)).val ≤ t.val := by
  classical
  have hex (q : Fin (S.card+1)) : ∃ a : Fin (n+2), ∀ t,
      runIndex S t = q → (F t ↔ a.val ≤ t.val) := by
    let A := Finset.univ.filter (fun t => runIndex S t = q ∧ F t)
    by_cases ha : A.Nonempty
    · let t0 := A.min' ha
      have ht0 : runIndex S t0 = q ∧ F t0 :=
        (Finset.mem_filter.mp (Finset.min'_mem A ha)).2
      refine ⟨⟨t0.val,by have := t0.isLt; omega⟩,?_⟩
      intro t ht
      constructor
      · intro hF
        exact Finset.min'_le A t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,hF⟩)
      · intro hle
        exact first_monotone_on_run S F R hS hNoFR hle (ht0.1.trans ht.symm) ht0.2
    · refine ⟨⟨n+1,by omega⟩,?_⟩
      intro t ht
      have hnF : ¬F t := by
        intro hF
        exact ha ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,hF⟩⟩
      constructor
      · exact fun hF => False.elim (hnF hF)
      · intro hle
        exact False.elim ((Nat.not_le_of_gt t.isLt) hle)
  choose cut hcut using hex
  refine ⟨cut,?_⟩
  intro t
  constructor
  · intro hF
    exact ⟨fun ht => ((hS t).mp ht).1 hF,(hcut _ t rfl).mp hF⟩
  · intro ht
    exact (hcut _ t rfl).mpr ht.2

noncomputable def thresholdFRWord {n : ℕ} (S : Finset (Fin (n+1)))
    (cut : Fin (S.card+1) → Fin (n+2)) (t : Fin (n+1)) : Bool × Bool :=
  if t ∈ S then (false,false)
  else (decide ((cut (runIndex S t)).val ≤ t.val),
    decide (t.val < (cut (runIndex S t)).val))

noncomputable def thresholdFRWords {n : ℕ} (S : Finset (Fin (n+1))) :
    Finset (Fin (n+1) → Bool × Bool) :=
  Finset.univ.image (thresholdFRWord S)

theorem word_mem_thresholdFRWords {n : ℕ} (S : Finset (Fin (n+1)))
    (F R : Fin (n+1) → Prop)
    (hS : ∀ t, t ∈ S ↔ ¬F t ∧ ¬R t)
    (hDisj : ∀ t, ¬(F t ∧ R t))
    (hNoFR : ∀ t : Fin n, F t.castSucc → R t.succ → False) :
    (fun t => (decide (F t),decide (R t))) ∈ thresholdFRWords S := by
  classical
  obtain ⟨cut,hcut⟩ := exists_thresholds S F R hS hNoFR
  apply Finset.mem_image.mpr
  refine ⟨cut,Finset.mem_univ _,?_⟩
  funext t
  by_cases ht : t ∈ S
  · have hh := (hS t).mp ht
    simp [thresholdFRWord,ht,hh.1,hh.2]
  · have hF : F t ↔ (cut (runIndex S t)).val ≤ t.val := by
      simpa only [ht,not_false_eq_true,true_and] using hcut t
    have hR : R t ↔ t.val < (cut (runIndex S t)).val := by
      have hRF : R t ↔ ¬F t := by
        constructor
        · exact fun hR hF => hDisj t ⟨hF,hR⟩
        · intro hnF
          by_contra hnR
          exact ht ((hS t).mpr ⟨hnF,hnR⟩)
      rw [hRF,hF]
      exact Nat.not_le
    simp only [thresholdFRWord,ht,ite_false]
    exact Prod.ext (decide_eq_decide.mpr hF.symm) (decide_eq_decide.mpr hR.symm)

end SegmentedTailTags

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `global_tail_tag_alphabet` -/

section

/-! # A polynomial full-copy tag alphabet with free source tags -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.SegmentedTailTags

abbrev FRTag := Bool × Bool

end EllipsoidFitting.Graph.OriginalEstimatesProof.SegmentedTailTags

end
