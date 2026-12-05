import graph.exact_covariance
import graph.cyclic_bool_cut_count
import graph.minimal
import graph.finite.surjection_anchors

/-!
# Matching sparse count

This module collects the following parts, each in its own section:

- `extension_deficit`: Uniform depletion for extending an existing injective label
- `bool_single_excursion`: A two-crossing Boolean word contains one literal excursion
- `matching_sparse_count`: A fixed-point-free matching is determined off two slots
-/

/-! ## `extension_deficit` -/

section

/-!
# Uniform depletion for extending an existing injective label

The unavailable labels are the actual labels already used by a retained
tail. The bound remains valid if either pool is too small.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

noncomputable def finiteExtensionRatio (n a b : ℕ) : ℝ :=
  ((n-a).descFactorial b : ℝ)/(n:ℝ)^b

theorem finiteExtensionRatio_nonneg (n a b : ℕ) :
    0 ≤ finiteExtensionRatio n a b := by
  unfold finiteExtensionRatio
  positivity

theorem finiteExtensionRatio_le_one {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    finiteExtensionRatio n a b ≤ 1 := by
  have hnR : (0:ℝ)< n := by exact_mod_cast hn
  unfold finiteExtensionRatio
  apply (div_le_one (pow_pos hnR b)).mpr
  exact_mod_cast ((Nat.descFactorial_le_pow (n-a) b).trans
    (Nat.pow_le_pow_left (Nat.sub_le n a) b))

end EllipsoidFitting.Graph

end

/-! ## `bool_single_excursion` -/

section

/-! # A two-crossing Boolean word contains one literal excursion

A finite word whose final position is outside a cut and which has at most
two cyclic color changes has a single interval of inside positions. The
interval is formed from the actual minimum and maximum visited positions;
no walk decomposition or noncrossing condition is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CyclicCutCount

noncomputable def truePositions {n : ℕ} (f : Fin (n+1) → Bool) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i => f i=true)

@[simp] theorem mem_truePositions {n : ℕ} (f : Fin (n+1) → Bool) (i : Fin (n+1)) :
    i∈truePositions f ↔ f i=true := by
  simp only [truePositions,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Three inside/outside/inside positions before a final outside position
would give four cyclic changes. Thus the actual inside set is order convex. -/
theorem true_between_of_at_most_two_cuts {n : ℕ} (f : Fin (n+1) → Bool)
    (hlast : f (Fin.last n)=false) (hcuts : (cyclicBoolCutEdges f).card ≤ 2)
    (a b c : Fin (n+1)) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : f a=true) (hc : f c=true) : f b=true := by
  by_contra hb
  have hbf : f b=false := Bool.eq_false_of_not_eq_true hb
  have hab' : a < b := by
    apply lt_of_le_of_ne hab
    intro he
    have hh := he ▸ ha
    rw [hbf] at hh
    contradiction
  have hbc' : b < c := by
    apply lt_of_le_of_ne hbc
    intro he
    have hh := he ▸ hbf
    rw [hc] at hh
    contradiction
  have hclast : c < Fin.last n := Fin.lt_last_iff_ne_last.mpr (by
    intro he
    rw [he,hlast] at hc
    contradiction)
  have hfour := cyclicBoolCut_card_ge_four_of_crossing f a b c (Fin.last n)
    hab' hbc' hclast (ha.trans hc.symm) (hbf.trans hlast.symm) (by rw [ha,hbf];decide)
  omega

/-- A nonempty actual excursion is precisely the interval between its
first and last actual inside positions. -/
theorem truePositions_eq_Icc {n : ℕ} (f : Fin (n+1) → Bool)
    (hlast : f (Fin.last n)=false) (hcuts : (cyclicBoolCutEdges f).card ≤ 2)
    (hne : (truePositions f).Nonempty) :
    truePositions f=Finset.Icc ((truePositions f).min' hne) ((truePositions f).max' hne) := by
  apply Finset.ext
  intro i
  constructor
  · intro hi
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hi,Finset.le_max' _ _ hi⟩
  · intro hi
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hi
    exact (mem_truePositions f i).mpr
      (true_between_of_at_most_two_cuts f hlast hcuts _ i _ ha hb
        ((mem_truePositions f _).mp (Finset.min'_mem _ _))
        ((mem_truePositions f _).mp (Finset.max'_mem _ _)))

/-- If both literal endpoints are outside, the unique nonempty interval
is strictly internal. These are the exact cut points for a middle subwalk. -/
theorem truePositions_internal_endpoints {n : ℕ} (f : Fin (n+1) → Bool)
    (hfirst : f 0=false) (hlast : f (Fin.last n)=false)
    (hne : (truePositions f).Nonempty) :
    0 < (truePositions f).min' hne ∧ (truePositions f).max' hne < Fin.last n := by
  constructor
  · apply lt_of_le_of_ne (Fin.zero_le _)
    intro he
    have hh := (mem_truePositions f _).mp (Finset.min'_mem _ hne)
    rw [←he,hfirst] at hh
    contradiction
  · apply Fin.lt_last_iff_ne_last.mpr
    intro he
    have hh := (mem_truePositions f _).mp (Finset.max'_mem _ hne)
    rw [he,hlast] at hh
    contradiction

end EllipsoidFitting.Graph.OriginalEstimatesProof.CyclicCutCount

end

/-! ## `matching_sparse_count` -/

section

/-! # A fixed-point-free matching is determined off two slots

Every degree-two fiber has exactly one possible matching. Larger fibers
can therefore be charged by their excess above two, using a literal
restriction code rather than a permutation cost at every ordinary fiber.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.FiniteMatchingCount

abbrev Matching (α : Type*) :=
  {P : Equiv.Perm α // Function.Involutive P ∧ ∀ a,P a ≠ a}

private theorem apply_eq_of_off_two {α : Type*} (f g : α → α)
    (hf : Function.Involutive f) (hg : Function.Involutive g)
    (hff : ∀ a,f a ≠ a) (hgf : ∀ a,g a ≠ a) (a b : α)
    (he : ∀ x,x ≠ a → x ≠ b → f x=g x) : f a=g a := by
  by_cases hfb : f a=b
  · by_cases hgb : g a=b
    · exact hfb.trans hgb.symm
    · have hz := he (g a) (hgf a) hgb
      have hfa : f (g a)=a := hz.trans (hg a)
      have ha : f a=g a := (congrArg f hfa).symm.trans (hf (g a))
      exact False.elim (hgb (ha.symm.trans hfb))
  · have hga : g (f a)=a := (he (f a) (hff a) hfb).symm.trans (hf a)
    exact ((congrArg g hga).symm.trans (hg (f a))).symm

def restriction {α : Type*} (a b : α) (P : Matching α) :
    {x : α // x ≠ a ∧ x ≠ b} → α := fun x => P.val x.val

theorem restriction_injective {α : Type*} (a b : α) :
    Function.Injective (restriction a b) := by
  intro P Q h
  have he (x : α) (ha : x ≠ a) (hb : x ≠ b) : P.val x=Q.val x :=
    congrFun h ⟨x,ha,hb⟩
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_cases ha : x=a
  · subst x
    exact apply_eq_of_off_two P.val Q.val P.property.1 Q.property.1
      P.property.2 Q.property.2 a b he
  · by_cases hb : x=b
    · subst x
      exact apply_eq_of_off_two P.val Q.val P.property.1 Q.property.1
        P.property.2 Q.property.2 b a (fun y hyb hya => he y hya hyb)
    · exact he x ha hb

/-- No multiplicity is paid at ordinary two-slot fibers. -/
theorem matching_natCard_le {α : Type*} [Fintype α] (a b : α) (hab : a ≠ b) :
    Nat.card (Matching α) ≤ (Nat.card α)^(Nat.card α-2) := by
  classical
  have hc : Nat.card {x : α // x ≠ a ∧ x ≠ b}=Nat.card α-2 := by
    have he : Nat.card {x : α // x ≠ a ∧ x ≠ b}=
        Nat.card {x : α // x ∉ ({a,b} : Finset α)} := by
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight (fun x => by simp)
    rw [he,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
    simp only [Fintype.card_subtype,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.card_pair hab,Nat.card_eq_fintype_card]
  calc
    _ ≤ Nat.card ({x : α // x ≠ a ∧ x ≠ b} → α) :=
      Nat.card_le_card_of_injective _ (restriction_injective a b)
    _ = _ := by rw [Nat.card_fun,hc]

theorem matching_natCard_le_pool {α : Type*} [Fintype α] (a b : α) (hab : a ≠ b)
    (N : ℕ) (hN : Nat.card α ≤ N) :
    Nat.card (Matching α) ≤ N^(Nat.card α-2) :=
  (matching_natCard_le a b hab).trans (Nat.pow_le_pow_left hN _)

end EllipsoidFitting.Graph.FiniteMatchingCount

end
