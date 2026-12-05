import graph.variance.classes
import graph.coefficient_bounds
import graph.horizontal.scaling
import graph.iso_gluing
import graph.hermite_geometry
import graph.cactus

/-!
# Labeling isomorphism

This module collects the following parts, each in its own section:

- `iso_reduction`: Collection of an expansion by concrete graph isomorphism
- `labeling_isomorphism`: Matching Fourier labelings and genuine graph isomorphisms
-/

/-! ## `iso_reduction` -/

section

/-!
# Collection of an expansion by concrete graph isomorphism

The representative of a class is chosen in the original support whenever the
class occurs there. Signed coefficients are then added at that representative.
Besides preserving the matrix and leading variance, this collection preserves
every evaluated horizontal chain, including the zero-arity chain.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.IsomorphismReduction

open Quantitative ProperRecursion

theorem leadingVariance_eq_classSum (z : ℝ) (f : DerivationTree →₀ ℝ) :
    leadingVariance z f = (Finsupp.mapDomain Cactus.graphClass f).sum
      (fun C a => Cactus.classWeight z C * a ^ 2) := by
  classical
  rw [leadingVariance_eq_sum_class_squares,
    Finsupp.sum_of_support_subset _ Finsupp.mapDomain_support _ (by simp)]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hC
  rw [Finsupp.mapDomain_apply_eq_sum]

section WordSum

variable {α β M : Type*} [AddCommMonoid M] [Module ℝ M]

/-- Iterated finite multilinear sum, with a list-valued kernel. -/
noncomputable def wordSum (f : α →₀ ℝ) (K : List α → M) : ℕ → M
  | 0 => K []
  | n + 1 => f.sum (fun a c => c • wordSum f (fun ts => K (a :: ts)) n)

theorem wordSum_eq_tuple (f : α →₀ ℝ) (K : List α → M) (n : ℕ) :
    wordSum f K n = ∑ children : Fin n → f.support,
      (∏ i, f (children i).val) • K (List.ofFn (fun i => (children i).val)) := by
  classical
  induction n generalizing K with
  | zero => simp [wordSum]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => f.support))]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, mul_smul]
    simp only [wordSum, ih, Finsupp.sum, Finset.smul_sum]
    exact (Finset.sum_attach _ _).symm

end WordSum

end EllipsoidFitting.Graph.IsomorphismReduction

end

/-! ## `labeling_isomorphism` -/

section

/-!
# Matching Fourier labelings and genuine graph isomorphisms

For graphs without isolated vertices, the support of a placed Fourier array
recovers the images of both vertex labelings. Equal arrays therefore induce a
unique incidence-preserving pair of vertex equivalences. Equal ordered boundary
labels make this a genuine boundary-preserving graph isomorphism. For a fixed
source labeling, matching target labelings are in bijection with graph
isomorphisms, giving their exact automorphism count.
-/

open MeasureTheory
open scoped Classical

namespace EllipsoidFitting.Graph.BipartiteShape

private noncomputable def embeddingEquivOfRangeEq {α β γ : Type*}
    (s : α ↪ γ) (t : β ↪ γ) (h : Set.range s = Set.range t) : α ≃ β :=
  (Equiv.ofInjective s s.injective).trans
    ((Set.equivOfEq h).trans (Equiv.ofInjective t t.injective).symm)

private theorem embeddingEquivOfRangeEq_label {α β γ : Type*}
    (s : α ↪ γ) (t : β ↪ γ) (h : Set.range s = Set.range t) (a : α) :
    t (embeddingEquivOfRangeEq s t h a) = s a :=
  Equiv.apply_ofInjective_symm t.injective _

private theorem embeddingRelabel_eq {α β γ : Type*} (e : α ≃ β)
    (s : α ↪ γ) (t : β ↪ γ) (h : ∀ a, t (e a) = s a) :
    e.symm.toEmbedding.trans s = t := by
  ext b
  simpa using (h (e.symm b)).symm

private theorem embeddingRange_eq_of_equiv {α β γ : Type*} (e : α ≃ β)
    (s : α ↪ γ) (t : β ↪ γ) (h : ∀ a, t (e a) = s a) :
    Set.range s = Set.range t := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨e a, h a⟩
  · rintro ⟨b, rfl⟩
    exact ⟨e.symm b, by simpa using (h (e.symm b)).symm⟩

/-- Every nonisolated square vertex is visible in the placed Fourier support. -/
theorem squareRange_subset_of_placedIndex_eq (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c') :
    Set.range s ⊆ Set.range s' := by
  rintro i ⟨u, rfl⟩
  by_contra hi
  obtain ⟨w, hw⟩ := hsτ u
  have he := congrFun (congrFun h (s u)) (c w)
  rw [placedIndex_apply, σ.placedIndex_eq_zero_of_not_mem_squareRange hσ s' c' hi] at he
  exact hw (congrArg Fin.val he)

/-- Every nonisolated circle vertex is visible in the placed Fourier support. -/
theorem circleRange_subset_of_placedIndex_eq (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c') :
    Set.range c ⊆ Set.range c' := by
  rintro a ⟨w, rfl⟩
  by_contra ha
  obtain ⟨u, hu⟩ := hcτ w
  have he := congrFun (congrFun h (s u)) (c w)
  rw [placedIndex_apply, σ.placedIndex_eq_zero_of_not_mem_circleRange hσ s' c' (s u) ha] at he
  exact hu (congrArg Fin.val he)

/-- Matching placed arrays recover both complete vertex-labeling images. -/
theorem ranges_eq_of_placedIndex_eq (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c') :
    Set.range s = Set.range s' ∧ Set.range c = Set.range c' :=
  ⟨Set.Subset.antisymm
    (τ.squareRange_subset_of_placedIndex_eq σ hτ hσ hsτ s c s' c' h)
    (σ.squareRange_subset_of_placedIndex_eq τ hσ hτ hsσ s' c' s c h.symm),
    Set.Subset.antisymm
      (τ.circleRange_subset_of_placedIndex_eq σ hτ hσ hcτ s c s' c' h)
      (σ.circleRange_subset_of_placedIndex_eq τ hσ hτ hcσ s' c' s c h.symm)⟩

/-- The genuine graph isomorphism induced by matching arrays and boundary labels. -/
noncomputable def isoOfPlacedIndexEq (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c')
    (hl : c τ.left = c' σ.left) (hr : c τ.right = c' σ.right) : Iso τ σ := by
  have hR := τ.ranges_eq_of_placedIndex_eq σ hτ hσ hsτ hcτ hsσ hcσ s c s' c' h
  let es := embeddingEquivOfRangeEq s s' hR.1
  let ec := embeddingEquivOfRangeEq c c' hR.2
  have hsl (u) : s' (es u) = s u := embeddingEquivOfRangeEq_label s s' hR.1 u
  have hcl (w) : c' (ec w) = c w := embeddingEquivOfRangeEq_label c c' hR.2 w
  exact {
    square := es
    circle := ec
    left := c'.injective ((hcl τ.left).trans hl)
    right := c'.injective ((hcl τ.right).trans hr)
    edge := fun u w => by
      have he := congrFun (congrFun h (s u)) (c w)
      rw [placedIndex_apply, ← hsl u, ← hcl w, placedIndex_apply] at he
      exact (congrArg Fin.val he).symm }

theorem isoOfPlacedIndexEq_square_label (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c')
    (hl : c τ.left = c' σ.left) (hr : c τ.right = c' σ.right) (u : Fin τ.squares) :
    s' ((τ.isoOfPlacedIndexEq σ hτ hσ hsτ hcτ hsσ hcσ s c s' c' h hl hr).square u) = s u :=
  embeddingEquivOfRangeEq_label _ _ _ _

theorem isoOfPlacedIndexEq_circle_label (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c')
    (hl : c τ.left = c' σ.left) (hr : c τ.right = c' σ.right) (w : Fin τ.circles) :
    c' ((τ.isoOfPlacedIndexEq σ hτ hσ hsτ hcτ hsσ hcσ s c s' c' h hl hr).circle w) = c w :=
  embeddingEquivOfRangeEq_label _ _ _ _

/-- Conversely, a compatible graph isomorphism gives identical placed arrays. -/
theorem placedIndex_eq_of_iso (τ σ : BipartiteShape) (e : Iso τ σ)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (hs : ∀ u, s' (e.square u) = s u) (hc : ∀ w, c' (e.circle w) = c w) :
    τ.placedIndex hτ s c = σ.placedIndex hσ s' c' := by
  have hRs := embeddingRange_eq_of_equiv e.square s s' hs
  have hRc := embeddingRange_eq_of_equiv e.circle c c' hc
  funext i a
  by_cases hi : i ∈ Set.range s
  · by_cases ha : a ∈ Set.range c
    · obtain ⟨u, rfl⟩ := hi
      obtain ⟨w, rfl⟩ := ha
      rw [placedIndex_apply, ← hs u, ← hc w, placedIndex_apply]
      exact Fin.ext (e.edge u w).symm
    · rw [τ.placedIndex_eq_zero_of_not_mem_circleRange hτ s c i ha,
        σ.placedIndex_eq_zero_of_not_mem_circleRange hσ s' c' i (by rwa [← hRc])]
  · rw [τ.placedIndex_eq_zero_of_not_mem_squareRange hτ s c hi a,
      σ.placedIndex_eq_zero_of_not_mem_squareRange hσ s' c' (by rwa [← hRs]) a]

/-- Target labelings with exactly the source array and ordered boundary labels. -/
def MatchingLabelings (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :=
  {p : (Fin σ.squares ↪ Fin m) × (Fin σ.circles ↪ Fin d) //
    τ.placedIndex hτ s c = σ.placedIndex hσ p.1 p.2 ∧
      c τ.left = p.2 σ.left ∧ c τ.right = p.2 σ.right}

noncomputable instance instFintypeMatchingLabelings (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    Fintype (τ.MatchingLabelings σ hτ hσ s c) := by
  unfold MatchingLabelings
  infer_instance

/-- Transport a fixed source labeling across a graph isomorphism. -/
noncomputable def matchingLabelingOfIso (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (e : Iso τ σ) : τ.MatchingLabelings σ hτ hσ s c := by
  refine ⟨(e.square.symm.toEmbedding.trans s, e.circle.symm.toEmbedding.trans c), ?_, ?_, ?_⟩
  · apply τ.placedIndex_eq_of_iso σ e hτ hσ s c
    · intro u
      simp
    · intro w
      simp
  · change c τ.left = c (e.circle.symm σ.left)
    rw [← e.left, Equiv.symm_apply_apply]
  · change c τ.right = c (e.circle.symm σ.right)
    rw [← e.right, Equiv.symm_apply_apply]

theorem matchingLabelingOfIso_injective (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    Function.Injective (τ.matchingLabelingOfIso σ hτ hσ s c) := by
  intro e f h
  have hs : e.square.symm = f.square.symm := by
    apply Equiv.ext
    intro u
    apply s.injective
    exact congrArg (fun p : τ.MatchingLabelings σ hτ hσ s c => p.val.1 u) h
  have hc : e.circle.symm = f.circle.symm := by
    apply Equiv.ext
    intro w
    apply c.injective
    exact congrArg (fun p : τ.MatchingLabelings σ hτ hσ s c => p.val.2 w) h
  apply Iso.ext
  · simpa only [Equiv.symm_symm] using congrArg Equiv.symm hs
  · simpa only [Equiv.symm_symm] using congrArg Equiv.symm hc

theorem matchingLabelingOfIso_surjective (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    Function.Surjective (τ.matchingLabelingOfIso σ hτ hσ s c) := by
  intro p
  let e := τ.isoOfPlacedIndexEq σ hτ hσ hsτ hcτ hsσ hcσ s c p.val.1 p.val.2
    p.property.1 p.property.2.1 p.property.2.2
  refine ⟨e, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change e.square.symm.toEmbedding.trans s = p.val.1
    apply embeddingRelabel_eq
    exact τ.isoOfPlacedIndexEq_square_label σ hτ hσ hsτ hcτ hsσ hcσ s c p.val.1 p.val.2
      p.property.1 p.property.2.1 p.property.2.2
  · change e.circle.symm.toEmbedding.trans c = p.val.2
    apply embeddingRelabel_eq
    exact τ.isoOfPlacedIndexEq_circle_label σ hτ hσ hsτ hcτ hsσ hcσ s c p.val.1 p.val.2
      p.property.1 p.property.2.1 p.property.2.2

/-- For a fixed source labeling, every matching target labeling comes from
exactly one genuine graph isomorphism. -/
noncomputable def isoEquivMatchingLabelings (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    Iso τ σ ≃ τ.MatchingLabelings σ hτ hσ s c :=
  Equiv.ofBijective (τ.matchingLabelingOfIso σ hτ hσ s c)
    ⟨τ.matchingLabelingOfIso_injective σ hτ hσ s c,
      τ.matchingLabelingOfIso_surjective σ hτ hσ hsτ hcτ hsσ hcσ s c⟩

/-- Exact matching-labeling count, with no ambient-dimension assumption. -/
theorem card_matchingLabelings (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    Fintype.card (τ.MatchingLabelings σ hτ hσ s c) = Fintype.card (Iso τ σ) :=
  (Fintype.card_congr (τ.isoEquivMatchingLabelings σ hτ hσ hsτ hcτ hsσ hcσ s c)).symm

end EllipsoidFitting.Graph.BipartiteShape

end
