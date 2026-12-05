import graph.original.estimates_budgets
import graph.vertical.raw_evaluation
import graph.horizontal.scaling

/-!
# Tail variance

This module collects the following parts, each in its own section:

- `coarse_envelope`
- `quarter_coarse_envelope`
- `branch_budget`
- `tail_variance`: Geometric variance of the two explicit vertical tails
-/

/-! ## `tail_variance` -/

section

/-! # Geometric variance of the two explicit vertical tails

The fixed-root-path coefficient vector `pathLevel` is assembled from the
actual supported child tuples; summed over the path lengths it is one proper
recursion step (`sum_pathLevel_apply`). Its ordered squared mass factors
exactly into the MP path weight and the offspring polynomial at the retained
mass. The concrete graph counting bound then gives a geometric leading
variance, without an exponential L1 loss.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalTailVariance
open Quantitative ProperRecursion VerticalRawEvaluation

noncomputable def orderedMass (γ : ℝ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ t ∈ f.support, γ ^ t.cost * (f t) ^ 2

abbrev PathChoice (f : DerivationTree →₀ ℝ) (D : ℕ) :=
  Σ j : Fin (D + 1), (Fin j.val → f.support)

namespace PathChoice

def tree {f : DerivationTree →₀ ℝ} {D : ℕ} (l : ℕ) (a : PathChoice f D) : DerivationTree :=
  .node l (List.ofFn (fun i => (a.2 i).val))

noncomputable def coefficient {f : DerivationTree →₀ ℝ} {D : ℕ}
    (b : ℕ → ℝ) (l : ℕ) (a : PathChoice f D) : ℝ :=
  b a.1.val * (-1) ^ l * ∏ i, f (a.2 i).val

theorem tree_injective (f : DerivationTree →₀ ℝ) (D l : ℕ) :
    Function.Injective (tree (f := f) (D := D) l) := by
  intro ⟨j, cs⟩ ⟨k, ds⟩ h
  have ht := (DerivationTree.node.inj h).2
  have hj : j = k := Fin.ext (by simpa using congrArg List.length ht)
  subst k
  have hc : cs = ds := by
    funext i
    exact Subtype.ext (congrFun (List.ofFn_injective ht) i)
  subst ds
  rfl

theorem mass_factor (γ : ℝ) (b : ℕ → ℝ) {f : DerivationTree →₀ ℝ} {D : ℕ}
    (l : ℕ) (a : PathChoice f D) :
    γ ^ (a.tree l).cost * (a.coefficient b l) ^ 2 =
      γ ^ (l + 1) * b a.1.val ^ 2 *
        ∏ i, γ ^ (a.2 i).val.cost * (f (a.2 i).val) ^ 2 := by
  have hsign : ((-1 : ℝ) ^ l) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  simp only [tree, coefficient, DerivationTree.cost_node, List.map_ofFn,
    List.sum_ofFn, Function.comp_def, mul_pow, hsign, mul_one,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow, pow_add]
  ring

end PathChoice

/-- The actual finite signed coefficient vector at a fixed root path length. -/
noncomputable def pathLevel (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) (l : ℕ) :
    DerivationTree →₀ ℝ :=
  ∑ a : PathChoice f D, Finsupp.single (a.tree l) (a.coefficient b l)

theorem pathLevel_apply_choice (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) (l : ℕ)
    (a : PathChoice f D) : pathLevel b D f l (a.tree l) = a.coefficient b l := by
  simp only [pathLevel, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single a]
  · exact Finsupp.single_eq_same
  · intro c hc hca
    apply Finsupp.single_eq_of_ne'
    exact fun he => hca (PathChoice.tree_injective f D l he)
  · simp

theorem pathLevel_support_exists (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) (l : ℕ)
    (t : DerivationTree) (ht : t ∈ (pathLevel b D f l).support) :
    ∃ a : PathChoice f D, a.tree l = t := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp ht
  simp only [pathLevel, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finsupp.single_eq_of_ne'
  exact fun he => hn ⟨a, he⟩

/-- Summed over the allowed path lengths, the path levels are exactly one
proper recursion step applied to `f`.

Component: Vertical records. -/
theorem sum_pathLevel_apply (b : ℕ → ℝ) (L D : ℕ) (f : DerivationTree →₀ ℝ)
    (t : DerivationTree) :
    (∑ l ∈ Finset.range (L + 1), pathLevel b D f l) t = stepCoefficient b L D f t := by
  rw [Finsupp.finsetSum_apply]
  by_cases h : ∃ l ≤ L, ∃ a : PathChoice f D, a.tree l = t
  · obtain ⟨l, hl, a, rfl⟩ := h
    rw [Finset.sum_eq_single l, pathLevel_apply_choice]
    · rcases a with ⟨j, cs⟩
      simp only [PathChoice.coefficient, PathChoice.tree, stepCoefficient, List.length_ofFn,
        hl, Nat.le_of_lt_succ j.isLt, and_self, ite_true, List.map_ofFn, List.prod_ofFn,
        Function.comp_def]
    · intro l' _ hl'
      apply Finsupp.notMem_support_iff.mp
      intro hs
      obtain ⟨a', ha'⟩ := pathLevel_support_exists b D f l' _ hs
      exact hl' (DerivationTree.node.inj ha').1
    · exact fun hl' => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hl'
  · have hz : stepCoefficient b L D f t = 0 := by
      obtain ⟨l, ts⟩ := t
      by_contra hne
      have hroot : l ≤ L ∧ ts.length ≤ D := by
        by_contra hn
        exact hne (by simp [stepCoefficient, hn])
      have hp : (ts.map f).prod ≠ 0 := fun hz => hne (by simp [stepCoefficient, hz])
      have hc (i : Fin ts.length) : ts.get i ∈ f.support := by
        apply Finsupp.mem_support_iff.mpr
        intro hz
        exact hp (List.prod_eq_zero_iff.mpr
          (List.mem_map.mpr ⟨ts.get i, List.get_mem ts i, hz⟩))
      exact h ⟨l, hroot.1, ⟨⟨ts.length, by omega⟩, fun i => ⟨ts.get i, hc i⟩⟩,
        by simp only [PathChoice.tree, List.ofFn_get]⟩
    rw [hz]
    apply Finset.sum_eq_zero
    intro l hl
    apply Finsupp.notMem_support_iff.mp
    intro hs
    obtain ⟨a, ha⟩ := pathLevel_support_exists b D f l t hs
    exact h ⟨l, Nat.le_of_lt_succ (Finset.mem_range.mp hl), a, ha⟩

/-- The tuple encoding is injective before graph quotienting, so its exact
ordered mass is obtained by summing the actual tuple coefficients. -/
theorem pathLevel_mass_reindex (γ : ℝ) (b : ℕ → ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) (l : ℕ) :
    orderedMass γ (pathLevel b D f l) =
      ∑ a : PathChoice f D, γ ^ (a.tree l).cost * (a.coefficient b l) ^ 2 := by
  let U := (Finset.univ : Finset (PathChoice f D)).image (PathChoice.tree l)
  have hsub : (pathLevel b D f l).support ⊆ U := by
    intro t ht
    obtain ⟨a, rfl⟩ := pathLevel_support_exists b D f l t ht
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  calc
    _ = ∑ t ∈ U, γ ^ t.cost * (pathLevel b D f l t) ^ 2 := by
      apply Finset.sum_subset hsub
      intro t ht hnt
      simp [Finsupp.notMem_support_iff.mp hnt]
    _ = ∑ a : PathChoice f D,
        γ ^ (a.tree l).cost * (pathLevel b D f l (a.tree l)) ^ 2 :=
      Finset.sum_image (fun a ha c hc he => PathChoice.tree_injective f D l he)
    _ = _ := by simp only [pathLevel_apply_choice]

/-- Exact finite offspring-polynomial identity for one root path length. -/
theorem pathLevel_mass (γ : ℝ) (b : ℕ → ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) (l : ℕ) :
    orderedMass γ (pathLevel b D f l) =
      γ ^ (l + 1) * ∑ j : Fin (D + 1), b j.val ^ 2 * orderedMass γ f ^ j.val := by
  have hm : (∑ t : f.support, γ ^ t.val.cost * (f t.val) ^ 2) = orderedMass γ f :=
    by simpa only [orderedMass] using
      (Finset.sum_coe_sort f.support (fun t => γ ^ t.cost * (f t) ^ 2))
  rw [pathLevel_mass_reindex, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [PathChoice.mass_factor]
  rw [← Finset.mul_sum, mul_assoc]
  congr 1
  rw [← Fintype.sum_pow (fun t : f.support => γ ^ t.val.cost * (f t.val) ^ 2) j.val, hm]

/-- The zero linear mode ensures that every supported tail graph is proper. -/
theorem pathLevel_support_proper (b : ℕ → ℝ) (hb : b 1 = 0) (D : ℕ)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t) (l : ℕ)
    (t : DerivationTree) (ht : t ∈ (pathLevel b D f l).support) : Cactus.Proper t := by
  obtain ⟨a, rfl⟩ := pathLevel_support_exists b D f l t ht
  have ha : a.coefficient b l ≠ 0 := by
    rw [← pathLevel_apply_choice b D f l a]
    exact Finsupp.mem_support_iff.mp ht
  change Cactus.Proper (.node l (List.ofFn (fun i => (a.2 i).val)))
  rw [Cactus.Proper.node_iff, List.length_ofFn, List.forall_mem_ofFn_iff]
  refine ⟨?_, fun i => hf _ (a.2 i).property⟩
  intro hj
  exact ha (by simp [PathChoice.coefficient, hj, hb])

/-- With retained mass at most one, a fixed root path has no coefficient-
growth penalty in its squared mass. -/
theorem pathLevel_mass_le (γ : ℝ) (hγ : 0 ≤ γ) (b : ℕ → ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) (hM : orderedMass γ f ≤ 1) (l : ℕ) :
    orderedMass γ (pathLevel b D f l) ≤ γ ^ (l + 1) * ∑ j : Fin (D + 1), b j.val ^ 2 := by
  rw [pathLevel_mass]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ _)
  apply Finset.sum_le_sum
  intro j hj
  have hnon : 0 ≤ orderedMass γ f :=
    Finset.sum_nonneg (fun t _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (pow_le_one₀ hnon hM) (sq_nonneg (b j.val))

/-- A fixed-arity slice of one actual path level. -/
noncomputable def pathArity (b : ℕ → ℝ) (f : DerivationTree →₀ ℝ) (l j : ℕ) :
    DerivationTree →₀ ℝ :=
  ∑ cs : Fin j → f.support,
    Finsupp.single (.node l (List.ofFn (fun i => (cs i).val)))
      (b j * (-1) ^ l * ∏ i, f (cs i).val)

theorem pathLevel_eq_arities (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) (l : ℕ) :
    pathLevel b D f l = ∑ j : Fin (D + 1), pathArity b f l j.val := by
  simp only [pathLevel, Fintype.sum_sigma, PathChoice.tree, PathChoice.coefficient, pathArity]

@[simp] theorem pathArity_zero (b : ℕ → ℝ) (f : DerivationTree →₀ ℝ) (l : ℕ) :
    pathArity b f l 0 = Finsupp.single (.node l []) (b 0 * (-1) ^ l) := by
  simp [pathArity]

@[simp] theorem pathArity_one (b : ℕ → ℝ) (hb : b 1 = 0)
    (f : DerivationTree →₀ ℝ) (l : ℕ) : pathArity b f l 1 = 0 := by simp [pathArity, hb]

theorem evaluate_pathArity_pos {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (f : DerivationTree →₀ ℝ) (l j : ℕ) (hj : 0 < j) :
    evaluate v (pathArity b f l j) =
      b j • verticalLevel v l (properHorizontalChain f j) := by
  simp only [pathArity, map_sum, evaluate_derivation_single, verticalLevel,
    properHorizontalChain, Finsupp.linearCombination_single, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro cs hcs
  rw [encode_assembled_nonempty f l j hj cs]
  congr 1
  ring

theorem evaluate_pathArity_zero {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (f : DerivationTree →₀ ℝ) (l : ℕ) :
    evaluate v (pathArity b f l 0) = b 0 • seedLevel v l := by
  rw [pathArity_zero, evaluate_derivation_single]
  simp only [Cactus.encode, List.map_nil, FramedShape.terminal, seedLevel, smul_smul]

/-- Identification with the actual seed and nonlinear horizontal polynomial
at exactly one path length, before any matrix-norm input is applied. -/
theorem evaluate_pathLevel {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (hb : b 1 = 0) (D : ℕ) (f : DerivationTree →₀ ℝ) (l : ℕ) :
    evaluate v (pathLevel b D f l) =
      b 0 • seedLevel v l + verticalLevel v l (properHorizontalPolynomial b D f) := by
  rw [pathLevel_eq_arities, map_sum]
  simp only [properHorizontalPolynomial, map_sum, Finset.sum_filter]
  have hs (j : Fin (D + 1)) :
      evaluate v (pathArity b f l j.val) =
        (if j = 0 then b 0 • seedLevel v l else 0) +
        (if 2 ≤ j.val then b j.val • verticalLevel v l (properHorizontalChain f j.val) else 0) := by
    by_cases h0 : j = 0
    · subst j
      simpa only [Fin.val_zero, ite_true, Nat.reduceLeDiff, ite_false, add_zero]
        using evaluate_pathArity_zero v b f l
    · by_cases h1 : j.val = 1
      · simp [h0, h1, pathArity_one b hb]
      · have h2 : 2 ≤ j.val := by have hv : j.val ≠ 0 := fun h => h0 (Fin.ext h); omega
        simp only [h0, h2, ite_false, ite_true, zero_add]
        exact evaluate_pathArity_pos v b f l j.val (by omega)
  rw [Finset.sum_congr rfl (fun j _ => hs j), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> simp

/-- The two additional path levels enlarge graph size only by two squares. -/
theorem pathLevel_support_cost (b : ℕ → ℝ) (D S : ℕ) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, t.cost ≤ S) (l : ℕ)
    (t : DerivationTree) (ht : t ∈ (pathLevel b D f l).support) :
    t.cost ≤ 1 + l + D * S := by
  obtain ⟨a, rfl⟩ := pathLevel_support_exists b D f l t ht
  apply DerivationTree.outer_cost_le
  · simpa only [List.length_ofFn] using Nat.le_of_lt_succ a.1.isLt
  · intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    exact hf _ (a.2 i).property

end EllipsoidFitting.Graph.VerticalTailVariance

end
