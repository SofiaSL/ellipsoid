import graph.seed.leaf_bridge
import graph.trace.overlap
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Wrap

This module collects the following parts, each in its own section:

- `wrap_product_bridge`: One wrap as an actual lifted graph product
- `wrap_telescope`: Exact finite residuals of the actual vertical graph sums
-/

/-! ## `wrap_product_bridge` -/

section

/-!
# One wrap as an actual lifted graph product

Splitting an injective wrapped labeling into its new sample label, old sample
labels, and old circle labels gives exactly the fresh-label part of
`liftMap v (constraintMap v (τ.toShape.matrix v))`. The complementary sum is
kept explicitly, with a single indicator for the union of label collisions.
All factors are the original coordinate products and Hermite polynomials.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.WrapProductBridge

private theorem sum_subtype_eq_dite {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p]
    (F : ∀ a, p a → ℝ) :
    (∑ a : {a // p a}, F a.val a.property) =
      ∑ a, if h : p a then F a h else 0 := by
  calc
    _ = ∑ a : {a // p a}, if h : p a.val then F a.val h else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact (dite_eq_left a.property).symm
    _ = ∑ a ∈ Finset.univ.filter p, if h : p a then F a h else 0 :=
      (Finset.sum_subtype (Finset.univ.filter p) (by
        intro a
        constructor
        · exact fun h => (Finset.mem_filter.mp h).2
        · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
          (fun a => if h : p a then F a h else 0)).symm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : p a <;> simp [h]

def headTailEquiv (n : ℕ) (α : Type*) :
    (Fin (n + 1) ↪ α) ≃ Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s} where
  toFun S := ⟨S 0, Fin.Embedding.tail S, by
    rintro ⟨b, hb⟩
    have hh := congrArg Fin.val (S.injective hb)
    change (b : ℕ) + 1 = 0 at hh
    omega⟩
  invFun p := Fin.Embedding.cons p.2.val p.2.property
  left_inv S := by
    apply Function.Embedding.ext
    intro b
    refine Fin.cases ?_ (fun r => ?_) b
    · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨a, s, hs⟩
    rfl

/-- Sums over embeddings of `Fin (n+1)` split into the head and an embedded tail avoiding it. -/
theorem sum_head_tail {n : ℕ} {α V : Type*}
    [Fintype α] [DecidableEq α] [AddCommMonoid V] (F : α → (Fin n ↪ α) → V) :
    (∑ S : Fin (n+1) ↪ α, F (S 0) (Fin.Embedding.tail S))=
      ∑ a : α, ∑ s : Fin n ↪ α, if a ∉ Set.range s then F a s else 0 := by
  calc
    _=∑ p : Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s}, F p.1 p.2.val :=
      Fintype.sum_equiv (headTailEquiv n α) _ _ fun _ => rfl
    _=∑ a : α, ∑ s : {s : Fin n ↪ α // a ∉ Set.range s}, F a s.val := by
      rw [Fintype.sum_sigma]
    _=_ := Finset.sum_congr rfl fun a _ =>
      (Finset.sum_subtype _ (by intro s; simp) _).symm.trans (Finset.sum_filter _ _)

private theorem sum_embedding_cons {n : ℕ} {α : Type*} [Fintype α]
    (F : (Fin (n + 1) ↪ α) → ℝ) :
    (∑ S, F S) = ∑ a : α, ∑ s : Fin n ↪ α,
      if hs : a ∉ Set.range s then F (Fin.Embedding.cons s hs) else 0 := by
  classical
  calc
    _ = ∑ p : Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s},
        F ((headTailEquiv n α).symm p) := by
      apply Fintype.sum_equiv (headTailEquiv n α)
      intro S
      exact congrArg F ((headTailEquiv n α).symm_apply_apply S).symm
    _ = ∑ a : α, ∑ s : {s : Fin n ↪ α // a ∉ Set.range s},
        F (Fin.Embedding.cons s.val s.property) := by
      rw [Fintype.sum_sigma]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact sum_subtype_eq_dite (fun s : Fin n ↪ α => a ∉ Set.range s)
        (fun s hs => F (Fin.Embedding.cons s hs))

private def prependTwo {n : ℕ} {α : Type*} (c : Fin n ↪ α) (i j : α)
    (hij : i ≠ j) (hi : i ∉ Set.range c) (hj : j ∉ Set.range c) :
    Fin (n + 2) ↪ α :=
  Fin.Embedding.cons (Fin.Embedding.cons c hj) (by
    change i ∉ Set.range (Fin.cons j c)
    rw [Fin.range_cons]
    exact fun h => h.elim hij hi)

/-- Remove the two prescribed outer labels, retaining their exact freshness
conditions on the remaining injective labeling. -/
private def boundaryEmbeddingEquiv (n : ℕ) (α : Type*) (i j : α) (hij : i ≠ j) :
    {C : Fin (n + 2) ↪ α // C 0 = i ∧ C 1 = j} ≃
      {c : Fin n ↪ α // i ∉ Set.range c ∧ j ∉ Set.range c} where
  toFun C := ⟨Fin.Embedding.tail (Fin.Embedding.tail C.val), by
    constructor
    · rintro ⟨b, hb⟩
      have hh := congrArg Fin.val (C.val.injective (hb.trans C.property.1.symm))
      change (b : ℕ) + 1 + 1 = 0 at hh
      omega
    · rintro ⟨b, hb⟩
      have hh := congrArg Fin.val (C.val.injective (hb.trans C.property.2.symm))
      change (b : ℕ) + 1 + 1 = 1 at hh
      omega⟩
  invFun c := ⟨prependTwo c.val i j hij c.property.1 c.property.2,
    by constructor <;> rfl⟩
  left_inv C := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro b
    refine Fin.cases ?_ (fun r => ?_) b
    · change i = C.val 0
      exact C.property.1.symm
    · refine Fin.cases ?_ (fun r => ?_) r
      · change j = C.val 1
        exact C.property.2.symm
      · rfl
  right_inv c := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro b
    rfl

private theorem sum_two_boundary {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (i j : α) (hij : i ≠ j) (F : (Fin (n + 2) ↪ α) → ℝ) :
    (∑ C, if C 0 = i ∧ C 1 = j then F C else 0) =
      ∑ c : Fin n ↪ α, if hc : i ∉ Set.range c ∧ j ∉ Set.range c then
        F (prependTwo c i j hij hc.1 hc.2) else 0 := by
  classical
  calc
    _ = ∑ C : {C : Fin (n + 2) ↪ α // C 0 = i ∧ C 1 = j}, F C.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by intro C; simp) _
    _ = ∑ c : {c : Fin n ↪ α // i ∉ Set.range c ∧ j ∉ Set.range c},
        F (prependTwo c.val i j hij c.property.1 c.property.2) := by
      apply Fintype.sum_equiv (boundaryEmbeddingEquiv n α i j hij)
      intro C
      exact congrArg
        (fun C : {C : Fin (n + 2) ↪ α // C 0 = i ∧ C 1 = j} => F C.val)
        ((boundaryEmbeddingEquiv n α i j hij).symm_apply_apply C).symm
    _ = _ :=
      sum_subtype_eq_dite
        (fun c : Fin n ↪ α => i ∉ Set.range c ∧ j ∉ Set.range c)
        (fun c hc => F (prependTwo c i j hij hc.1 hc.2))

private theorem wrap_index_old (τ : FramedShape) (b : Fin τ.squares)
    (u : Fin (τ.interior + 2)) :
    τ.wrap.edge ((b : ℕ) + 1) ((u : ℕ) + 1 + 1) = τ.edge b u := by
  have hb : (b : ℕ) + 1 ≠ 0 := by omega
  have hu : 2 ≤ (u : ℕ) + 1 + 1 := by omega
  have husub : (u : ℕ) + 1 + 1 - 2 = u := by omega
  change (if (b : ℕ) + 1 = 0 then
      if (u : ℕ) + 1 + 1 < 4 then 1 else 0
    else if 2 ≤ (u : ℕ) + 1 + 1 then
      τ.value ((b : ℕ) + 1 - 1) ((u : ℕ) + 1 + 1 - 2) else 0) = τ.edge b u
  simp only [hb, hu, husub, ite_false, ite_true, Nat.add_sub_cancel]
  change (if (b : ℕ) < τ.squares ∧ (u : ℕ) < τ.interior + 2 then
    τ.edge b u else 0) = τ.edge b u
  exact ite_eq_left ⟨b.isLt, u.isLt⟩

private theorem wrap_root_product (τ : FramedShape) {d : ℕ} (x : Fin d → ℝ)
    (C : Fin (τ.interior + 4) ↪ Fin d) :
    (∏ u : Fin (τ.interior + 4),
      (sampleHermite d (τ.wrap.edge 0 u)).eval (x (C u))) =
      x (C 0) * x (C 1) * x (C 2) * x (C 3) := by
  change (∏ u : Fin (τ.interior + 4),
    (sampleHermite d (if (u : ℕ) < 4 then 1 else 0)).eval (x (C u))) = _
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hrest : (∏ u : Fin τ.interior,
      (sampleHermite d
        (if (u.succ.succ.succ.succ : Fin (τ.interior + 4)).val < 4 then 1 else 0)).eval
          (x (C u.succ.succ.succ.succ))) = 1 := by
    apply Finset.prod_eq_one
    intro u _
    have hu : ¬(u.succ.succ.succ.succ : Fin (τ.interior + 4)).val < 4 := by
      change ¬(u : ℕ) + 1 + 1 + 1 + 1 < 4
      omega
    simp only [hu, ite_false, sampleHermite_zero, eval_one]
  rw [hrest]
  norm_num only [sampleHermite, eval_X, Fin.val_zero, Fin.val_succ, mul_one]
  simp only [ite_true, sampleHermite_one, eval_X]
  change x (C 0) * (x (C 1) * (x (C 2) * x (C 3))) =
    x (C 0) * x (C 1) * x (C 2) * x (C 3)
  ring

private theorem wrap_old_row_product (τ : FramedShape) {d : ℕ} (x : Fin d → ℝ)
    (C : Fin (τ.interior + 4) ↪ Fin d) (b : Fin τ.squares) :
    (∏ u : Fin (τ.interior + 4),
      (sampleHermite d (τ.wrap.edge ((b : ℕ) + 1) u)).eval (x (C u))) =
      ∏ u : Fin (τ.interior + 2),
        (sampleHermite d (τ.edge b u)).eval (x (C u.succ.succ)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hzero : τ.wrap.edge ((b : ℕ) + 1) 0 = 0 := by
    simp [FramedShape.wrap]
  have hone : τ.wrap.edge ((b : ℕ) + 1) 1 = 0 := by
    simp [FramedShape.wrap]
  change (sampleHermite d (τ.wrap.edge ((b : ℕ) + 1) 0)).eval (x (C 0)) *
      ((sampleHermite d (τ.wrap.edge ((b : ℕ) + 1) 1)).eval (x (C 1)) *
        ∏ u : Fin (τ.interior + 2),
          (sampleHermite d (τ.wrap.edge ((b : ℕ) + 1) ((u : ℕ) + 1 + 1))).eval
            (x (C u.succ.succ))) = _
  simp only [hzero, hone, sampleHermite_zero, eval_one, one_mul]
  apply Finset.prod_congr rfl
  intro u _
  rw [wrap_index_old]

private noncomputable def oldWeight (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior + 2) ↪ Fin d) : ℝ :=
  ∏ b : Fin τ.squares, ∏ u : Fin (τ.interior + 2),
    (sampleHermite d (τ.edge b u)).eval (v (s b) (c u))

private noncomputable def wrapWeight (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares + 1) ↪ Fin m)
    (C : Fin (τ.interior + 4) ↪ Fin d) : ℝ :=
  ∏ b : Fin (τ.squares + 1), ∏ u : Fin (τ.interior + 4),
    (sampleHermite d (τ.wrap.edge b u)).eval (v (S b) (C u))

private theorem wrapWeight_factorization (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares + 1) ↪ Fin m)
    (C : Fin (τ.interior + 4) ↪ Fin d) :
    wrapWeight τ v S C =
      v (S 0) (C 0) * v (S 0) (C 1) * v (S 0) (C 2) * v (S 0) (C 3) *
        oldWeight τ v (Fin.Embedding.tail S)
          (Fin.Embedding.tail (Fin.Embedding.tail C)) := by
  change (∏ b : Fin (τ.squares + 1), ∏ u : Fin (τ.interior + 4),
    (sampleHermite d (τ.wrap.edge b u)).eval (v (S b) (C u))) = _
  rw [Fin.prod_univ_succ]
  change (∏ u : Fin (τ.interior + 4),
      (sampleHermite d (τ.wrap.edge 0 u)).eval (v (S 0) (C u))) *
    (∏ b : Fin τ.squares, ∏ u : Fin (τ.interior + 4),
      (sampleHermite d (τ.wrap.edge ((b : ℕ) + 1) u)).eval (v (S b.succ) (C u))) = _
  rw [wrap_root_product]
  congr 1
  change (∏ b : Fin τ.squares, ∏ u : Fin (τ.interior + 4),
    (sampleHermite d (τ.wrap.edge ((b : ℕ) + 1) u)).eval (v (S b.succ) (C u))) =
      ∏ b : Fin τ.squares, ∏ u : Fin (τ.interior + 2),
        (sampleHermite d (τ.edge b u)).eval (v (S b.succ) (C u.succ.succ))
  apply Finset.prod_congr rfl
  intro b _
  exact wrap_old_row_product τ (v (S b.succ)) C b

/-- Exact weight factorization of a wrapped injective labeling. -/
theorem wrap_labelingWeight (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares + 1) ↪ Fin m)
    (C : Fin (τ.interior + 4) ↪ Fin d) :
    τ.wrap.toShape.labelingWeight v S C =
      v (S 0) (C 0) * v (S 0) (C 1) * v (S 0) (C 2) * v (S 0) (C 3) *
        τ.toShape.labelingWeight v (Fin.Embedding.tail S)
          (Fin.Embedding.tail (Fin.Embedding.tail C)) :=
  wrapWeight_factorization τ v S C

/-- Freshness is the conjunction of the new sample label and both new
coordinate labels being absent from the old injective labelings. -/
def wrapFresh (τ : FramedShape) {d m : ℕ} (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) : Prop :=
  a ∉ Set.range s ∧ i ∉ Set.range c ∧ j ∉ Set.range c

theorem not_wrapFresh_iff (τ : FramedShape) {d m : ℕ} (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) :
    ¬wrapFresh τ a s c i j ↔
      a ∈ Set.range s ∨ i ∈ Set.range c ∨ j ∈ Set.range c := by
  simp only [wrapFresh, not_and_or, not_not]

noncomputable def interaction (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (a : Fin m) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior + 2) ↪ Fin d) (i j : Fin d) : ℝ :=
  v a i * v a j * v a (c τ.toShape.left) * v a (c τ.toShape.right) *
    τ.toShape.labelingWeight v s c

/-- Actual graph evaluation is exactly the fresh part of the product sum. -/
theorem wrap_matrix_apply_of_ne (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    τ.wrap.toShape.matrix v i j =
      ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
        ∑ c : Fin (τ.interior + 2) ↪ Fin d,
          if wrapFresh τ a s c i j then interaction τ v a s c i j else 0 := by
  change (∑ S : Fin (τ.squares + 1) ↪ Fin m,
    ∑ C : Fin (τ.interior + 4) ↪ Fin d,
      if C 0 = i ∧ C 1 = j then wrapWeight τ v S C else 0) = _
  rw [sum_embedding_cons]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : a ∉ Set.range s
  · rw [dite_eq_left hs]
    change (∑ C : Fin ((τ.interior + 2) + 2) ↪ Fin d,
      if C 0 = i ∧ C 1 = j then wrapWeight τ v (Fin.Embedding.cons s hs) C else 0) = _
    calc
      _ = ∑ c : Fin (τ.interior + 2) ↪ Fin d,
          if hc : i ∉ Set.range c ∧ j ∉ Set.range c then
            wrapWeight τ v (Fin.Embedding.cons s hs)
              (prependTwo c i j hij hc.1 hc.2) else 0 :=
        sum_two_boundary (n := τ.interior + 2) i j hij
          (fun C => wrapWeight τ v (Fin.Embedding.cons s hs) C)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : i ∉ Set.range c ∧ j ∉ Set.range c
        · rw [dite_eq_left hc, ite_eq_left (show wrapFresh τ a s c i j from ⟨hs, hc⟩)]
          rw [wrapWeight_factorization]
          rfl
        · rw [dite_eq_right hc, ite_eq_right (show ¬wrapFresh τ a s c i j from fun h => hc h.2)]
  · rw [dite_eq_right hs]
    symm
    apply Finset.sum_eq_zero
    intro c _
    exact ite_eq_right (fun h => hs h.1)

private theorem constraint_single {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (a : Fin m) (i j : Fin d) :
    constraintMap v (Matrix.single i j 1) a = v a i * v a j := by
  simp only [constraintMap_apply, Matrix.single_mulVec_eq, one_mul,
    dotProduct_smul, dotProduct_single_one, smul_eq_mul]
  ring

/-- Constraint evaluation with the two boundary indicators summed out. -/
theorem constraint_graph_labeling_sum (τ : BipartiteShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (a : Fin m) :
    constraintMap v (τ.matrix v) a =
      ∑ s : Fin τ.squares ↪ Fin m, ∑ c : Fin τ.circles ↪ Fin d,
        v a (c τ.left) * v a (c τ.right) * τ.labelingWeight v s c := by
  rw [OriginalEstimatesProof.graph_matrix_eq_sum_units]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  simp_rw [constraint_single]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The unrestricted sum is the actual lifted constraint product. -/
theorem lift_constraint_graph_apply (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    (liftMap v (constraintMap v (τ.toShape.matrix v))) i j =
      ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
        ∑ c : Fin (τ.interior + 2) ↪ Fin d, interaction τ v a s c i j := by
  rw [liftMap_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  simp_rw [constraint_graph_labeling_sum]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  unfold interaction
  let s' : Fin τ.squares ↪ Fin m := s
  let c' : Fin (τ.interior + 2) ↪ Fin d := c
  change v a (c' τ.toShape.left) * v a (c' τ.toShape.right) *
      τ.toShape.labelingWeight v s' c' * (v a i * v a j) =
    v a i * v a j * v a (c' τ.toShape.left) * v a (c' τ.toShape.right) *
      τ.toShape.labelingWeight v s' c'
  ring

/-- One indicator for the union of the repeated sample-label and coordinate-
label cases. Simultaneous repetitions contribute once. -/
noncomputable def wrapCollision (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if ¬wrapFresh τ a s c i j then interaction τ v a s c i j else 0

theorem wrapCollision_apply_of_ne (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    wrapCollision τ v i j =
      ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
        ∑ c : Fin (τ.interior + 2) ↪ Fin d,
          if a ∈ Set.range s ∨ i ∈ Set.range c ∨ j ∈ Set.range c then
            interaction τ v a s c i j else 0 := by
  simp only [wrapCollision, ite_eq_right hij]
  simp_rw [not_wrapFresh_iff]

/-- The exact one-wrap product bridge, retaining all forbidden labels. -/
theorem wrap_matrix_eq_offdiag_lift_constraint_sub (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    τ.wrap.toShape.matrix v =
      SeedAlgebra.seedOffDiag (liftMap v (constraintMap v (τ.toShape.matrix v))) -
        wrapCollision τ v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [FramedShape.matrix_diag_eq_zero, Matrix.sub_apply,
      SeedAlgebra.seedOffDiag, wrapCollision, ite_true, sub_self]
  · rw [wrap_matrix_apply_of_ne τ v i j hij]
    simp only [Matrix.sub_apply, SeedAlgebra.seedOffDiag, wrapCollision, ite_eq_right hij]
    rw [lift_constraint_graph_apply]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hf : wrapFresh τ a s c i j <;> simp [hf]

end EllipsoidFitting.Graph.WrapProductBridge

end

/-! ## `wrap_telescope` -/

section

/-!
# Exact finite residuals of the actual vertical graph sums

The one-wrap identity telescopes along the actual signed stem matrices.
The collision sum is retained in full: it includes leading contractions as
well as higher Hermite terms. The padded raw-cut identities retain both
endpoint levels, with their distinct existing multipliers. These statements
make no smallness assertion about any collision or terminal term.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.WrapTelescope

open ProperRecursion VerticalRawEvaluation WrapProductBridge

private noncomputable def offDiagonalLinearMap (d : ℕ) : Mat d →ₗ[ℝ] Mat d where
  toFun := SeedAlgebra.seedOffDiag
  map_add' X Y := by
    ext i j
    by_cases hij : i = j <;>
      simp [SeedAlgebra.seedOffDiag, hij, Matrix.add_apply]
  map_smul' c X := by
    ext i j
    by_cases hij : i = j <;>
      simp [SeedAlgebra.seedOffDiag, hij, Matrix.smul_apply]

/-- The actual lifted constraint product, with its diagonal removed. -/
noncomputable def offdiagLiftConstraint {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    Mat d →ₗ[ℝ] Mat d :=
  (offDiagonalLinearMap d).comp ((liftMap v).comp (constraintMap v))

theorem offdiagLiftConstraint_apply {d m : ℕ} (v : Fin m → Fin d → ℝ) (X : Mat d) :
    offdiagLiftConstraint v X = SeedAlgebra.seedOffDiag (liftMap v (constraintMap v X)) :=
  rfl

end EllipsoidFitting.Graph.WrapTelescope

end
