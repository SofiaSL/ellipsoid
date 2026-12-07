import refactor.graph_matrices.deficit
import refactor.graph_matrices.overlap
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Counting lemmas

* **Patterns.** There are at most `n ^ n` equivalence relations on `n` points (`card_setoid_le`), so
  at most `|X| ^ |X| · |Y| ^ |Y|` overlap patterns (`card_overlapPattern_le`).
* **Pinned labelings.** Labelings that agree with a fixed one on a set `P` are labelings of the
  complement (`card_pinned`); a map whose fibers have size at most `K` has a domain at most `K` times
  its codomain (`card_le_mul_of_fiber_le`).
* **Euler.** The graph of a shape joins `a` and `b` when the edge `ab` carries a positive degree. If it
  is connected, then `|S| + |C| ≤ #edges + 1` (`card_le_card_support_add_one`); if moreover every
  edge has degree at least two, the dimension exponent is at most `|S| + 1`
  (`dimensionExponent_le`), with equality for trees all of whose edges have degree exactly two
  (`dimensionExponent_eq_of_isTree`).
-/

open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

/-! ## The number of patterns -/

instance finite_setoid (α : Type*) [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => r.r) fun _ _ h =>
    Setoid.ext fun a b => Iff.of_eq (congrFun (congrFun h a) b)

/-- An equivalence relation is determined by a choice of representative for each point. -/
theorem card_setoid_le (α : Type*) [Fintype α] :
    Nat.card (Setoid α) ≤ Fintype.card α ^ Fintype.card α := by
  classical
  let rep : Setoid α → α → α := fun r a => (Quotient.mk r a).out
  have hrep : rep.Injective := by
    intro r s h
    ext a b
    have key : ∀ t : Setoid α, t a b ↔ rep t a = rep t b := fun t => by
      simp only [rep, Quotient.out_inj, Quotient.eq]
    rw [key r, key s, h]
  calc Nat.card (Setoid α) ≤ Nat.card (α → α) := Nat.card_le_card_of_injective rep hrep
    _ = Fintype.card α ^ Fintype.card α := by rw [Nat.card_eq_fintype_card, Fintype.card_fun]

/-- **The number of overlap patterns.** -/
theorem card_overlapPattern_le {X Y : Type*} [Fintype X] [Fintype Y] (D : OverlapConstraints X Y) :
    Nat.card (OverlapPattern D) ≤
      Fintype.card X ^ Fintype.card X * Fintype.card Y ^ Fintype.card Y := by
  have hinj : (fun p : OverlapPattern D => (p.square, p.circle)).Injective :=
    fun _ _ h => OverlapPattern.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  calc Nat.card (OverlapPattern D) ≤ Nat.card (Setoid X × Setoid Y) :=
        Nat.card_le_card_of_injective _ hinj
    _ = Nat.card (Setoid X) * Nat.card (Setoid Y) := Nat.card_prod _ _
    _ ≤ _ := Nat.mul_le_mul (card_setoid_le X) (card_setoid_le Y)

/-! ## Pinned labelings and fibers -/

/-- **Pinned labelings.** The functions that agree with `g` on `P` are the functions on the complement of `P`. -/
def pinnedEquiv {α β : Type*} [DecidableEq α] (P : Finset α) (g : α → β) :
    {f : α → β // ∀ a ∈ P, f a = g a} ≃ ({a // a ∉ P} → β) where
  toFun f a := f.1 a.1
  invFun h := ⟨fun a => if ha : a ∈ P then g a else h ⟨a, ha⟩, fun a ha => dite_eq_left ha⟩
  left_inv f := Subtype.ext <| funext fun a => by
    by_cases ha : a ∈ P
    · exact (dite_eq_left ha).trans (f.2 a ha).symm
    · exact dite_eq_right ha
  right_inv h := funext fun a => dite_eq_right a.2

theorem card_pinned {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Finset α) (g : α → β) :
    Fintype.card {f : α → β // ∀ a ∈ P, f a = g a} = Fintype.card β ^ Fintype.card {a // a ∉ P} := by
  rw [← Fintype.card_fun]
  exact Fintype.card_congr (pinnedEquiv P g)

/-- **Fiber counting.** The fibers of `f` partition its domain. -/
theorem sum_card_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) :
    ∑ q, Fintype.card {a // f a = q} = Fintype.card α := by
  classical
  simp only [Fintype.card_subtype]
  exact (Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _)).symm

/-- A map whose fibers have at most `K` points has a domain at most `K` times its codomain. -/
theorem card_le_mul_of_fiber_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β)
    {K : ℕ} (hK : ∀ q, Fintype.card {a // f a = q} ≤ K) :
    Fintype.card α ≤ K * Fintype.card β := by
  rw [← sum_card_fiber f]
  calc ∑ q, Fintype.card {a // f a = q} ≤ ∑ _q : β, K := Finset.sum_le_sum fun q _ => hK q
    _ = K * Fintype.card β := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-! ## The graph of a shape -/

namespace Shape

variable (τ : Shape)

/-- The pairs whose edge carries a positive degree. -/
abbrev support : Type := {p : τ.S × τ.C // (τ.deg p.1 p.2).sum ≠ 0}

/-- The adjacency of the graph of a shape. -/
def graphAdj : τ.S ⊕ τ.C → τ.S ⊕ τ.C → Prop
  | Sum.inl a, Sum.inr b => (τ.deg a b).sum ≠ 0
  | Sum.inr b, Sum.inl a => (τ.deg a b).sum ≠ 0
  | _, _ => False

/-- **The graph of a shape**: sample and coordinate vertices, joined along edges of positive
degree. -/
def graph : SimpleGraph (τ.S ⊕ τ.C) where
  Adj := τ.graphAdj
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

@[simp] theorem graph_adj_inl_inr (a : τ.S) (b : τ.C) :
    τ.graph.Adj (Sum.inl a) (Sum.inr b) ↔ (τ.deg a b).sum ≠ 0 := Iff.rfl

@[simp] theorem graph_adj_inr_inl (a : τ.S) (b : τ.C) :
    τ.graph.Adj (Sum.inr b) (Sum.inl a) ↔ (τ.deg a b).sum ≠ 0 := Iff.rfl

@[simp] theorem not_graph_adj_inl_inl (a a' : τ.S) : ¬τ.graph.Adj (Sum.inl a) (Sum.inl a') := id

@[simp] theorem not_graph_adj_inr_inr (b b' : τ.C) : ¬τ.graph.Adj (Sum.inr b) (Sum.inr b') := id

/-- The edges of the graph are the pairs of positive degree. -/
theorem card_edgeSet : Nat.card τ.graph.edgeSet = Fintype.card τ.support := by
  rw [← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_eq_of_bijective
    (fun p => ⟨s(Sum.inl p.1.1, Sum.inr p.1.2), p.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, _⟩ ⟨⟨a', b'⟩, _⟩ h
    have h' := congrArg Subtype.val h
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rfl
  · rintro ⟨z, hz⟩
    induction z using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeSet] at hz
      cases x with
      | inl a =>
        cases y with
        | inl a' => exact (τ.not_graph_adj_inl_inl a a' hz).elim
        | inr b => exact ⟨⟨(a, b), hz⟩, rfl⟩
      | inr b =>
        cases y with
        | inl a => exact ⟨⟨(a, b), hz⟩, Subtype.ext Sym2.eq_swap⟩
        | inr b' => exact (τ.not_graph_adj_inr_inr b b' hz).elim

/-- **Euler.** A connected shape has at least `|S| + |C| - 1` edges. -/
theorem card_le_card_support_add_one (h : τ.graph.Connected) :
    Fintype.card τ.S + Fintype.card τ.C ≤ Fintype.card τ.support + 1 := by
  have := h.card_vert_le_card_edgeSet_add_one
  rwa [card_edgeSet, Nat.card_eq_fintype_card, Fintype.card_sum] at this

/-- A shape graph is a tree exactly when it is connected with `|S| + |C| - 1` edges. -/
theorem isTree_iff :
    τ.graph.IsTree ↔
      τ.graph.Connected ∧ Fintype.card τ.support + 1 = Fintype.card τ.S + Fintype.card τ.C := by
  rw [SimpleGraph.isTree_iff_connected_and_card, card_edgeSet, Nat.card_eq_fintype_card,
    Fintype.card_sum]

/-- The total degree is a sum over the pairs of positive degree. -/
theorem totalDegree_eq_sum_support :
    τ.totalDegree = ∑ p : τ.support, (τ.deg p.1.1 p.1.2).sum := by
  classical
  rw [totalDegree, ← Fintype.sum_prod_type', ← Finset.sum_subtype
    (Finset.univ.filter fun p : τ.S × τ.C => (τ.deg p.1 p.2).sum ≠ 0) (by simp)
    (fun p => (τ.deg p.1 p.2).sum)]
  exact (Finset.sum_filter_of_ne fun p _ hp => hp).symm

/-- Each edge of degree at least two contributes at least two to the total degree. -/
theorem two_mul_card_support_le (h2 : ∀ p : τ.support, 2 ≤ (τ.deg p.1.1 p.1.2).sum) :
    2 * Fintype.card τ.support ≤ τ.totalDegree := by
  rw [totalDegree_eq_sum_support, mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p _ => h2 p

/-- If every edge has degree exactly two, the total degree is twice the number of edges. -/
theorem totalDegree_eq_two_mul (h2 : ∀ p : τ.support, (τ.deg p.1.1 p.1.2).sum = 2) :
    τ.totalDegree = 2 * Fintype.card τ.support := by
  rw [totalDegree_eq_sum_support, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm]

/-- **The dimension exponent of a connected shape.** If the graph is connected and every edge has
degree at least two, then `2|S| + |C| - (total degree)/2 ≤ |S| + 1`. -/
theorem dimensionExponent_le (h : τ.graph.Connected)
    (h2 : ∀ p : τ.support, 2 ≤ (τ.deg p.1.1 p.1.2).sum) :
    τ.dimensionExponent ≤ Fintype.card τ.S + 1 := by
  have he : (Fintype.card τ.S + Fintype.card τ.C : ℚ) ≤ Fintype.card τ.support + 1 := by
    exact_mod_cast τ.card_le_card_support_add_one h
  have ht : (2 * Fintype.card τ.support : ℚ) ≤ τ.totalDegree := by
    exact_mod_cast τ.two_mul_card_support_le h2
  rw [dimensionExponent]
  linarith

/-- **Trees are extremal.** A tree all of whose edges have degree two has dimension exponent
`|S| + 1`. -/
theorem dimensionExponent_eq_of_isTree (h : τ.graph.IsTree)
    (h2 : ∀ p : τ.support, (τ.deg p.1.1 p.1.2).sum = 2) :
    τ.dimensionExponent = Fintype.card τ.S + 1 := by
  have he : (Fintype.card τ.support + 1 : ℚ) = Fintype.card τ.S + Fintype.card τ.C := by
    exact_mod_cast ((τ.isTree_iff).mp h).2
  have ht : (τ.totalDegree : ℚ) = 2 * Fintype.card τ.support := by
    exact_mod_cast τ.totalDegree_eq_two_mul h2
  rw [dimensionExponent, ht]
  linarith

end Shape

end EllipsoidFitting.GraphMatrix
