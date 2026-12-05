import graph.separation

/-!
# Parent pairs

Intrinsic parent pairs of encoded cactus graphs
-/

/-! ## `parent_pairs` -/

section

/-!
# Intrinsic parent pairs of encoded cactus graphs

Every square has exactly two incident circles in the exterior component after
that square is deleted. Both incidences have Fourier index one. The parent pair
is therefore intrinsic to the boundary-marked graph and is transported along
every row-surjective embedding that preserves exterior sides
(`Embedding.hasParentPair`).
-/

namespace EllipsoidFitting.Graph
namespace BipartiteShape

def HasParentPair (τ : BipartiteShape) (a : Fin τ.squares) : Prop :=
  ∃ l r : Fin τ.circles, l ≠ r ∧ τ.index a l = 1 ∧ τ.index a r = 1 ∧
    ∀ c, (τ.index a c ≠ 0 ∧ τ.ExteriorVertex a (.inr c)) ↔ c = l ∨ c = r

def ParentPairs (τ : BipartiteShape) : Prop := ∀ a, τ.HasParentPair a

theorem Embedding.hasParentPair {τ σ : BipartiteShape} (e : Embedding τ σ)
    (hrow : e.RowSurjective) (a : Fin τ.squares)
    (hext : ∀ x, σ.ExteriorVertex (e.square a) (e.vertexEmbedding x) ↔ τ.ExteriorVertex a x)
    (ha : τ.HasParentPair a) : σ.HasParentPair (e.square a) := by
  obtain ⟨l, r, hlr, hl, hr, hp⟩ := ha
  refine ⟨e.circle l, e.circle r, e.circle.injective.ne hlr, ?_, ?_, ?_⟩
  · rw [e.edge, hl]
  · rw [e.edge, hr]
  · intro c
    constructor
    · rintro ⟨hc, he⟩
      obtain ⟨b, rfl⟩ := hrow a c hc
      have hb : τ.index a b ≠ 0 ∧ τ.ExteriorVertex a (.inr b) :=
        ⟨by simpa only [e.edge] using hc, (hext (.inr b)).mp he⟩
      rcases (hp b).mp hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨by rw [e.edge, hl]; decide, ?_⟩
        exact (hext (.inr l)).mpr ((hp l).mpr (Or.inl rfl)).2
      · refine ⟨by rw [e.edge, hr]; decide, ?_⟩
        exact (hext (.inr r)).mpr ((hp r).mpr (Or.inr rfl)).2

end BipartiteShape
namespace FramedShape

/-- The square numbered zero in a nonempty framed shape. -/
def rootSquare (τ : FramedShape) (hs : 0 < τ.squares) : Fin τ.toShape.squares := ⟨0, hs⟩

/-- Deleting the root isolates the two exterior boundary circles. -/
theorem root_exteriorCircle_iff (τ : FramedShape) (hτ : τ.RootedBoundary)
    (hs : 0 < τ.squares) (c : Fin τ.toShape.circles) :
    τ.toShape.ExteriorVertex (rootSquare τ hs) (.inr c) ↔
      c = τ.toShape.left ∨ c = τ.toShape.right := by
  have hisolated (b : Fin τ.toShape.circles) (hb : b = τ.toShape.left ∨ b = τ.toShape.right)
      (z : τ.toShape.Vertex) : ¬τ.toShape.AvoidStep (.inl (rootSquare τ hs)) (.inr b) z := by
    rintro ⟨_, hz, hadj⟩
    cases z with
    | inr d => exact hadj
    | inl a =>
      have hne : (a : ℕ) ≠ 0 := by
        intro h
        exact hz (congrArg Sum.inl (Fin.ext h))
      change τ.edge a b ≠ 0 at hadj
      rcases hb with rfl | rfl
      · have h := (hτ a).1
        simp only [ite_eq_right hne] at h
        exact hadj h
      · have h := (hτ a).2
        simp only [ite_eq_right hne] at h
        exact hadj h
  constructor
  · rintro (hl | hr)
    · have h := hl.eq_of_isolated (hisolated _ (Or.inl rfl))
      exact Or.inl (Sum.inr.inj h).symm
    · have h := hr.eq_of_isolated (hisolated _ (Or.inr rfl))
      exact Or.inr (Sum.inr.inj h).symm
  · rintro (rfl | rfl)
    · exact Or.inl .refl
    · exact Or.inr .refl

private theorem rooted_hasParentPair (τ : FramedShape) (hτ : τ.RootedBoundary)
    (hs : 0 < τ.squares) : τ.toShape.HasParentPair (rootSquare τ hs) := by
  have hl : τ.toShape.index (rootSquare τ hs) τ.toShape.left = 1 := (hτ 0).1
  have hr : τ.toShape.index (rootSquare τ hs) τ.toShape.right = 1 := (hτ 0).2
  refine ⟨τ.toShape.left, τ.toShape.right, τ.boundary_distinct, hl, hr, ?_⟩
  intro c
  constructor
  · intro h
    exact (root_exteriorCircle_iff τ hτ hs c).mp h.2
  · intro h
    refine ⟨?_, (root_exteriorCircle_iff τ hτ hs c).mpr h⟩
    rcases h with rfl | rfl
    · rw [hl]; decide
    · rw [hr]; decide

theorem leaf_parentPairs : leaf.toShape.ParentPairs := by
  intro a
  have ha : a = rootSquare leaf (by decide) := by
    apply Fin.ext
    have h : (a : ℕ) < 1 := a.isLt
    change (a : ℕ) = 0
    omega
  subst a
  exact rooted_hasParentPair leaf leaf_rootedBoundary (by decide)

theorem wrap_parentPairs {τ : FramedShape} (hτ : τ.toShape.ParentPairs) :
    τ.wrap.toShape.ParentPairs := by
  intro s
  have hsq : 0 < τ.wrap.squares := by simp [wrap]
  by_cases hs0 : (s : ℕ) = 0
  · have hs : s = rootSquare τ.wrap hsq := Fin.ext hs0
    subst s
    exact rooted_hasParentPair _ (wrap_rootedBoundary τ) hsq
  · have hs : (s : ℕ) < τ.squares + 1 := s.isLt
    let a : Fin τ.toShape.squares := ⟨(s : ℕ) - 1, by change _ < τ.squares; omega⟩
    have he : τ.wrapEmbedding.square a = s := by
      apply Fin.ext
      change (s : ℕ) - 1 + 1 = (s : ℕ)
      omega
    rw [← he]
    exact τ.wrapEmbedding.hasParentPair (wrapEmbedding_rowSurjective τ) a
      (wrap_exteriorVertex_iff τ a) (hτ a)

theorem join_parentPairs {τ σ : FramedShape}
    (hτ : τ.toShape.ParentPairs) (hσ : σ.toShape.ParentPairs)
    (hcτ : τ.toShape.BoundaryConnected) (hcσ : σ.toShape.BoundaryConnected) :
    (join τ σ).toShape.ParentPairs := by
  intro s
  have hs : (s : ℕ) < τ.squares + σ.squares := s.isLt
  by_cases hsτ : (s : ℕ) < τ.squares
  · let a : Fin τ.toShape.squares := ⟨s, hsτ⟩
    have he : (joinLeftEmbedding τ σ).square a = s := Fin.ext rfl
    rw [← he]
    exact (joinLeftEmbedding τ σ).hasParentPair (joinLeftEmbedding_rowSurjective τ σ) a
      (joinLeft_exteriorVertex_iff τ σ hcσ a) (hτ a)
  · let a : Fin σ.toShape.squares := ⟨(s : ℕ) - τ.squares, by change _ < σ.squares; omega⟩
    have he : (joinRightEmbedding τ σ).square a = s := by
      apply Fin.ext
      change (s : ℕ) - τ.squares + τ.squares = (s : ℕ)
      omega
    rw [← he]
    exact (joinRightEmbedding τ σ).hasParentPair (joinRightEmbedding_rowSurjective τ σ) a
      (joinRight_exteriorVertex_iff τ σ hcτ a) (hσ a)

theorem chain_parentPairs {ts : List FramedShape} (hne : ts ≠ [])
    (h : ∀ τ ∈ ts, τ.toShape.ParentPairs) (hc : ∀ τ ∈ ts, τ.toShape.BoundaryConnected) :
    (chain ts).toShape.ParentPairs := by
  match ts with
  | [] => contradiction
  | [τ] => exact h τ (by simp)
  | τ :: σ :: ts =>
    exact join_parentPairs (h τ (by simp))
      (chain_parentPairs (by simp) (by intro q hq; exact h q (by simp [hq]))
        (by intro q hq; exact hc q (by simp [hq])))
      (hc τ (by simp))
      (chain_boundaryConnected (by simp) (by intro q hq; exact hc q (by simp [hq])))
termination_by ts.length

theorem terminal_parentPairs (ts : List FramedShape)
    (h : ∀ τ ∈ ts, τ.toShape.ParentPairs) (hc : ∀ τ ∈ ts, τ.toShape.BoundaryConnected) :
    (terminal ts).toShape.ParentPairs := by
  cases ts with
  | nil => exact leaf_parentPairs
  | cons τ ts => exact wrap_parentPairs (chain_parentPairs (by simp) h hc)

theorem stem_parentPairs (l : ℕ) {τ : FramedShape} (hτ : τ.toShape.ParentPairs) :
    (stem l τ).toShape.ParentPairs := by
  induction l with
  | zero => exact hτ
  | succ l ih => exact wrap_parentPairs ih

end FramedShape
namespace Cactus
open Quantitative

/-- The parent pair is determined by the actual graph, for every encoded
square. It is not additional data carried by an ordered derivation.

Component: Graph grammar of the actual construction. -/
theorem encode_parentPairs (t : DerivationTree) : (encode t).toShape.ParentPairs := by
  match t with
  | .node l ts =>
    rw [encode]
    apply FramedShape.stem_parentPairs
    apply FramedShape.terminal_parentPairs
    · intro q hq
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
      exact encode_parentPairs u
    · intro q hq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hq
      exact encode_boundaryConnected u
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

end Cactus
end EllipsoidFitting.Graph

end
