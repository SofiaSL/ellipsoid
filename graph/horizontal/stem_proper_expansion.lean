import graph.horizontal.mp_signed_graph_telescope
import graph.horizontal.space_support
import graph.labeling_isomorphism

/-! # Exact proper expansion of an actual horizontal stem

Each actual horizontal source is an ordered chain with at least two proper
children. Wrapping that chain and adding n backbone gadgets is precisely the
proper node with label n and the same children. Pushing the original finite
coefficients forward contracts L1, even when distinct source descriptions
have the same image. No multiplicity or tuple-count factor is inserted.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalStemExpansion
open Quantitative ProperRecursion HorizontalSpaceSupport HorizontalMPEvolution
  VerticalRepeatedRowSplit IsomorphismReduction

private theorem exists_proper_children {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    ∃ ts : List DerivationTree,2≤ ts.length ∧ (∀ t∈ts,Cactus.Proper t) ∧
      τ=FramedShape.chain (ts.map Cactus.encode) := by
  obtain ⟨j,hj,ts,hp,he⟩ := hτ
  refine ⟨List.ofFn ts,?_,?_,?_⟩
  · simpa only [List.length_ofFn] using hj
  · intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact hp i
  · simpa only [List.map_ofFn,Function.comp_def] using he

/-- The chosen tree changes only the root backbone label. The fallback is
used outside the actual horizontal grammar and never contributes to a
horizontal-space source expansion. -/
noncomputable def horizontalStemTree (n : ℕ) (τ : FramedShape) : DerivationTree :=
  if hτ : ProperHorizontalShape τ then
    .node n (Classical.choose (exists_proper_children hτ)) else .node n []

/-- This is literal equality of framed shapes, rather than an assumed
isomorphism or a matrix-only replacement. A source has at least two children,
so the new node is a proper branching node at every backbone label n. -/
theorem horizontalStemTree_encode (n : ℕ) {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) :
    Cactus.encode (horizontalStemTree n τ)=FramedShape.stem n τ.wrap := by
  let ts := Classical.choose (exists_proper_children hτ)
  have hs : 2≤ ts.length ∧ (∀ t∈ts,Cactus.Proper t) ∧
      τ=FramedShape.chain (ts.map Cactus.encode) :=
    Classical.choose_spec (exists_proper_children hτ)
  have hne : ts.map Cactus.encode≠[] := by
    intro h
    have hh := congrArg List.length h
    simp only [List.length_map,List.length_nil] at hh
    omega
  have ht : FramedShape.terminal (ts.map Cactus.encode)=
      (FramedShape.chain (ts.map Cactus.encode)).wrap := by
    cases he : ts.map Cactus.encode with
    | nil => exact (hne he).elim
    | cons t ts => rfl
  rw [horizontalStemTree,dite_eq_left hτ,Cactus.encode]
  change FramedShape.stem n (FramedShape.terminal (ts.map Cactus.encode))=
    FramedShape.stem n τ.wrap
  rw [ht,←hs.2.2]

/-- The exact coefficient pushforward of the original source. Coincident
images are added by mapDomain, retaining the original signed coefficients. -/
noncomputable def horizontalStemExpansion (H : FramedCombination) (n : ℕ) :
    DerivationTree →₀ ℝ := Finsupp.mapDomain (horizontalStemTree n) H

end EllipsoidFitting.Graph.HorizontalStemExpansion
