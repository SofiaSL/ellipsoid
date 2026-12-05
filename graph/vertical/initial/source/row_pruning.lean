import graph.vertical.initial.rooted.mate_directions
import graph.vertical.initial.local.separator_geometry
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.cycle_ownership
import graph.cut.partition
import graph.regular.wick_partition
import graph.square.endpoint_balance
import graph.overlap.wick_witness
import graph.vertical.initial.rooted.weight_bound
import graph.vertical.initial.global.middle_bookkeeping

/-!
# Row pruning

This module collects the following parts, each in its own section:

- `circle_hits`: Only one source circle is hit when the circle loss is one
- `component_anchors`: Every pruned horizontal source component has a literal anchor
-/

/-! ## `circle_hits` -/

section

/-! # Only one source circle is hit when the circle loss is one -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick

/-- A physical old source circle meets one of the two actual outer ports. -/
def SourceCircleHitsOuter {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (e : Fin ((τ b).interior+2)) : Prop :=
  ∃ u : Fin 2,p.circle.r (sourceCircle τ b e) (outerCircle τ b u)

theorem outer_indicator_eq_one_of_source_hit {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (e : Fin ((τ b).interior+2)) (u : Fin 2)
    (h : p.circle.r (sourceCircle τ b e) (outerCircle τ b u)) :
    outerSourceIndicator p b u=1 := by
  have hm := (outer_mem_sourceCirclesAt_iff p b u).mpr ⟨e,h⟩
  simp only [outerSourceIndicator,ite_eq_left hm]

theorem circleLoss_one_source_hit_unique {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (hL : circleLoss p b=1)
    (e f : Fin ((τ b).interior+2))
    (he : SourceCircleHitsOuter p b e) (hf : SourceCircleHitsOuter p b f) : e=f := by
  obtain ⟨u,hu⟩ := he
  obtain ⟨v,hv⟩ := hf
  by_cases huv : u=v
  · subst v
    exact p.source_circle_injective b e f (p.circle.trans hu (p.circle.symm hv))
  · have hiu := outer_indicator_eq_one_of_source_hit p b e u hu
    have hiv := outer_indicator_eq_one_of_source_hit p b f v hv
    have hsum := circleLoss_eq_indicators p b
    fin_cases u <;> fin_cases v <;> simp_all

theorem two_sources_one_avoids_outer_of_loss_one {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (hL : circleLoss p b=1)
    (e f : Fin ((τ b).interior+2)) (hne : e ≠ f) :
    ¬SourceCircleHitsOuter p b e ∨ ¬SourceCircleHitsOuter p b f := by
  by_cases he : SourceCircleHitsOuter p b e
  · exact Or.inr (fun hf => hne (circleLoss_one_source_hit_unique p b hL e f he hf))
  · exact Or.inl he

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `component_anchors` -/

section

/-! # Every pruned horizontal source component has a literal anchor

A genuine horizontal source is connected before pruning. Its physical
retained components therefore start at the exposed source-left port, or
at an actual incidence to a removed source vertex. No independent
component-cover hypothesis or target seed is introduced.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open BipartiteShape HorizontalSpaceSupport CactusSeparatorProof

theorem horizontal_source_boundary_connected {σ : FramedShape}
    (hσ : ProperHorizontalShape σ) : σ.toShape.BoundaryConnected := by
  obtain ⟨j,hj,ts,hp,rfl⟩ := hσ
  apply FramedShape.chain_boundaryConnected
  · intro h
    have hh := congrArg List.length h
    simp only [List.length_ofFn,List.length_nil] at hh
    omega
  · intro ν hν
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hν
    exact Cactus.encode_boundaryConnected (ts b)

/-- Collapse only the new wrap root and its outer ports to source-left.
The original old source vertices retain their exact physical indices. -/
def sourceUnwrapVertex (σ : FramedShape) :
    σ.wrap.toShape.Vertex → σ.toShape.Vertex :=
  Sum.elim
    (Fin.cases (Sum.inr σ.toShape.left) (fun q => Sum.inl q))
    (Fin.cases (Sum.inr σ.toShape.left)
      (Fin.cases (Sum.inr σ.toShape.left) (fun e => Sum.inr e)))

@[simp] theorem sourceUnwrapVertex_old (σ : FramedShape) (x : σ.toShape.Vertex) :
    sourceUnwrapVertex σ (σ.wrapEmbedding.vertexEmbedding x)=x := by
  cases x <;> rfl

private theorem sourceUnwrap_row_circle_reach (σ : FramedShape)
    (hb : σ.toShape.BoundaryConnected)
    (a : Fin σ.wrap.squares) (c : Fin σ.wrap.toShape.circles)
    (h : σ.wrap.toShape.index a c≠0) :
    Relation.ReflTransGen σ.toShape.Adjacent
      (sourceUnwrapVertex σ (Sum.inl a)) (sourceUnwrapVertex σ (Sum.inr c)) := by
  revert h
  refine Fin.cases ?_ (fun q => ?_) a
  · refine Fin.cases ?_ (Fin.cases ?_ (fun e => ?_)) c
    · intro _
      exact .refl
    · intro _
      exact .refl
    · intro h
      have he : e.val<2 := by
        by_contra hn
        have hh : ¬e.val+2<4 := by omega
        change σ.wrap.edge 0 (e.val+2)≠0 at h
        simp only [FramedShape.wrap,ite_true,ite_eq_right hh] at h
        exact h rfl
      have he' : e=σ.toShape.left ∨ e=σ.toShape.right := by
        have hh : e.val=0 ∨ e.val=1 := by omega
        exact hh.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
      rcases he' with he' | he'
      · subst e
        exact .refl
      · subst e
        exact hb
  · refine Fin.cases ?_ (Fin.cases ?_ (fun e => ?_)) c
    · intro h
      change σ.wrap.edge (q.val+1) 0≠0 at h
      simp [FramedShape.wrap] at h
    · intro h
      change σ.wrap.edge (q.val+1) 1≠0 at h
      simp [FramedShape.wrap] at h
    · intro h
      apply Relation.ReflTransGen.single
      change σ.toShape.index q e≠0
      have he := σ.wrapEmbedding.edge q e
      change σ.wrap.edge (q.val+1) (e.val+2)=σ.toShape.index q e at he
      change σ.wrap.edge (q.val+1) (e.val+2)≠0 at h
      rw [←he]
      exact h

private theorem source_reach_symm {σ : FramedShape} {x y : σ.toShape.Vertex}
    (h : Relation.ReflTransGen σ.toShape.Adjacent x y) :
    Relation.ReflTransGen σ.toShape.Adjacent y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

theorem sourceUnwrapVertex_step_reach (σ : FramedShape)
    (hb : σ.toShape.BoundaryConnected) {x y : σ.wrap.toShape.Vertex}
    (h : σ.wrap.toShape.Adjacent x y) :
    Relation.ReflTransGen σ.toShape.Adjacent
      (sourceUnwrapVertex σ x) (sourceUnwrapVertex σ y) := by
  cases x with
  | inl a =>
    cases y with
    | inl b => exact h.elim
    | inr c => exact sourceUnwrap_row_circle_reach σ hb a c h
  | inr c =>
    cases y with
    | inr e => exact h.elim
    | inl a => exact source_reach_symm (sourceUnwrap_row_circle_reach σ hb a c h)

theorem sourceUnwrapVertex_reach (σ : FramedShape)
    (hb : σ.toShape.BoundaryConnected) {x y : σ.wrap.toShape.Vertex}
    (h : Relation.ReflTransGen σ.wrap.toShape.Adjacent x y) :
    Relation.ReflTransGen σ.toShape.Adjacent
      (sourceUnwrapVertex σ x) (sourceUnwrapVertex σ y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (sourceUnwrapVertex_step_reach σ hb hstep)

/-- Connectivity follows from the actual proper-child grammar; it is not
an extra hypothesis on the pruned component code. -/
theorem horizontal_source_connected {σ : FramedShape}
    (hσ : ProperHorizontalShape σ) (x : σ.toShape.Vertex) :
    Relation.ReflTransGen σ.toShape.Adjacent (Sum.inr σ.toShape.left) x := by
  obtain ⟨t,_,ht⟩ := horizontal_source_wrap_is_proper hσ
  have hwrap : ∀ y : σ.wrap.toShape.Vertex,
      Relation.ReflTransGen σ.wrap.toShape.Adjacent
        (Sum.inr σ.wrap.toShape.left) y := by
    rw [ht]
    exact encode_connected t
  have h := sourceUnwrapVertex_reach σ (horizontal_source_boundary_connected hσ)
    (hwrap (σ.wrapEmbedding.vertexEmbedding x))
  have hleft : sourceUnwrapVertex σ (Sum.inr σ.wrap.toShape.left)=Sum.inr σ.toShape.left := rfl
  simpa only [sourceUnwrapVertex_old,hleft] using h

end EllipsoidFitting.Graph.InitialRootedWick

end
