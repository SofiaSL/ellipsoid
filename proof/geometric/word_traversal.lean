import proof.geometric.word_count
import proof.geometric.word_basic

/-!
# Word traversal

This module collects the following parts, each in its own section:

- `word_branch_count`
- `word_traversal`: Generic geometric word bound: traversal surgery
-/

/-! ## `word_traversal` -/

section

/-!
# Generic geometric word bound: traversal surgery

Tools to build forest traversals of modified shapes. `exceptionalCount_le_of_dominated` compares
two traversals vertex by vertex. `Traversal.transfer` carries a traversal of `τ` to a shape `σ`
obtained by deleting vertices, adding and deleting edges, changing indices and adding vertices:
old vertices keep rank and parent (or become roots when the parent edge died), new vertices are
ranked last. Only new vertices and old endpoints of new edges can become exceptional
(`transfer_exceptionalCount_le`), and only orphans and parentless new vertices become roots
(`transfer_roots_card_le`).
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GeometricWord

namespace Traversal

variable {τ σ : BipartiteShape}

/-- Squares are exceptional above branching two, circles above branching one. -/
def threshold : τ.Vertex → ℕ
  | .inl _ => 2
  | .inr _ => 1

theorem isExceptional_iff (T : Traversal τ) (u : τ.Vertex) :
    T.IsExceptional u ↔ threshold u < T.branching u := by
  cases u <;> rfl

/-- A vertex with at most `threshold` later neighbors is not exceptional. -/
theorem not_isExceptional_of_laterDegree_le (T : Traversal τ) (u : τ.Vertex)
    (h : T.laterDegree u ≤ threshold u) : ¬T.IsExceptional u := by
  rw [isExceptional_iff, not_lt]
  unfold branching
  rcases Nat.lt_or_ge (T.laterDegree u) (T.childCount u) with hlt | hge
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    exact Nat.zero_le _
  · have h1 : (T.laterDegree u).descFactorial (T.childCount u) ≤ (T.laterDegree u).factorial := by
      rw [← Nat.factorial_mul_descFactorial hge]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    calc (T.laterDegree u).descFactorial (T.childCount u) ≤ (T.laterDegree u).factorial := h1
      _ ≤ (threshold u).factorial := Nat.factorial_le h
      _ = threshold u := by cases u <;> rfl

/-- Branching is monotone in the later degree and in the number of children. -/
theorem branching_le_of_le (T : Traversal τ) (T' : Traversal σ) {v : τ.Vertex} {w : σ.Vertex}
    (hL : T'.laterDegree w ≤ T.laterDegree v) (hc : T'.childCount w ≤ T.childCount v) :
    T'.branching w ≤ T.branching v := by
  unfold branching
  have h1 : (T'.laterDegree w).descFactorial (T'.childCount w) ≤
      (T.laterDegree v).descFactorial (T'.childCount w) := Nat.descFactorial_le _ hL
  have hcv := T.childCount_le_laterDegree v
  have h2 : (T.laterDegree v).descFactorial (T'.childCount w) ≤
      (T.laterDegree v).descFactorial (T.childCount v) := by
    rw [← Nat.descFactorial_mul_descFactorial hc]
    exact Nat.le_mul_of_pos_left _ (Nat.descFactorial_pos.mpr (by omega))
  exact h1.trans h2

/-- **Domination.** If every vertex of `T'` outside `B` corresponds (injectively, kind-preserving)
to a vertex of `T` with at least as many later neighbors and children, then only exceptional
vertices of `B` can be new exceptional vertices. -/
theorem exceptionalCount_le_of_dominated (T : Traversal τ) (T' : Traversal σ)
    (φ : σ.Vertex → Option τ.Vertex) (B : Finset σ.Vertex)
    (hinj : ∀ w w' v, φ w = some v → φ w' = some v → w = w')
    (hdom : ∀ w, w ∉ B → ∃ v, φ w = some v ∧ (v.isLeft ↔ w.isLeft) ∧
      T'.laterDegree w ≤ T.laterDegree v ∧ T'.childCount w ≤ T.childCount v) :
    T'.exceptionalCount ≤ T.exceptionalCount + (B.filter T'.IsExceptional).card := by
  have hsub : Finset.univ.filter T'.IsExceptional ⊆
      B.filter T'.IsExceptional ∪ (Finset.univ.filter T'.IsExceptional).filter (· ∉ B) := by
    intro w hw
    by_cases hb : w ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp hw).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hb⟩)
  have hout : ((Finset.univ.filter T'.IsExceptional).filter (· ∉ B)).card ≤
      T.exceptionalCount := by
    unfold exceptionalCount
    rw [← Finset.card_map (s := Finset.univ.filter T.IsExceptional)
      ⟨Option.some, Option.some_injective _⟩]
    apply Finset.card_le_card_of_injOn φ
    · intro w hw
      have hw' := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
      obtain ⟨v, hv, hk, hL, hc⟩ := hdom w hw'.2
      have hexc := (Finset.mem_filter.mp hw'.1).2
      rw [Finset.mem_coe, Finset.mem_map]
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [hv]⟩
      rw [isExceptional_iff] at hexc ⊢
      rw [show threshold v = threshold w by revert hk; cases v <;> cases w <;> simp [threshold]]
      exact lt_of_lt_of_le hexc (branching_le_of_le T T' hL hc)
    · intro w hw w' _ h
      obtain ⟨v, hv, -⟩ := hdom w (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      exact hinj w w' v hv (h.symm.trans hv)
  have hcard := Finset.card_le_card hsub
  have hu := Finset.card_union_le (B.filter T'.IsExceptional)
    ((Finset.univ.filter T'.IsExceptional).filter (· ∉ B))
  have hdef : T'.exceptionalCount = (Finset.univ.filter T'.IsExceptional).card := rfl
  omega

end Traversal

/-! ## The generic transfer (compositional lemma) -/

/-- A vertex correspondence from `σ` back to `τ`: `old w = some v` says that `w` is the surviving
copy of `v`. Vertices with `old w = none` are new; vertices of `τ` outside the image are
deleted. -/
structure Transfer (τ σ : BipartiteShape) where
  old : σ.Vertex → Option τ.Vertex
  old_inj : ∀ w w' v, old w = some v → old w' = some v → w = w'
  old_kind : ∀ w v, old w = some v → (v.isLeft ↔ w.isLeft)

namespace Transfer

variable {τ σ : BipartiteShape} (e : Transfer τ σ)

/-- Ranks (after all old vertices) and parents of the new vertices. -/
structure NewData where
  rank : σ.Vertex → ℕ
  parent : σ.Vertex → Option σ.Vertex
  rank_inj : ∀ w w', e.old w = none → e.old w' = none → rank w = rank w' → w = w'
  parent_adj : ∀ w u, e.old w = none → parent w = some u → σ.Adjacent u w
  parent_lt : ∀ w u, e.old w = none → parent w = some u → e.old u = none → rank u < rank w

/-- Greedy parents for the new vertices: some active neighbor that is old or has a smaller new
rank, if there is one (otherwise the new vertex becomes a root). -/
noncomputable def NewData.greedy (rank : σ.Vertex → ℕ)
    (hrank : ∀ w w', e.old w = none → e.old w' = none → rank w = rank w' → w = w') :
    e.NewData where
  rank := rank
  parent w := if h : ∃ u, σ.Adjacent u w ∧ (e.old u ≠ none ∨ rank u < rank w) then
    some (Classical.choose h) else none
  rank_inj := hrank
  parent_adj := by
    intro w u _ h
    by_cases hex : ∃ u, σ.Adjacent u w ∧ (e.old u ≠ none ∨ rank u < rank w)
    · rw [dite_eq_left hex] at h
      obtain rfl := Option.some.inj h
      exact (Classical.choose_spec hex).1
    · rw [dite_eq_right hex] at h
      cases h
  parent_lt := by
    intro w u _ h hu
    by_cases hex : ∃ u, σ.Adjacent u w ∧ (e.old u ≠ none ∨ rank u < rank w)
    · rw [dite_eq_left hex] at h
      obtain rfl := Option.some.inj h
      rcases (Classical.choose_spec hex).2 with h1 | h1
      · exact absurd hu h1
      · exact h1
    · rw [dite_eq_right hex] at h
      cases h

/-- `w` keeps its parent: it copies a non-root `v` whose parent survives as an active neighbor
of `w`. -/
def Keeps (T : Traversal τ) (w : σ.Vertex) : Prop :=
  ∃ v u, e.old w = some v ∧ v ∉ T.roots ∧ e.old u = some (T.parent v) ∧ σ.Adjacent u w

/-- New vertices, and old vertices with an active edge that is not a surviving old edge. -/
noncomputable def changed : Finset σ.Vertex :=
  Finset.univ.filter (fun w => e.old w = none ∨
    ∃ u, σ.Adjacent w u ∧ ¬∃ v v', e.old w = some v ∧ e.old u = some v' ∧ τ.Adjacent v v')

/-- Old vertices that lost their parent (the parent was deleted or the parent edge died). -/
noncomputable def orphans (T : Traversal τ) : Finset σ.Vertex :=
  Finset.univ.filter (fun w => ∃ v, e.old w = some v ∧ v ∉ T.roots ∧ ¬e.Keeps T w)

variable (T : Traversal τ) (N : e.NewData)

/-- The rank in the transferred traversal: old vertices keep their rank, and new vertices come after
all old ones, in the order of `N`. -/
noncomputable def rank' (w : σ.Vertex) : ℕ :=
  (e.old w).elim (Finset.univ.sup T.rank + 1 + N.rank w) T.rank

theorem rank'_old {w : σ.Vertex} {v : τ.Vertex} (h : e.old w = some v) :
    e.rank' T N w = T.rank v := by
  simp [rank', h]

theorem rank'_new {w : σ.Vertex} (h : e.old w = none) :
    e.rank' T N w = Finset.univ.sup T.rank + 1 + N.rank w := by
  simp [rank', h]

theorem rank'_old_lt_new {w w' : σ.Vertex} {v : τ.Vertex} (h : e.old w = some v)
    (h' : e.old w' = none) : e.rank' T N w < e.rank' T N w' := by
  rw [rank'_old e T N h, rank'_new e T N h']
  have := Finset.le_sup (f := T.rank) (Finset.mem_univ v)
  omega

theorem rank'_injective : Function.Injective (e.rank' T N) := by
  intro w w' h
  cases hw : e.old w with
  | none =>
    cases hw' : e.old w' with
    | none =>
      rw [rank'_new e T N hw, rank'_new e T N hw'] at h
      exact N.rank_inj w w' hw hw' (by omega)
    | some v' => exact absurd h (ne_of_gt (rank'_old_lt_new e T N hw' hw))
  | some v =>
    cases hw' : e.old w' with
    | none => exact absurd h (ne_of_lt (rank'_old_lt_new e T N hw hw'))
    | some v' =>
      rw [rank'_old e T N hw, rank'_old e T N hw'] at h
      have hvv := T.rank_injective h
      subst hvv
      exact e.old_inj w w' v hw hw'

/-- The parent in the transferred traversal: the copy of the old parent if `w` keeps it, otherwise
the prescribed parent of a new vertex (or `w` itself). -/
noncomputable def parent' (w : σ.Vertex) : σ.Vertex :=
  if h : e.Keeps T w then Classical.choose (Classical.choose_spec h) else (N.parent w).getD w

theorem parent'_of_keeps {w : σ.Vertex} (h : e.Keeps T w) :
    ∃ v, e.old w = some v ∧ v ∉ T.roots ∧ e.old (e.parent' T N w) = some (T.parent v) ∧
      σ.Adjacent (e.parent' T N w) w := by
  refine ⟨Classical.choose h, ?_⟩
  have hs := Classical.choose_spec (Classical.choose_spec h)
  simp only [parent', dite_eq_left h]
  exact hs

theorem parent'_of_new {w u : σ.Vertex} (hk : ¬e.Keeps T w) (h : N.parent w = some u) :
    e.parent' T N w = u := by
  simp [parent', dite_eq_right hk, h]

theorem not_keeps_of_new {w : σ.Vertex} (h : e.old w = none) : ¬e.Keeps T w := by
  rintro ⟨v, u, hv, -⟩
  rw [h] at hv
  cases hv

/-- The roots of the transferred traversal: the vertices that do not keep their parent, except new
vertices with a prescribed parent. -/
noncomputable def roots' : Finset σ.Vertex :=
  Finset.univ.filter (fun w => ¬e.Keeps T w ∧ (e.old w = none → N.parent w = none))

theorem keeps_or_new_of_not_mem {w : σ.Vertex} (h : w ∉ e.roots' T N) :
    e.Keeps T w ∨ (e.old w = none ∧ ∃ u, N.parent w = some u) := by
  by_cases hk : e.Keeps T w
  · exact Or.inl hk
  · right
    have h' : ¬(¬e.Keeps T w ∧ (e.old w = none → N.parent w = none)) := fun hh =>
      h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    have hnew : e.old w = none ∧ N.parent w ≠ none := by
      by_contra hc
      apply h'
      refine ⟨hk, fun ho => ?_⟩
      by_contra hp
      exact hc ⟨ho, hp⟩
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hnew.2
    exact ⟨hnew.1, u, hu⟩

end Transfer

/-- **The transferred traversal.** Old vertices keep their rank, and keep their parent when it
survives as an active neighbor; otherwise they become roots. New vertices are ranked after all
old vertices and hang at their prescribed parent (or are roots). -/
noncomputable def Traversal.transfer {τ σ : BipartiteShape} (T : Traversal τ) (e : Transfer τ σ)
    (N : e.NewData) : Traversal σ where
  roots := e.roots' T N
  rank := e.rank' T N
  rank_injective := e.rank'_injective T N
  parent := e.parent' T N
  parent_adj := by
    intro w hw
    rcases e.keeps_or_new_of_not_mem T N hw with hk | ⟨hn, u, hu⟩
    · obtain ⟨v, -, -, -, hadj⟩ := e.parent'_of_keeps T N hk
      exact hadj
    · rw [e.parent'_of_new T N (e.not_keeps_of_new T hn) hu]
      exact N.parent_adj w u hn hu
  parent_lt := by
    intro w hw
    rcases e.keeps_or_new_of_not_mem T N hw with hk | ⟨hn, u, hu⟩
    · obtain ⟨v, hv, hvr, hp, -⟩ := e.parent'_of_keeps T N hk
      rw [e.rank'_old T N hv, e.rank'_old T N hp]
      exact T.parent_lt v hvr
    · rw [e.parent'_of_new T N (e.not_keeps_of_new T hn) hu]
      cases hou : e.old u with
      | none =>
        rw [e.rank'_new T N hou, e.rank'_new T N hn]
        have := N.parent_lt w u hn hu hou
        omega
      | some v => exact e.rank'_old_lt_new T N hou hn

namespace Transfer

variable {τ σ : BipartiteShape} (e : Transfer τ σ) (T : Traversal τ) (N : e.NewData)

theorem not_changed {w : σ.Vertex} (h : w ∉ e.changed) :
    (∃ v, e.old w = some v) ∧ ∀ u, σ.Adjacent w u →
      ∃ v v', e.old w = some v ∧ e.old u = some v' ∧ τ.Adjacent v v' := by
  have h' : ¬(e.old w = none ∨ ∃ u, σ.Adjacent w u ∧
      ¬∃ v v', e.old w = some v ∧ e.old u = some v' ∧ τ.Adjacent v v') := fun hh =>
    h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
  push Not at h'
  obtain ⟨h1, h2⟩ := h'
  exact ⟨Option.ne_none_iff_exists'.mp h1, h2⟩

/-- Outside `changed`, later degrees can only decrease. -/
theorem laterDegree_transfer_le {w : σ.Vertex} {v : τ.Vertex} (hw : w ∉ e.changed)
    (hv : e.old w = some v) : (T.transfer e N).laterDegree w ≤ T.laterDegree v := by
  obtain ⟨-, hall⟩ := e.not_changed hw
  unfold Traversal.laterDegree
  apply Finset.card_le_card_of_injOn (fun y => (e.old y).getD v)
  · intro y hy
    have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    obtain ⟨v₁, v', h1, h2, hadj⟩ := hall y hy'.1
    rw [hv] at h1
    cases h1
    have hr : (T.transfer e N).rank w < (T.transfer e N).rank y := hy'.2
    change e.rank' T N w < e.rank' T N y at hr
    rw [e.rank'_old T N hv, e.rank'_old T N h2] at hr
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [h2, Option.getD_some]
    exact ⟨Finset.mem_univ _, hadj, hr⟩
  · intro y hy y' hy' hyy
    obtain ⟨_, v', -, h2, -⟩ := hall y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1
    obtain ⟨_, v'', -, h2', -⟩ := hall y' (Finset.mem_filter.mp (Finset.mem_coe.mp hy')).2.1
    simp only [h2, h2', Option.getD_some] at hyy
    subst hyy
    exact e.old_inj y y' v' h2 h2'

theorem childCount_transfer_le {w : σ.Vertex} {v : τ.Vertex} (hw : w ∉ e.changed)
    (hv : e.old w = some v) : (T.transfer e N).childCount w ≤ T.childCount v := by
  obtain ⟨-, hall⟩ := e.not_changed hw
  have key : ∀ x, x ∉ (T.transfer e N).roots → (T.transfer e N).parent x = w →
      ∃ vx, e.old x = some vx ∧ vx ∉ T.roots ∧ T.parent vx = v := by
    intro x hx hpx
    rcases e.keeps_or_new_of_not_mem T N hx with hk | ⟨hn, u, hu⟩
    · obtain ⟨vx, hvx, hvr, hp, -⟩ := e.parent'_of_keeps T N hk
      have hp' : e.old w = some (T.parent vx) := by
        have : e.parent' T N x = w := hpx
        rw [this] at hp
        exact hp
      rw [hv] at hp'
      exact ⟨vx, hvx, hvr, (Option.some.inj hp').symm⟩
    · exfalso
      have hpu : e.parent' T N x = u := e.parent'_of_new T N (e.not_keeps_of_new T hn) hu
      have hwx : w = u := by
        have : e.parent' T N x = w := hpx
        rw [← this, hpu]
      have hadj : σ.Adjacent w x := by
        rw [hwx]
        exact N.parent_adj x u hn hu
      obtain ⟨_, _, -, hx', -⟩ := hall x hadj
      rw [hn] at hx'
      cases hx'
  unfold Traversal.childCount
  apply Finset.card_le_card_of_injOn (fun x => (e.old x).getD v)
  · intro x hx
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    obtain ⟨vx, hvx, hvr, hp⟩ := key x hx'.1 hx'.2
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [hvx, Option.getD_some]
    exact ⟨Finset.mem_univ _, hvr, hp⟩
  · intro x hx x' hx' hxx
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx')).2
    obtain ⟨vx, hvx, -, -⟩ := key x h1.1 h1.2
    obtain ⟨vx', hvx', -, -⟩ := key x' h2.1 h2.2
    simp only [hvx, hvx', Option.getD_some] at hxx
    subst hxx
    exact e.old_inj x x' vx hvx hvx'

/-- **Compositional lemma.** Only the changed vertices (new vertices and old endpoints of new
active edges) can create exceptional vertices. -/
theorem transfer_exceptionalCount_le :
    (T.transfer e N).exceptionalCount ≤
      T.exceptionalCount + (e.changed.filter (T.transfer e N).IsExceptional).card := by
  refine Traversal.exceptionalCount_le_of_dominated T (T.transfer e N) e.old e.changed
    e.old_inj ?_
  intro w hw
  obtain ⟨⟨v, hv⟩, -⟩ := e.not_changed hw
  exact ⟨v, hv, e.old_kind w v hv, e.laterDegree_transfer_le T N hw hv,
    e.childCount_transfer_le T N hw hv⟩

/-- Roots of the transfer: old roots, orphans, and new vertices without a parent. -/
theorem transfer_roots_card_le :
    (T.transfer e N).roots.card ≤ T.roots.card + (e.orphans T).card +
      (Finset.univ.filter (fun w => e.old w = none ∧ N.parent w = none)).card := by
  have hsub : (T.transfer e N).roots ⊆
      (Finset.univ.filter (fun w => ∃ v ∈ T.roots, e.old w = some v)) ∪ e.orphans T ∪
        Finset.univ.filter (fun w => e.old w = none ∧ N.parent w = none) := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    cases ho : e.old w with
    | none =>
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hw'.2 ho⟩)
    | some v =>
      by_cases hv : v ∈ T.roots
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, ho⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, ho, hv, hw'.1⟩))
  have hA : (Finset.univ.filter (fun w => ∃ v ∈ T.roots, e.old w = some v)).card ≤
      T.roots.card := by
    rw [← Finset.card_map (s := T.roots) ⟨Option.some, Option.some_injective _⟩]
    apply Finset.card_le_card_of_injOn e.old
    · intro w hw
      obtain ⟨v, hv, hw'⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      rw [Finset.mem_coe, Finset.mem_map]
      exact ⟨v, hv, by simp [hw']⟩
    · intro w hw w' _ h
      obtain ⟨v, -, hw'⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      exact e.old_inj w w' v hw' (h.symm.trans hw')
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((Finset.univ.filter (fun w => ∃ v ∈ T.roots, e.old w = some v)) ∪ e.orphans T)
    (Finset.univ.filter (fun w => e.old w = none ∧ N.parent w = none))
  have h3 := Finset.card_union_le
    (Finset.univ.filter (fun w => ∃ v ∈ T.roots, e.old w = some v)) (e.orphans T)
  omega

end Transfer

end EllipsoidFitting.Graph.GeometricWord

end
