import refactor.graph_matrices.counting

/-!
# Vertex separators and the label count of the trace closure

The norm of a graph matrix is governed by its minimum vertex separator. This file proves the
combinatorial half of that statement, following Ahn–Medarametla–Potechin (*Graph matrices: norm
bounds and applications*, Lemma 6.5 and Proposition 8.12) with two simplifications: no max-flow or
Menger argument is needed, and walks replace paths.

* `IsVertexSeparator G U W X`: every walk from `U` to `W` meets `X`.
* **Threshold rounding** (`pow_le_prod_pow_of_walks`): if every walk from `U` to `W` has
  `y`-weight at least `T`, the threshold sets of the `y`-distance from `U` are `T` separators, each
  vertex lying in at most `y v` of them; so for vertex weights `N ≥ 1` and any lower bound `w₀` on
  the weight of a separator, `w₀ ^ T ≤ ∏ N_v ^ {y_v}`.
* The **trace closure** of `tr((AᵀA)^q)` has `2q` copies of a shape, indexed by `Fin q × Fin 2`;
  copies `(j,0)` and `(j,1)` share their left boundary and copies `(j,1)` and `(j+1,0)` their right
  boundary (`IsClosure`). A labeling has nonzero Gaussian moment only if every labeled edge occurs in
  at least two copies (`IsPaired`).
* **Walk bound** (`sum_labelCount_le`): along any walk from the left to the right boundary, the
  numbers `n_v` of distinct labels of the copies of the vertices satisfy `Σ n_v ≤ q · length + 1`.
  The labels of the walk's copies form a connected graph in which each edge is used twice.
* **Separator bound** (`separator_bound`): for vertex weights `N ≥ 1` and a lower bound `w₀` on the
  weight of every separator,
  `w₀ ^ (q − 1) · ∏ N_v ^ {n_v} ≤ (∏ N_v) ^ q · (∏_{v isolated} N_v) ^ q`.
  With `N = m` on samples and `N = d` on coordinates this is the label count of Ahn–Medarametla–
  Potechin: at most `q (w(V) − w(S_min) + w(Iso)) + w(S_min)` in logarithmic weight.
-/

open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

/-! ## Separators and threshold rounding -/

section Threshold

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- `X` separates `U` from `W`: every walk from `U` to `W` meets `X`. Walks of length zero count, so
`U ∩ W ⊆ X`. -/
def IsVertexSeparator (U W X : Finset V) : Prop :=
  ∀ u ∈ U, ∀ w ∈ W, ∀ p : G.Walk u w, ∃ x ∈ p.support, x ∈ X

/-- The whole vertex set separates. -/
theorem isVertexSeparator_univ (U W : Finset V) : IsVertexSeparator G U W Finset.univ :=
  fun u _ _ _ p => ⟨u, p.start_mem_support, Finset.mem_univ _⟩

variable (U : Finset V) (y : V → ℕ)

/-- The least `y`-weight of a walk from `U` to `v` (zero if there is none). -/
noncomputable def walkDist (v : V) : ℕ :=
  sInf {s | ∃ u ∈ U, ∃ p : G.Walk u v, (p.support.map y).sum = s}

variable {G U y}

theorem walkDist_le_of_mem {u : V} (hu : u ∈ U) : walkDist G U y u ≤ y u :=
  Nat.sInf_le ⟨u, hu, SimpleGraph.Walk.nil, by simp⟩

theorem walkDist_adj_le {a b : V} (h : G.Adj a b) :
    walkDist G U y b ≤ walkDist G U y a + y b := by
  by_cases hne : {s | ∃ u ∈ U, ∃ p : G.Walk u a, (p.support.map y).sum = s}.Nonempty
  · obtain ⟨u, hu, p, hp⟩ := Nat.sInf_mem hne
    apply Nat.sInf_le
    refine ⟨u, hu, p.concat h, ?_⟩
    simp only [SimpleGraph.Walk.support_concat, List.concat_eq_append, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hp]
    rfl
  · have hb : {s | ∃ u ∈ U, ∃ p : G.Walk u b, (p.support.map y).sum = s} = ∅ := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, hu, p, rfl⟩
      exact hne ⟨_, u, hu, p.concat h.symm, rfl⟩
    simp only [walkDist, hb, Nat.sInf_empty, zero_le]

theorem le_walkDist {T : ℕ} {W : Finset V}
    (hy : ∀ u ∈ U, ∀ w ∈ W, ∀ p : G.Walk u w, T ≤ (p.support.map y).sum)
    {u w : V} (hu : u ∈ U) (hw : w ∈ W) (p : G.Walk u w) : T ≤ walkDist G U y w := by
  have hne : {s | ∃ u ∈ U, ∃ p : G.Walk u w, (p.support.map y).sum = s}.Nonempty :=
    ⟨_, u, hu, p, rfl⟩
  obtain ⟨u', hu', p', hp'⟩ := Nat.sInf_mem hne
  rw [walkDist, ← hp']
  exact hy u' hu' w hw p'

variable (G U y) in
/-- The threshold set at level `t`: the vertices whose distance interval `(dist − y, dist]`
contains `t`. -/
noncomputable def thresholdSet (t : ℕ) : Finset V :=
  Finset.univ.filter fun v => walkDist G U y v - y v < t ∧ t ≤ walkDist G U y v

theorem exists_mem_thresholdSet {t : ℕ} : ∀ {a b : V} (p : G.Walk a b),
    walkDist G U y a - y a < t → t ≤ walkDist G U y b →
      ∃ x ∈ p.support, x ∈ thresholdSet G U y t
  | a, _, .nil, ha, hb => ⟨a, by simp, by
      simp only [thresholdSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ha, hb⟩⟩
  | a, _, .cons h p, ha, hb => by
    by_cases hta : t ≤ walkDist G U y a
    · exact ⟨a, by simp, by
        simp only [thresholdSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ha, hta⟩⟩
    · have h1 := walkDist_adj_le (U := U) (y := y) h
      obtain ⟨x, hx, hx'⟩ := exists_mem_thresholdSet p (by omega) hb
      exact ⟨x, by simp [hx], hx'⟩

theorem isVertexSeparator_thresholdSet {W : Finset V} {T t : ℕ}
    (hy : ∀ u ∈ U, ∀ w ∈ W, ∀ p : G.Walk u w, T ≤ (p.support.map y).sum)
    (ht1 : 1 ≤ t) (htT : t ≤ T) : IsVertexSeparator G U W (thresholdSet G U y t) := by
  intro u hu w hw p
  have h0 := walkDist_le_of_mem (G := G) (y := y) hu
  exact exists_mem_thresholdSet p (by omega) (htT.trans (le_walkDist hy hu hw p))

/-- Each vertex lies in at most `y v` threshold sets. -/
theorem card_filter_mem_thresholdSet_le (T : ℕ) (v : V) :
    ((Finset.Icc 1 T).filter fun t => v ∈ thresholdSet G U y t).card ≤ y v := by
  calc _ ≤ (Finset.Ioc (walkDist G U y v - y v) (walkDist G U y v)).card := by
        apply Finset.card_le_card
        intro t ht
        simp only [Finset.mem_filter, thresholdSet, Finset.mem_univ, true_and] at ht
        exact Finset.mem_Ioc.mpr ht.2
    _ ≤ y v := by rw [Nat.card_Ioc]; omega

/-- **Threshold rounding.** If every walk from `U` to `W` has `y`-weight at least `T`, then any lower
bound `w₀` on the `N`-weight of a separator satisfies `w₀ ^ T ≤ ∏ N_v ^ {y_v}`. -/
theorem pow_le_prod_pow_of_walks {W : Finset V} (N : V → ℕ) (hN : ∀ v, 1 ≤ N v) {w0 T : ℕ}
    (hw0 : ∀ X, IsVertexSeparator G U W X → w0 ≤ ∏ v ∈ X, N v)
    (hy : ∀ u ∈ U, ∀ w ∈ W, ∀ p : G.Walk u w, T ≤ (p.support.map y).sum) :
    w0 ^ T ≤ ∏ v, N v ^ y v := by
  calc w0 ^ T = ∏ _t ∈ Finset.Icc 1 T, w0 := by
        rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ ∏ t ∈ Finset.Icc 1 T, ∏ v ∈ thresholdSet G U y t, N v := by
        apply Finset.prod_le_prod
        intro t ht
        rw [Finset.mem_Icc] at ht
        exact hw0 _ (isVertexSeparator_thresholdSet hy ht.1 ht.2)
    _ = ∏ v, N v ^ ((Finset.Icc 1 T).filter fun t => v ∈ thresholdSet G U y t).card := by
        have h1 : ∀ t, (∏ v ∈ thresholdSet G U y t, N v) =
            ∏ v, if v ∈ thresholdSet G U y t then N v else 1 := fun t =>
          by rw [Finset.prod_ite_mem, Finset.univ_inter]
        simp_rw [h1]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [← Finset.prod_filter, Finset.prod_const]
    _ ≤ ∏ v, N v ^ y v :=
        Finset.prod_le_prod fun v _ =>
          Nat.pow_le_pow_right (hN v) (card_filter_mem_thresholdSet_le T v)

end Threshold

/-! ## Counting helpers -/

/-- If every value of `f` is taken at least twice, `f` has at most half as many values as its domain
has points. -/
theorem two_mul_card_image_le {α γ : Type*} [Fintype α] [DecidableEq γ] (f : α → γ)
    (hf : ∀ k, ∃ k' ≠ k, f k' = f k) : 2 * (Finset.univ.image f).card ≤ Fintype.card α := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image f Finset.univ, mul_comm, ← smul_eq_mul,
    ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨k', hk', he⟩ := hf k
  exact Finset.one_lt_card.mpr ⟨k, by simp, k', by simp [he], hk'.symm⟩

/-- A function that factors through `g` has at most as many values as `g`. -/
theorem card_image_le_of_factor {α γ δ : Type*} [Fintype α] [DecidableEq γ] [DecidableEq δ]
    (f : α → γ) (g : α → δ) (h : ∀ k k', g k = g k' → f k = f k') :
    (Finset.univ.image f).card ≤ (Finset.univ.image g).card := by
  let pr : α → δ × γ := fun k => (g k, f k)
  have h1 : Finset.univ.image f = (Finset.univ.image pr).image Prod.snd := by
    rw [Finset.image_image]; rfl
  have h2 : Finset.univ.image g = (Finset.univ.image pr).image Prod.fst := by
    rw [Finset.image_image]; rfl
  have hinj : Set.InjOn Prod.fst (↑(Finset.univ.image pr) : Set (δ × γ)) := by
    intro x hx x' hx' he
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
    simp only [pr] at he
    simp [pr, he, h k k' he]
  calc (Finset.univ.image f).card = ((Finset.univ.image pr).image Prod.snd).card := by rw [h1]
    _ ≤ (Finset.univ.image pr).card := Finset.card_image_le
    _ = ((Finset.univ.image pr).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ = (Finset.univ.image g).card := by rw [h2]

/-- The sum of a function over the support of a walk, by position. -/
theorem sum_support_map {V : Type*} {G : SimpleGraph V} (f : V → ℕ) :
    ∀ {u w : V} (p : G.Walk u w),
      (p.support.map f).sum = ∑ i ∈ Finset.range (p.length + 1), f (p.getVert i)
  | _, _, .nil => by simp
  | _, _, .cons h p => by
    rw [SimpleGraph.Walk.support_cons, List.map_cons, List.sum_cons, sum_support_map f p,
      SimpleGraph.Walk.length_cons, Finset.sum_range_succ' _ (p.length + 1)]
    simp [add_comm]

theorem finRotate_mk_of_lt {q j : ℕ} (h : j + 1 < q) :
    finRotate q ⟨j, by omega⟩ = ⟨j + 1, h⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  exact finRotate_of_lt (by omega)

/-! ## The trace closure -/

namespace Shape

variable (τ : Shape) {q : ℕ} {β : Type*} [DecidableEq β]

/-- The vertices at the left boundary. -/
def leftSet : Finset (τ.S ⊕ τ.C) := Finset.univ.image τ.left

/-- The vertices at the right boundary. -/
def rightSet : Finset (τ.S ⊕ τ.C) := Finset.univ.image τ.right

/-- A vertex separator of a shape: it meets every walk from the left to the right boundary. -/
def IsSeparator (X : Finset (τ.S ⊕ τ.C)) : Prop :=
  IsVertexSeparator τ.graph τ.leftSet τ.rightSet X

/-- The isolated middle vertices: no edge and not on a boundary. -/
noncomputable def isolatedSet : Finset (τ.S ⊕ τ.C) := by
  classical
  exact Finset.univ.filter fun v => (∀ v', ¬τ.graph.Adj v v') ∧ v ∉ τ.leftSet ∧ v ∉ τ.rightSet

/-- The gluing of the `2q` copies of the trace closure of `tr((AᵀA)^q)`: copies `(j,0)` and `(j,1)`
share their left boundary, copies `(j,1)` and `(j+1,0)` their right boundary. -/
def IsClosure (ℓ : τ.S ⊕ τ.C → Fin q × Fin 2 → β) : Prop :=
  (∀ x j, ℓ (τ.left x) (j, 0) = ℓ (τ.left x) (j, 1)) ∧
    ∀ x j, ℓ (τ.right x) (j, 1) = ℓ (τ.right x) (finRotate q j, 0)

/-- Every labeled edge occurs in at least two copies. -/
def IsPaired (ℓ : τ.S ⊕ τ.C → Fin q × Fin 2 → β) : Prop :=
  ∀ v v', τ.graph.Adj v v' → ∀ k, ∃ k' ≠ k, ℓ v k' = ℓ v k ∧ ℓ v' k' = ℓ v' k

/-- The number of distinct labels of the copies of a vertex. -/
def labelCount (ℓ : τ.S ⊕ τ.C → Fin q × Fin 2 → β) (v : τ.S ⊕ τ.C) : ℕ :=
  (Finset.univ.image (ℓ v)).card

variable {τ}

/-- **Walk bound.** Along a walk from the left to the right boundary, the copies of its vertices
carry at most `q · length + 1` distinct labels, counted position by position. -/
theorem sum_labelCount_le (ℓ : τ.S ⊕ τ.C → Fin q × Fin 2 → β) (hcl : τ.IsClosure ℓ)
    (hpa : τ.IsPaired ℓ) {u w : τ.S ⊕ τ.C} (hu : u ∈ τ.leftSet) (hw : w ∈ τ.rightSet)
    (p : τ.graph.Walk u w) :
    (p.support.map (τ.labelCount ℓ)).sum ≤ q * p.length + 1 := by
  classical
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    have h0 : τ.labelCount ℓ = fun _ => 0 := funext fun v => by
      simp [labelCount, Finset.univ_eq_empty]
    simp [h0]
  set t := p.length with ht
  let g : ℕ → τ.S ⊕ τ.C := p.getVert
  let Vtx := Σ i : Fin (t + 1), ↥(Finset.univ.image (ℓ (g i)))
  let node (i : Fin (t + 1)) (k : Fin q × Fin 2) : Vtx :=
    ⟨i, ⟨ℓ (g i) k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩⟩
  have node_eq : ∀ (i : Fin (t + 1)) k k', ℓ (g i) k = ℓ (g i) k' → node i k = node i k' := by
    intro i k k' h
    simp only [node, h]
  let f (i : Fin t) (k : Fin q × Fin 2) : Sym2 Vtx := s(node i.castSucc k, node i.succ k)
  let E : Finset (Sym2 Vtx) := Finset.univ.biUnion fun i => Finset.univ.image (f i)
  let H : SimpleGraph Vtx := SimpleGraph.fromEdgeSet ↑E
  -- the edges
  have hadjv : ∀ i : Fin t, τ.graph.Adj (g i.castSucc) (g i.succ) := fun i =>
    p.adj_getVert_succ (lt_of_lt_of_eq i.isLt ht)
  have hE : E.card ≤ q * t := by
    calc E.card ≤ ∑ i : Fin t, (Finset.univ.image (f i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin t, q := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (card_image_le_of_factor (f i)
            (fun k => (ℓ (g i.castSucc) k, ℓ (g i.succ) k)) fun k k' hk => ?_).trans ?_
          · simp only [Prod.mk.injEq] at hk
            show s(node i.castSucc k, node i.succ k) = s(node i.castSucc k', node i.succ k')
            rw [node_eq _ _ _ hk.1, node_eq _ _ _ hk.2]
          · have h2 := two_mul_card_image_le (fun k => (ℓ (g i.castSucc) k, ℓ (g i.succ) k))
              fun k => by
                obtain ⟨k', hk', h1, h2⟩ := hpa _ _ (hadjv i) k
                exact ⟨k', hk', Prod.ext h1 h2⟩
            simp only [Fintype.card_prod, Fintype.card_fin] at h2
            omega
      _ = q * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_comm]
  have hedge : Nat.card H.edgeSet ≤ E.card := by
    have hsub : H.edgeSet ⊆ ↑E := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    calc Nat.card H.edgeSet ≤ Nat.card (↑E : Set (Sym2 Vtx)) := Nat.card_mono (Set.toFinite _) hsub
      _ = E.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  -- connectivity
  have hadj : ∀ (i : Fin t) k, H.Adj (node i.castSucc k) (node i.succ k) := by
    intro i k
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩), fun h => ?_⟩
    exact (Fin.castSucc_lt_succ (i := i)).ne (congrArg Sigma.fst h)
  have reach_of_eq : ∀ {x y : Vtx}, x = y → H.Reachable x y := fun h =>
    h ▸ SimpleGraph.Reachable.refl _
  have R1 : ∀ (i : ℕ) (hi : i < t + 1) k, H.Reachable (node ⟨0, by omega⟩ k) (node ⟨i, hi⟩ k) := by
    intro i
    induction i with
    | zero => intro _ k; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi k
      exact (ih (by omega) k).trans (hadj ⟨i, by omega⟩ k).reachable
  obtain ⟨xl, hxl⟩ := Finset.mem_image.mp hu
  obtain ⟨xr, hxr⟩ := Finset.mem_image.mp hw
  have hg0 : g 0 = u := p.getVert_zero
  have hgt : g t = w := p.getVert_length
  have glueL : ∀ j, node ⟨0, by omega⟩ (j, 0) = node ⟨0, by omega⟩ (j, 1) := fun j =>
    node_eq _ _ _ (by
      show ℓ (g 0) (j, 0) = ℓ (g 0) (j, 1)
      rw [hg0, ← hxl.2]
      exact hcl.1 xl j)
  have glueR : ∀ j, node ⟨t, by omega⟩ (j, 1) = node ⟨t, by omega⟩ (finRotate q j, 0) := fun j =>
    node_eq _ _ _ (by
      show ℓ (g t) (j, 1) = ℓ (g t) (finRotate q j, 0)
      rw [hgt, ← hxr.2]
      exact hcl.2 xr j)
  have R2 : ∀ (j : ℕ) (hj : j < q),
      H.Reachable (node ⟨0, by omega⟩ (⟨0, hq⟩, 0)) (node ⟨0, by omega⟩ (⟨j, hj⟩, 0)) := by
    intro j
    induction j with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ j ih =>
      intro hj
      have e1 : node ⟨t, by omega⟩ (⟨j, by omega⟩, 1) = node ⟨t, by omega⟩ (⟨j + 1, hj⟩, 0) :=
        (glueR _).trans (by rw [finRotate_mk_of_lt hj])
      exact (((ih (by omega)).trans (reach_of_eq (glueL _))).trans
        (R1 t (by omega) _)).trans ((reach_of_eq e1).trans (R1 t (by omega) _).symm)
  have hreach : ∀ x : Vtx, H.Reachable (node ⟨0, by omega⟩ (⟨0, hq⟩, 0)) x := by
    rintro ⟨i, b, hb⟩
    obtain ⟨⟨j, e⟩, -, rfl⟩ := Finset.mem_image.mp hb
    have h0 : H.Reachable (node ⟨0, by omega⟩ (⟨0, hq⟩, 0)) (node ⟨0, by omega⟩ (j, e)) := by
      fin_cases e
      · exact R2 j.val j.isLt
      · exact (R2 j.val j.isLt).trans (reach_of_eq (glueL _))
    exact h0.trans (R1 i.val i.isLt (j, e))
  have hconn : H.Connected :=
    (SimpleGraph.connected_iff _).mpr ⟨fun x y => (hreach x).symm.trans (hreach y),
      ⟨node ⟨0, by omega⟩ (⟨0, hq⟩, 0)⟩⟩
  have hV := hconn.card_vert_le_card_edgeSet_add_one
  have hcard : Nat.card Vtx = (p.support.map (τ.labelCount ℓ)).sum := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, sum_support_map, ← ht,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.card_coe]
    rfl
  rw [← hcard]
  omega

/-- A vertex that is not isolated has at most `q` distinct labels. -/
theorem labelCount_le_of_not_mem (ℓ : τ.S ⊕ τ.C → Fin q × Fin 2 → β) (hcl : τ.IsClosure ℓ)
    (hpa : τ.IsPaired ℓ) {v : τ.S ⊕ τ.C} (hv : v ∉ τ.isolatedSet) : τ.labelCount ℓ v ≤ q := by
  classical
  simp only [isolatedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_forall,
    not_not] at hv
  rcases hv with ⟨v', hadj⟩ | hl | hr
  · have h := two_mul_card_image_le (ℓ v) fun k => by
      obtain ⟨k', hk', h1, -⟩ := hpa _ _ hadj k
      exact ⟨k', hk', h1⟩
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    simp only [labelCount]
    omega
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hl
    calc τ.labelCount ℓ (τ.left x) ≤ (Finset.univ.image fun j => ℓ (τ.left x) (j, 0)).card := by
          apply Finset.card_le_card
          intro z hz
          obtain ⟨⟨j, e⟩, -, rfl⟩ := Finset.mem_image.mp hz
          fin_cases e
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hcl.1 x j⟩
      _ ≤ q := Finset.card_image_le.trans (by simp)
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hr
    calc τ.labelCount ℓ (τ.right x) ≤ (Finset.univ.image fun j => ℓ (τ.right x) (j, 1)).card := by
          apply Finset.card_le_card
          intro z hz
          obtain ⟨⟨j, e⟩, -, rfl⟩ := Finset.mem_image.mp hz
          fin_cases e
          · refine Finset.mem_image.mpr ⟨(finRotate q).symm j, Finset.mem_univ _, ?_⟩
            have := hcl.2 x ((finRotate q).symm j)
            rw [Equiv.apply_symm_apply] at this
            exact this
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      _ ≤ q := Finset.card_image_le.trans (by simp)

/-- Every vertex has at most `2q` distinct labels. -/
theorem labelCount_le_two_mul (ℓ : τ.S ⊕ τ.C → Fin q × Fin 2 → β) (v : τ.S ⊕ τ.C) :
    τ.labelCount ℓ v ≤ 2 * q :=
  Finset.card_image_le.trans (by simp [mul_comm])

/-- **The separator bound on the label count of the trace closure.** For vertex weights `N ≥ 1` and
a lower bound `w₀` on the weight of every separator,
`w₀ ^ (q − 1) · ∏ N_v ^ {n_v} ≤ (∏ N_v) ^ q · (∏_{v isolated} N_v) ^ q`. -/
theorem separator_bound (N : τ.S ⊕ τ.C → ℕ) (hN : ∀ v, 1 ≤ N v) {w0 : ℕ}
    (hw0 : ∀ X, τ.IsSeparator X → w0 ≤ ∏ v ∈ X, N v)
    (ℓ : τ.S ⊕ τ.C → Fin q × Fin 2 → β) (hcl : τ.IsClosure ℓ) (hpa : τ.IsPaired ℓ) :
    w0 ^ (q - 1) * ∏ v, N v ^ τ.labelCount ℓ v ≤
      (∏ v, N v) ^ q * (∏ v ∈ τ.isolatedSet, N v) ^ q := by
  classical
  let y : τ.S ⊕ τ.C → ℕ := fun v => q - τ.labelCount ℓ v
  have hwalk : ∀ u ∈ τ.leftSet, ∀ w ∈ τ.rightSet, ∀ p : τ.graph.Walk u w,
      q - 1 ≤ (p.support.map y).sum := by
    intro u hu w hw p
    have h1 := sum_labelCount_le ℓ hcl hpa hu hw p
    have h2 : q * (p.length + 1) ≤ (p.support.map y).sum + (p.support.map (τ.labelCount ℓ)).sum := by
      rw [sum_support_map, sum_support_map, ← Finset.sum_add_distrib]
      calc q * (p.length + 1) = ∑ _i ∈ Finset.range (p.length + 1), q := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ => by simp only [y]; omega
    rw [mul_add, mul_one] at h2
    omega
  have hT := pow_le_prod_pow_of_walks (G := τ.graph) (U := τ.leftSet) (W := τ.rightSet) (y := y)
    N hN hw0 hwalk
  calc w0 ^ (q - 1) * ∏ v, N v ^ τ.labelCount ℓ v ≤ (∏ v, N v ^ y v) * ∏ v, N v ^ τ.labelCount ℓ v :=
        Nat.mul_le_mul_right _ hT
    _ = ∏ v, N v ^ (y v + τ.labelCount ℓ v) := by rw [← Finset.prod_mul_distrib]; simp only [pow_add]
    _ ≤ ∏ v, N v ^ (q + if v ∈ τ.isolatedSet then q else 0) := by
        refine Finset.prod_le_prod fun v _ =>
          Nat.pow_le_pow_right (hN v) ?_
        by_cases hv : v ∈ τ.isolatedSet
        · have := labelCount_le_two_mul ℓ v
          simp only [y, hv, ite_true]
          omega
        · have := labelCount_le_of_not_mem ℓ hcl hpa hv
          simp only [y, hv, ite_false]
          omega
    _ = (∏ v, N v) ^ q * (∏ v ∈ τ.isolatedSet, N v) ^ q := by
        have h : ∀ v, N v ^ (q + if v ∈ τ.isolatedSet then q else 0) =
            N v ^ q * (if v ∈ τ.isolatedSet then N v ^ q else 1) := fun v => by
          split_ifs <;> simp [pow_add]
        simp_rw [h]
        rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_ite_mem, Finset.univ_inter,
          Finset.prod_pow]

end Shape

end EllipsoidFitting.GraphMatrix
