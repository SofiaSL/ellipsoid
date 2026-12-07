import refactor.graph_matrices.norm_bound

/-!
# Parity of vertex degrees

The parity argument of Potechin–Turner–Venkat–Wein (*Near-optimal fitting of ellipsoids to random
points*, Lemma 6.4 and Proposition 6.6): the total Hermite degree at a vertex adds under
identification of vertices, and by the handshake lemma, in each connected component the degrees sum
to an even number. So if the only vertices of odd degree are the two boundary vertices, they are
connected, every vertex separator is nonempty, and the separator norm bound gains a factor.

* `Shape.vertexDegree`: the total Hermite degree at a vertex.
* `Shape.vertexDegree_quotient_inl`, `Shape.vertexDegree_quotient_inr`: the degree of a class of a
  quotient is the sum of the degrees of its members.
* `Shape.even_sum_vertexDegree_component`: the degrees in a connected component sum to an even
  number.
* `Shape.reachable_of_odd`: a vertex of odd degree is connected to the only other vertex that may
  have odd degree.
* `Shape.min_le_separator_weight`: if a left and a right boundary vertex are connected, every
  separator has weight at least `min m d`.
-/

open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

namespace Shape

variable (τ : Shape)

/-- The total Hermite degree at a vertex. -/
def vertexDegree : τ.S ⊕ τ.C → ℕ
  | Sum.inl a => ∑ b, (τ.deg a b).sum
  | Sum.inr b => ∑ a, (τ.deg a b).sum

/-- **Degrees add under identification** (sample classes). -/
theorem vertexDegree_quotient_inl (πS : Setoid τ.S) (πC : Setoid τ.C) (a : τ.S) :
    letI : DecidableEq (Quotient πS) := Classical.decEq _
    (τ.quotient πS πC).vertexDegree (Sum.inl (Quotient.mk πS a)) =
      ∑ a' ∈ Finset.univ.filter (fun a' => Quotient.mk πS a' = Quotient.mk πS a),
        τ.vertexDegree (Sum.inl a') := by
  classical
  show (∑ B : Quotient πC, ((τ.quotient πS πC).deg (Quotient.mk πS a) B).sum) = _
  simp only [vertexDegree]
  have h : ∀ B : Quotient πC, ((τ.quotient πS πC).deg (Quotient.mk πS a) B).sum =
      ∑ a' ∈ Finset.univ.filter (fun a' => Quotient.mk πS a' = Quotient.mk πS a),
        ∑ b ∈ Finset.univ.filter (fun b => Quotient.mk πC b = B), (τ.deg a' b).sum := by
    intro B
    show (∑ a' ∈ Finset.univ.filter (fun a' => Quotient.mk πS a' = Quotient.mk πS a),
      ∑ b ∈ Finset.univ.filter (fun b => Quotient.mk πC b = B), τ.deg a' b).sum = _
    simp only [multiset_sum_finset_sum]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  exact Finset.sum_fiberwise Finset.univ (Quotient.mk πC) _

/-- **Degrees add under identification** (coordinate classes). -/
theorem vertexDegree_quotient_inr (πS : Setoid τ.S) (πC : Setoid τ.C) (b : τ.C) :
    letI : DecidableEq (Quotient πC) := Classical.decEq _
    (τ.quotient πS πC).vertexDegree (Sum.inr (Quotient.mk πC b)) =
      ∑ b' ∈ Finset.univ.filter (fun b' => Quotient.mk πC b' = Quotient.mk πC b),
        τ.vertexDegree (Sum.inr b') := by
  classical
  show (∑ A : Quotient πS, ((τ.quotient πS πC).deg A (Quotient.mk πC b)).sum) = _
  simp only [vertexDegree]
  have h : ∀ A : Quotient πS, ((τ.quotient πS πC).deg A (Quotient.mk πC b)).sum =
      ∑ b' ∈ Finset.univ.filter (fun b' => Quotient.mk πC b' = Quotient.mk πC b),
        ∑ a ∈ Finset.univ.filter (fun a => Quotient.mk πS a = A), (τ.deg a b').sum := by
    intro A
    show (∑ a ∈ Finset.univ.filter (fun a => Quotient.mk πS a = A),
      ∑ b' ∈ Finset.univ.filter (fun b' => Quotient.mk πC b' = Quotient.mk πC b), τ.deg a b').sum = _
    simp only [multiset_sum_finset_sum]
    exact Finset.sum_comm
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  exact Finset.sum_fiberwise Finset.univ (Quotient.mk πS) (fun a => (τ.deg a b').sum)

open Classical in
/-- **Handshake.** The degrees in the connected component of `u` sum to an even number. -/
theorem even_sum_vertexDegree_component (u : τ.S ⊕ τ.C) :
    Even (∑ v ∈ Finset.univ.filter (τ.graph.Reachable u), τ.vertexDegree v) := by
  classical
  set p := τ.graph.Reachable u
  let X := ∑ a, ∑ b, if p (Sum.inl a) ∧ p (Sum.inr b) then (τ.deg a b).sum else 0
  have hreach : ∀ a b, (τ.deg a b).sum ≠ 0 → (p (Sum.inl a) ↔ p (Sum.inr b)) := by
    intro a b h
    have hadj : τ.graph.Adj (Sum.inl a) (Sum.inr b) := (τ.graph_adj_inl_inr a b).mpr h
    exact ⟨fun ha => ha.trans hadj.reachable, fun hb => hb.trans hadj.symm.reachable⟩
  have h1 : (∑ a, if p (Sum.inl a) then τ.vertexDegree (Sum.inl a) else 0) = X := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [vertexDegree]
    split_ifs with ha
    · refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h0 : (τ.deg a b).sum = 0
      · simp [h0]
      · rw [if_pos ⟨ha, (hreach a b h0).mp ha⟩]
    · simp [ha]
  have h2 : (∑ b, if p (Sum.inr b) then τ.vertexDegree (Sum.inr b) else 0) = X := by
    rw [show X = ∑ b, ∑ a, if p (Sum.inl a) ∧ p (Sum.inr b) then (τ.deg a b).sum else 0 from
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [vertexDegree]
    split_ifs with hb
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h0 : (τ.deg a b).sum = 0
      · simp [h0]
      · rw [if_pos ⟨(hreach a b h0).mpr hb, hb⟩]
    · simp [hb]
  rw [Finset.sum_filter, Fintype.sum_sum_type, h1, h2]
  exact ⟨X, rfl⟩

/-- **Odd vertices are connected.** If `u` has odd degree and every vertex other than `u` and `w`
has even degree, then `u` and `w` are connected. -/
theorem reachable_of_odd {u w : τ.S ⊕ τ.C} (hu : Odd (τ.vertexDegree u))
    (heven : ∀ v, v ≠ u → v ≠ w → Even (τ.vertexDegree v)) : τ.graph.Reachable u w := by
  classical
  by_contra hw
  have hmem : u ∈ Finset.univ.filter (τ.graph.Reachable u) := by simp
  have h := τ.even_sum_vertexDegree_component u
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hmem] at h
  have hrest : Even (∑ v ∈ Finset.univ.filter (τ.graph.Reachable u) \ {u}, τ.vertexDegree v) := by
    refine Finset.even_sum _ fun v hv => ?_
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hv
    exact heven v hv.2 fun hvw => hw (hvw ▸ hv.1)
  exact (Nat.not_even_iff_odd.mpr (hu.add_even hrest)) h

/-- If a left and a right boundary vertex are connected, every separator is nonempty. -/
theorem separator_nonempty_of_reachable {u w : τ.S ⊕ τ.C} (hu : u ∈ τ.leftSet)
    (hw : w ∈ τ.rightSet) (h : τ.graph.Reachable u w) {X : Finset (τ.S ⊕ τ.C)}
    (hX : τ.IsSeparator X) : X.Nonempty := by
  obtain ⟨p⟩ := h
  obtain ⟨x, -, hx⟩ := hX u hu w hw p
  exact ⟨x, hx⟩

/-- **The separator weight of a connected boundary.** If a left and a right boundary vertex are
connected, every separator has weight at least `min m d`, so `min m d` is a valid `w₀` in
`measure_opNorm_ge_le_separator`. -/
theorem min_le_separator_weight {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) {u w : τ.S ⊕ τ.C}
    (hu : u ∈ τ.leftSet) (hw : w ∈ τ.rightSet) (h : τ.graph.Reachable u w)
    {X : Finset (τ.S ⊕ τ.C)} (hX : τ.IsSeparator X) :
    min m d ≤ ∏ v ∈ X, τ.vertexWeight m d v := by
  obtain ⟨x, hx⟩ := τ.separator_nonempty_of_reachable hu hw h hX
  have hone : ∀ v, 1 ≤ τ.vertexWeight m d v := fun v => by
    rcases v with a | b <;> simpa [vertexWeight]
  calc min m d ≤ τ.vertexWeight m d x := by
        rcases x with a | b
        · exact min_le_left _ _
        · exact min_le_right _ _
    _ ≤ ∏ v ∈ X, τ.vertexWeight m d v :=
        Finset.single_le_prod (fun v _ => hone v) hx

end Shape

end EllipsoidFitting.GraphMatrix
