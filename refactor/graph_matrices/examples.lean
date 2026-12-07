import refactor.graph_matrices.library

/-!
# The existing graph matrices as instances

* `ofBipartite`: every `BipartiteShape` of `graph/cactus.lean` (a `d × d` graph matrix with one
  coordinate vertex on each side, Hermite degree `0` meaning no edge) is a `Shape`, with the same
  matrix (`ofBipartite_matrix`).
* `gramShape`: the Gram matrix `M_{ij} = ⟨vᵢ, vⱼ⟩²` of `linalg/operators.lean`, an `m × m` matrix
  with sample boundaries, is the all-labelings matrix of the four-cycle shape with two sample and two
  coordinate vertices (`allMatrix_gramShape`). By `allMatrix_eq_sum_quotients` it splits exactly into
  its injective part (the off-diagonal Gram matrix, `a ≠ b`, `i ≠ j`) and the quotients that merge
  the two coordinates or the two samples.
-/

open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

open EllipsoidFitting.Graph

/-! ## Bipartite shapes -/

/-- A bipartite shape of `graph/cactus.lean` as a shape: one coordinate boundary vertex on each
side, and an edge of degree `k` wherever its Fourier index is `k ≠ 0`. -/
abbrev ofBipartite (τ : BipartiteShape) : Shape where
  S := Fin τ.squares
  C := Fin τ.circles
  L := Unit
  R := Unit
  deg a b := if τ.index a b = 0 then 0 else {τ.index a b}
  left _ := Sum.inr τ.left
  right _ := Sum.inr τ.right

theorem edgeProduct_ofBipartite (d k : ℕ) (x : ℝ) :
    edgeProduct d (if k = 0 then 0 else {k}) x = (sampleHermite d k).eval x := by
  split_ifs with h
  · subst h; simp
  · simp

theorem ofBipartite_weight (τ : BipartiteShape) {m d : ℕ} (v : Fin m → Fin d → ℝ)
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    (ofBipartite τ).weight v s c = τ.labelingWeight v s c := by
  simp only [Shape.weight, BipartiteShape.labelingWeight]
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro b _
  exact edgeProduct_ofBipartite d _ _

/-- **Bipartite shapes are instances.** The graph matrix of `ofBipartite τ` is the graph matrix of
`τ`. -/
theorem ofBipartite_matrix (τ : BipartiteShape) {m d : ℕ} (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    (ofBipartite τ).matrix v (fun _ => Sum.inr i) (fun _ => Sum.inr j) = τ.matrix v i j := by
  unfold Shape.matrix BipartiteShape.matrix
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  have hl : ((ofBipartite τ).leftLabel s c = fun _ => Sum.inr i) ↔ c τ.left = i := by
    constructor
    · intro h; exact Sum.inr.inj (congrFun h ())
    · intro h; funext u; exact congrArg Sum.inr h
  have hr : ((ofBipartite τ).rightLabel s c = fun _ => Sum.inr j) ↔ c τ.right = j := by
    constructor
    · intro h; exact Sum.inr.inj (congrFun h ())
    · intro h; funext u; exact congrArg Sum.inr h
  exact if_congr (and_congr hl hr) (ofBipartite_weight τ v s c) rfl

/-! ## The Gram matrix -/

/-- The four-cycle shape of the Gram matrix: samples `0, 1` (the row and column), coordinates
`0, 1`, and a degree-one edge between every sample and every coordinate. -/
abbrev gramShape : Shape where
  S := Fin 2
  C := Fin 2
  L := Unit
  R := Unit
  deg _ _ := {1}
  left _ := Sum.inl 0
  right _ := Sum.inl 1

/-- **The Gram matrix is a graph matrix.** Its entries `⟨vᵢ, vⱼ⟩²` are the all-labelings matrix of
`gramShape`. -/
theorem allMatrix_gramShape {m d : ℕ} (v : Fin m → Fin d → ℝ) (i j : Fin m) :
    gramShape.allMatrix v (fun _ => Sum.inl i) (fun _ => Sum.inl j) = (v i ⬝ᵥ v j) ^ 2 := by
  unfold Shape.allMatrix
  have hcond : ∀ (s : Fin 2 → Fin m) (c : Fin 2 → Fin d),
      (gramShape.leftLabel s c = (fun _ => Sum.inl i) ∧ gramShape.rightLabel s c = fun _ => Sum.inl j)
        ↔ s = ![i, j] := by
    intro s c
    constructor
    · rintro ⟨h1, h2⟩
      have e0 : s 0 = i := Sum.inl.inj (congrFun h1 ())
      have e1 : s 1 = j := Sum.inl.inj (congrFun h2 ())
      funext k
      fin_cases k <;> simp [e0, e1]
    · rintro rfl
      exact ⟨funext fun _ => rfl, funext fun _ => rfl⟩
  refine (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ =>
    if_congr (hcond s c) rfl rfl).trans ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← (piFinTwoEquiv fun _ => Fin d).symm.sum_comp]
  simp only [Shape.weight, gramShape, edgeProduct_singleton, hermite, sampleHermite_one,
    Polynomial.eval_X, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    piFinTwoEquiv_symm_apply, Fintype.sum_prod_type, dotProduct, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp
  ring

end EllipsoidFitting.GraphMatrix
