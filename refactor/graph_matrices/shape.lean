import refactor.graph_matrices.gaussian
import graph.finite.setoid

/-!
# Shapes and graph matrices

A **shape** is a small bipartite multigraph: sample vertices `S` (labeled in `Fin m`), coordinate
vertices `C` (labeled in `Fin d`), and on each sample–coordinate pair a multiset of Hermite degrees
(the empty multiset is no edge). Its rows are indexed by labelings of a left boundary `L` and its
columns by labelings of a right boundary `R`; each boundary point is a sample or a coordinate vertex,
and the two boundaries may share vertices.

Given the sample `v : Fin m → Fin d → ℝ`, a labeling `s : S → Fin m`, `c : C → Fin d` has weight
`∏_{a,b} ∏_{k ∈ deg a b} h_k(v (s a) (c b))`. Two matrices are attached to a shape:

* `matrix τ v`: the **graph matrix**, summing over injective labelings (`s`, `c` embeddings);
* `allMatrix τ v`: the sum over all labelings.

They are related by `allMatrix_eq_sum_quotients` in `refactor/graph_matrices/partition.lean`.

This file also defines the polynomial versions (`matrixPoly`, `allMatrixPoly`), the total value of
a shape (`value`, the sum of all its entries), transposition, isomorphisms of shapes and invariance
of the matrix under them, the disjoint union of two shapes (`join`), and the quotient of a shape by
an identification of its vertices (`quotient`), with the weight identity `weight_quotient`.
-/

open MeasureTheory Polynomial
open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

/-- A label of a vertex: a sample index or a coordinate index. -/
abbrev Label (m d : ℕ) := Fin m ⊕ Fin d

/-- A graph-matrix shape. -/
structure Shape where
  /-- Sample vertices. -/
  S : Type
  /-- Coordinate vertices. -/
  C : Type
  /-- Left boundary points (the row index). -/
  L : Type
  /-- Right boundary points (the column index). -/
  R : Type
  [fS : Fintype S]
  [fC : Fintype C]
  [fL : Fintype L]
  [fR : Fintype R]
  [dS : DecidableEq S]
  [dC : DecidableEq C]
  [dL : DecidableEq L]
  [dR : DecidableEq R]
  /-- The Hermite degrees on each sample–coordinate pair; empty means no edge. -/
  deg : S → C → Multiset ℕ
  /-- The vertex at each left boundary point. -/
  left : L → S ⊕ C
  /-- The vertex at each right boundary point. -/
  right : R → S ⊕ C

attribute [instance] Shape.fS Shape.fC Shape.fL Shape.fR Shape.dS Shape.dC Shape.dL Shape.dR

namespace Shape

variable (τ : Shape) {m d : ℕ}

/-! ## Labelings, weights and matrices -/

/-- The label of each vertex under a labeling. -/
def vertexLabel (s : τ.S → Fin m) (c : τ.C → Fin d) : τ.S ⊕ τ.C → Label m d := Sum.map s c

/-- The labels of the left and right boundary under a labeling. -/
def leftLabel (s : τ.S → Fin m) (c : τ.C → Fin d) : τ.L → Label m d := τ.vertexLabel s c ∘ τ.left
def rightLabel (s : τ.S → Fin m) (c : τ.C → Fin d) : τ.R → Label m d := τ.vertexLabel s c ∘ τ.right

/-- The weight of a labeling: the product over all edges of their Hermite factors. -/
noncomputable def weight (v : Fin m → Fin d → ℝ) (s : τ.S → Fin m) (c : τ.C → Fin d) : ℝ :=
  ∏ a, ∏ b, edgeProduct d (τ.deg a b) (v (s a) (c b))

/-- The **graph matrix**: the sum over injective labelings with the given boundary labels. -/
noncomputable def matrix (v : Fin m → Fin d → ℝ) : Matrix (τ.L → Label m d) (τ.R → Label m d) ℝ :=
  fun r q => ∑ s : τ.S ↪ Fin m, ∑ c : τ.C ↪ Fin d,
    if τ.leftLabel s c = r ∧ τ.rightLabel s c = q then τ.weight v s c else 0

/-- The sum over all labelings with the given boundary labels. -/
noncomputable def allMatrix (v : Fin m → Fin d → ℝ) : Matrix (τ.L → Label m d) (τ.R → Label m d) ℝ :=
  fun r q => ∑ s : τ.S → Fin m, ∑ c : τ.C → Fin d,
    if τ.leftLabel s c = r ∧ τ.rightLabel s c = q then τ.weight v s c else 0

/-- The total of a shape over injective labelings: the sum of all entries of its matrix. -/
noncomputable def value (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ s : τ.S ↪ Fin m, ∑ c : τ.C ↪ Fin d, τ.weight v s c

/-- The total of a shape over all labelings. -/
noncomputable def allValue (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ s : τ.S → Fin m, ∑ c : τ.C → Fin d, τ.weight v s c

private theorem sum_ite_boundary {L R X : Type*} [Fintype L] [Fintype R] [DecidableEq L]
    [DecidableEq R] {m d : ℕ} (fl : L → Label m d) (fr : R → Label m d) (w : X) [AddCommMonoid X] :
    (∑ r : L → Label m d, ∑ q : R → Label m d, if fl = r ∧ fr = q then w else 0) = w := by
  simp only [ite_and]
  rw [Finset.sum_eq_single fl (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  simp

/-- The entries of the graph matrix sum to the total value. -/
theorem sum_matrix (v : Fin m → Fin d → ℝ) : (∑ r, ∑ q, τ.matrix v r q) = τ.value v := by
  simp only [matrix, value]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun q _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  exact sum_ite_boundary _ _ _

theorem sum_allMatrix (v : Fin m → Fin d → ℝ) : (∑ r, ∑ q, τ.allMatrix v r q) = τ.allValue v := by
  simp only [allMatrix, allValue]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun q _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  exact sum_ite_boundary _ _ _

/-- A shape without boundary has a `1 × 1` matrix whose entry is its total value. -/
theorem matrix_of_isEmpty [IsEmpty τ.L] [IsEmpty τ.R] (v : Fin m → Fin d → ℝ)
    (r : τ.L → Label m d) (q : τ.R → Label m d) : τ.matrix v r q = τ.value v := by
  have hr : ∀ f : τ.L → Label m d, f = r := fun f => funext fun x => isEmptyElim x
  have hq : ∀ f : τ.R → Label m d, f = q := fun f => funext fun x => isEmptyElim x
  simp [matrix, value, hr, hq]

theorem allMatrix_of_isEmpty [IsEmpty τ.L] [IsEmpty τ.R] (v : Fin m → Fin d → ℝ)
    (r : τ.L → Label m d) (q : τ.R → Label m d) : τ.allMatrix v r q = τ.allValue v := by
  have hr : ∀ f : τ.L → Label m d, f = r := fun f => funext fun x => isEmptyElim x
  have hq : ∀ f : τ.R → Label m d, f = q := fun f => funext fun x => isEmptyElim x
  simp [allMatrix, allValue, hr, hq]

/-! ## Polynomial versions -/

/-- The weight of a labeling as a polynomial in the entries of the sample. -/
noncomputable def weightPoly (s : τ.S → Fin m) (c : τ.C → Fin d) : MvPolynomial (Fin m × Fin d) ℝ :=
  ∏ a, ∏ b, ((τ.deg a b).map fun k => (hermite d k).eval₂ MvPolynomial.C
    (MvPolynomial.X (s a, c b))).prod

/-- The graph matrix with polynomial entries. -/
noncomputable def matrixPoly :
    Matrix (τ.L → Label m d) (τ.R → Label m d) (MvPolynomial (Fin m × Fin d) ℝ) :=
  fun r q => ∑ s : τ.S ↪ Fin m, ∑ c : τ.C ↪ Fin d,
    if τ.leftLabel s c = r ∧ τ.rightLabel s c = q then τ.weightPoly s c else 0

/-- The all-labelings matrix with polynomial entries. -/
noncomputable def allMatrixPoly :
    Matrix (τ.L → Label m d) (τ.R → Label m d) (MvPolynomial (Fin m × Fin d) ℝ) :=
  fun r q => ∑ s : τ.S → Fin m, ∑ c : τ.C → Fin d,
    if τ.leftLabel s c = r ∧ τ.rightLabel s c = q then τ.weightPoly s c else 0

theorem eval_weightPoly (v : Fin m → Fin d → ℝ) (s : τ.S → Fin m) (c : τ.C → Fin d) :
    MvPolynomial.eval (fun p => v p.1 p.2) (τ.weightPoly s c) = τ.weight v s c := by
  simp only [weightPoly, weight, edgeProduct, map_prod, map_multiset_prod, Multiset.map_map]
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro b _
  congr 1
  apply Multiset.map_congr rfl
  intro k _
  simp [Function.comp_apply, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]

/-- Evaluating the polynomial graph matrix at the sample gives the graph matrix. -/
theorem eval_matrixPoly (v : Fin m → Fin d → ℝ) (r : τ.L → Label m d) (q : τ.R → Label m d) :
    MvPolynomial.eval (fun p => v p.1 p.2) (τ.matrixPoly r q) = τ.matrix v r q := by
  simp only [matrixPoly, matrix, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp [eval_weightPoly]

theorem eval_allMatrixPoly (v : Fin m → Fin d → ℝ) (r : τ.L → Label m d) (q : τ.R → Label m d) :
    MvPolynomial.eval (fun p => v p.1 p.2) (τ.allMatrixPoly r q) = τ.allMatrix v r q := by
  simp only [allMatrixPoly, allMatrix, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp [eval_weightPoly]

/-! ## Transpose -/

/-- The shape with its two boundaries exchanged. -/
def transpose : Shape where
  S := τ.S
  C := τ.C
  L := τ.R
  R := τ.L
  deg := τ.deg
  left := τ.right
  right := τ.left

theorem matrix_transpose (v : Fin m → Fin d → ℝ) : τ.transpose.matrix v = (τ.matrix v).transpose := by
  ext r q
  simp only [matrix, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · rfl

theorem allMatrix_transpose (v : Fin m → Fin d → ℝ) :
    τ.transpose.allMatrix v = (τ.allMatrix v).transpose := by
  ext r q
  simp only [allMatrix, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · rfl

@[simp] theorem transpose_transpose : τ.transpose.transpose = τ := rfl

/-! ## Isomorphisms -/

/-- An isomorphism of shapes: bijections of the vertices and boundary points that preserve the
Hermite degrees and the boundary vertices. -/
structure Iso (τ σ : Shape) where
  eS : τ.S ≃ σ.S
  eC : τ.C ≃ σ.C
  eL : τ.L ≃ σ.L
  eR : τ.R ≃ σ.R
  deg : ∀ a b, σ.deg (eS a) (eC b) = τ.deg a b
  left : ∀ x, σ.left (eL x) = Sum.map eS eC (τ.left x)
  right : ∀ x, σ.right (eR x) = Sum.map eS eC (τ.right x)

variable {τ}

/-- Relabeling of boundary label functions along a bijection of boundary points. -/
def boundaryEquiv {X Y : Type*} (e : X ≃ Y) (m d : ℕ) : (X → Label m d) ≃ (Y → Label m d) :=
  e.arrowCongr (Equiv.refl _)

private def embCongr {α β γ : Type*} (e : α ≃ β) : (α ↪ γ) ≃ (β ↪ γ) where
  toFun f := e.symm.toEmbedding.trans f
  invFun f := e.toEmbedding.trans f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

theorem Iso.weight_eq {σ : Shape} (e : Iso τ σ) (v : Fin m → Fin d → ℝ) (s : τ.S → Fin m)
    (c : τ.C → Fin d) : τ.weight v s c = σ.weight v (s ∘ e.eS.symm) (c ∘ e.eC.symm) := by
  unfold weight
  apply Fintype.prod_equiv e.eS
  intro a
  apply Fintype.prod_equiv e.eC
  intro b
  simp [e.deg]

/-- **Isomorphism invariance.** Isomorphic shapes have the same graph matrix, up to relabeling the
boundary points. -/
theorem Iso.matrix_eq {σ : Shape} (e : Iso τ σ) (v : Fin m → Fin d → ℝ) (r : τ.L → Label m d)
    (q : τ.R → Label m d) :
    σ.matrix v (boundaryEquiv e.eL m d r) (boundaryEquiv e.eR m d q) = τ.matrix v r q := by
  unfold matrix
  symm
  apply Fintype.sum_equiv (embCongr e.eS)
  intro s
  apply Fintype.sum_equiv (embCongr e.eC)
  intro c
  have hl : σ.leftLabel (embCongr e.eS s) (embCongr e.eC c) = boundaryEquiv e.eL m d (τ.leftLabel s c) := by
    funext y
    obtain ⟨x, rfl⟩ := e.eL.surjective y
    simp only [leftLabel, vertexLabel, boundaryEquiv, Equiv.arrowCongr_apply, Function.comp_apply,
      Equiv.symm_apply_apply, Equiv.refl_apply, e.left]
    cases τ.left x <;> simp [embCongr]
  have hr : σ.rightLabel (embCongr e.eS s) (embCongr e.eC c) = boundaryEquiv e.eR m d (τ.rightLabel s c) := by
    funext y
    obtain ⟨x, rfl⟩ := e.eR.surjective y
    simp only [rightLabel, vertexLabel, boundaryEquiv, Equiv.arrowCongr_apply, Function.comp_apply,
      Equiv.symm_apply_apply, Equiv.refl_apply, e.right]
    cases τ.right x <;> simp [embCongr]
  simp only [hl, hr, (boundaryEquiv e.eL m d).injective.eq_iff,
    (boundaryEquiv e.eR m d).injective.eq_iff]
  exact if_congr Iff.rfl (e.weight_eq v s c) rfl

/-- Isomorphic shapes have the same total value. -/
theorem Iso.value_eq {σ : Shape} (e : Iso τ σ) (v : Fin m → Fin d → ℝ) : σ.value v = τ.value v := by
  unfold value
  symm
  apply Fintype.sum_equiv (embCongr e.eS)
  intro s
  apply Fintype.sum_equiv (embCongr e.eC)
  intro c
  rw [e.weight_eq v s c]
  rfl

variable (τ)

/-! ## Disjoint union -/

/-- The disjoint union of two shapes, with the left boundary of the first and the right boundary of
the second. -/
def join (α β : Shape) : Shape where
  S := α.S ⊕ β.S
  C := α.C ⊕ β.C
  L := α.L
  R := β.R
  deg
    | .inl a, .inl b => α.deg a b
    | .inr a, .inr b => β.deg a b
    | _, _ => 0
  left x := Sum.map Sum.inl Sum.inl (α.left x)
  right x := Sum.map Sum.inr Sum.inr (β.right x)

/-- The weight of a labeling of a disjoint union is the product of the weights of its parts. -/
theorem weight_join (α β : Shape) (v : Fin m → Fin d → ℝ) (s : (join α β).S → Fin m)
    (c : (join α β).C → Fin d) :
    (join α β).weight v s c =
      α.weight v (s ∘ Sum.inl) (c ∘ Sum.inl) * β.weight v (s ∘ Sum.inr) (c ∘ Sum.inr) := by
  change (∏ a : α.S ⊕ β.S, ∏ b : α.C ⊕ β.C, _) = _
  simp only [Fintype.prod_sum_type, weight, join, edgeProduct_zero, Finset.prod_const_one, mul_one,
    one_mul]
  rfl

/-- The disjoint union of a finite family of shapes, without boundary: the vertices of a trace word
before its boundaries are identified. -/
abbrev sigma {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι → Shape) : Shape where
  S := Σ i, (σ i).S
  C := Σ i, (σ i).C
  L := Empty
  R := Empty
  deg x y := if h : x.1 = y.1 then (σ y.1).deg (h ▸ x.2) y.2 else 0
  left := Empty.elim
  right := Empty.elim

@[simp] theorem sigma_deg_self {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι → Shape) (i : ι)
    (a : (σ i).S) (b : (σ i).C) : (sigma σ).deg ⟨i, a⟩ ⟨i, b⟩ = (σ i).deg a b :=
  dite_eq_left (rfl : i = i)

theorem sigma_deg_of_ne {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι → Shape) {i j : ι}
    (h : i ≠ j) (a : (σ i).S) (b : (σ j).C) : (sigma σ).deg ⟨i, a⟩ ⟨j, b⟩ = 0 :=
  dite_eq_right h

/-- The weight of a labeling of a disjoint union is the product of the weights of its parts. -/
theorem weight_sigma {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι → Shape)
    (v : Fin m → Fin d → ℝ) (s : (sigma σ).S → Fin m) (c : (sigma σ).C → Fin d) :
    (sigma σ).weight v s c = ∏ i, (σ i).weight v (fun a => s ⟨i, a⟩) (fun b => c ⟨i, b⟩) := by
  change (∏ x : Σ i, (σ i).S, ∏ y : Σ i, (σ i).C, _) = _
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.prod_sigma, Finset.prod_eq_single i]
  · exact Finset.prod_congr rfl fun b _ => by rw [sigma_deg_self]
  · intro j _ hj
    exact Finset.prod_eq_one fun b _ => by rw [sigma_deg_of_ne σ (Ne.symm hj), edgeProduct_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-! ## Quotients -/

/-- The quotient of a shape by identifications `πS` of its sample vertices and `πC` of its coordinate
vertices. Edges between merged vertices are merged: their degree multisets are added. -/
noncomputable def quotient (πS : Setoid τ.S) (πC : Setoid τ.C) : Shape :=
  letI : DecidableEq (Quotient πS) := Classical.decEq _
  letI : DecidableEq (Quotient πC) := Classical.decEq _
  { S := Quotient πS
    C := Quotient πC
    L := τ.L
    R := τ.R
    fS := Fintype.ofFinite _
    fC := Fintype.ofFinite _
    deg := fun A B => ∑ a ∈ Finset.univ.filter (fun a => Quotient.mk πS a = A),
      ∑ b ∈ Finset.univ.filter (fun b => Quotient.mk πC b = B), τ.deg a b
    left := fun x => Sum.map (Quotient.mk πS) (Quotient.mk πC) (τ.left x)
    right := fun x => Sum.map (Quotient.mk πS) (Quotient.mk πC) (τ.right x) }

theorem edgeProduct_finset_sum {ι : Type*} (s : Finset ι) (M : ι → Multiset ℕ) (x : ℝ) :
    edgeProduct d (∑ i ∈ s, M i) x = ∏ i ∈ s, edgeProduct d (M i) x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, edgeProduct_add, ih]

/-- **Weight of a quotient.** Labeling a quotient shape is labeling the original shape by
class-constant labels, with the same weight. -/
theorem weight_quotient (πS : Setoid τ.S) (πC : Setoid τ.C) (v : Fin m → Fin d → ℝ)
    (s : Quotient πS → Fin m) (c : Quotient πC → Fin d) :
    (τ.quotient πS πC).weight v s c = τ.weight v (s ∘ Quotient.mk πS) (c ∘ Quotient.mk πC) := by
  let Q := τ.quotient πS πC
  let qS : τ.S → Q.S := Quotient.mk πS
  let qC : τ.C → Q.C := Quotient.mk πC
  have key : ∀ (A : Q.S) (B : Q.C), edgeProduct d (Q.deg A B) (v (s A) (c B)) =
      ∏ a ∈ Finset.univ.filter (fun a => qS a = A), ∏ b ∈ Finset.univ.filter (fun b => qC b = B),
        edgeProduct d (τ.deg a b) (v (s (qS a)) (c (qC b))) := by
    intro A B
    show edgeProduct d (∑ a ∈ Finset.univ.filter (fun a => qS a = A),
      ∑ b ∈ Finset.univ.filter (fun b => qC b = B), τ.deg a b) (v (s A) (c B)) = _
    rw [edgeProduct_finset_sum]
    apply Finset.prod_congr rfl
    intro a ha
    rw [edgeProduct_finset_sum]
    apply Finset.prod_congr rfl
    intro b hb
    rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  change (∏ A : Q.S, ∏ B : Q.C, edgeProduct d (Q.deg A B) (v (s A) (c B))) = _
  simp_rw [key]
  have h1 : ∀ A : Q.S, (∏ B : Q.C, ∏ a ∈ Finset.univ.filter (fun a => qS a = A),
      ∏ b ∈ Finset.univ.filter (fun b => qC b = B), edgeProduct d (τ.deg a b) (v (s (qS a)) (c (qC b)))) =
      ∏ a ∈ Finset.univ.filter (fun a => qS a = A), ∏ b, edgeProduct d (τ.deg a b) (v (s (qS a)) (c (qC b))) := by
    intro A
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro a _
    exact Finset.prod_fiberwise Finset.univ qC _
  simp_rw [h1]
  exact Finset.prod_fiberwise Finset.univ qS _

end Shape

end EllipsoidFitting.GraphMatrix
