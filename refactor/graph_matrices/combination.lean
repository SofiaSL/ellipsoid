import refactor.graph_matrices.norm
import refactor.graph_matrices.bookkeeping

/-!
# Linear combinations of graph matrices

The proof works with signed combinations of graph matrices: the retained expansion, the witness
`p(Q)`, the horizontal and vertical corrections. A **term** (`Term L R`) is a shape with a
coefficient and identifications of its boundaries with fixed types `L` and `R`; a **combination**
(`Comb L R`) is a finite family of terms, and its matrix is the sum of the terms' matrices.

* `Comb.matrix_mul`: the product of two combinations is the combination `A.mul B` of all quotient
  shapes of all pairs of terms, exactly (from `matrix_mul_eq_sum`);
* `Comb.trace_matrix`: the trace of a square combination is a finite sum of coefficients times
  total values of closures (from `trace_matrix_eq_sum`);
* `Comb.transpose` and `Comb.matrix_transpose`;
* `Comb.integral_trace`: the expected trace, term by term, from `integral_value`;
* `Comb.CoordinateBoundary`: when every boundary vertex is a coordinate (all `d × d` matrices of the
  proof), every product and trace is boundary-compatible, so words of any length can be expanded by
  repeated `mul` (`Comb.coordinateBoundary_mul`);
* `Comb.measure_opNorm_ge_le`: the trace method for combinations.
-/

open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.GraphMatrix

variable {L K R : Type} [Fintype L] [Fintype K] [Fintype R] [DecidableEq L] [DecidableEq K]
  [DecidableEq R] {m d : ℕ}

/-- A shape with a coefficient and its boundaries identified with `L` and `R`. -/
structure Term (L R : Type) where
  shape : Shape
  coeff : ℝ
  eL : shape.L ≃ L
  eR : shape.R ≃ R

/-- The matrix of a term, indexed by labelings of `L` and `R`. -/
noncomputable def Term.matrix (t : Term L R) (v : Fin m → Fin d → ℝ) :
    Matrix (L → Label m d) (R → Label m d) ℝ :=
  t.coeff • (t.shape.matrix v).submatrix (Shape.boundaryEquiv t.eL.symm m d) (Shape.boundaryEquiv t.eR.symm m d)

/-- A finite signed combination of graph matrices with boundaries `L` and `R`. -/
structure Comb (L R : Type) where
  ι : Type
  [fι : Fintype ι]
  term : ι → Term L R

attribute [instance] Comb.fι

/-- The matrix of a combination. -/
noncomputable def Comb.matrix (A : Comb L R) (v : Fin m → Fin d → ℝ) :
    Matrix (L → Label m d) (R → Label m d) ℝ :=
  ∑ i, (A.term i).matrix v

/-! ## Products -/

/-- The matching of the right boundary of one term with the left boundary of the next. -/
def Term.link (t : Term L K) (u : Term K R) : t.shape.R ≃ u.shape.L := t.eR.trans u.eL.symm

/-- The term of a product attached to an overlap pattern of the two shapes. -/
noncomputable def Term.mul (t : Term L K) (u : Term K R)
    (p : OverlapPattern (Shape.productConstraints t.shape u.shape (t.link u))) : Term L R where
  shape := (Shape.join t.shape u.shape).quotient p.square p.circle
  coeff := t.coeff * u.coeff
  eL := t.eL
  eR := u.eR

theorem Term.matrix_mul (t : Term L K) (u : Term K R)
    (hk : Shape.BoundaryCompatible t.shape u.shape (t.link u)) (v : Fin m → Fin d → ℝ) :
    t.matrix v * u.matrix v = ∑ p, (t.mul u p).matrix v := by
  ext r q
  have h := Shape.matrix_mul_eq_sum t.shape u.shape (t.link u) hk v
    (Shape.boundaryEquiv t.eL.symm m d r) (Shape.boundaryEquiv u.eR.symm m d q)
  have hX : ((t.shape.matrix v).submatrix (Shape.boundaryEquiv t.eL.symm m d)
        (Shape.boundaryEquiv t.eR.symm m d) *
      (u.shape.matrix v).submatrix (Shape.boundaryEquiv u.eL.symm m d)
        (Shape.boundaryEquiv u.eR.symm m d)) r q =
      ∑ p : OverlapPattern (Shape.productConstraints t.shape u.shape (t.link u)),
        ((Shape.join t.shape u.shape).quotient p.square p.circle).matrix v
          (Shape.boundaryEquiv t.eL.symm m d r) (Shape.boundaryEquiv u.eR.symm m d q) := by
    rw [← h]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    exact Fintype.sum_equiv (Shape.boundaryEquiv t.eR.symm m d) _ _ (fun k => by
      congr 2
      funext x
      simp [Shape.boundaryEquiv, Term.link])
  calc (t.matrix v * u.matrix v) r q = (t.coeff * u.coeff) *
        ((t.shape.matrix v).submatrix (Shape.boundaryEquiv t.eL.symm m d)
          (Shape.boundaryEquiv t.eR.symm m d) *
        (u.shape.matrix v).submatrix (Shape.boundaryEquiv u.eL.symm m d)
          (Shape.boundaryEquiv u.eR.symm m d)) r q := by
        simp only [Term.matrix, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
        ring
    _ = ∑ p : OverlapPattern (Shape.productConstraints t.shape u.shape (t.link u)),
        (t.coeff * u.coeff) * ((Shape.join t.shape u.shape).quotient p.square p.circle).matrix v
          (Shape.boundaryEquiv t.eL.symm m d r) (Shape.boundaryEquiv u.eR.symm m d q) := by
        rw [hX, Finset.mul_sum]
    _ = (∑ p, (t.mul u p).matrix v) r q := by
        rw [Matrix.sum_apply]
        exact Finset.sum_congr rfl fun p _ => rfl

/-- All pairs of terms with an overlap pattern each. -/
abbrev Comb.MulIndex (A : Comb L K) (B : Comb K R) :=
  Σ x : A.ι × B.ι, OverlapPattern
    (Shape.productConstraints (A.term x.1).shape (B.term x.2).shape ((A.term x.1).link (B.term x.2)))

/-- The product of two combinations. -/
noncomputable def Comb.mul (A : Comb L K) (B : Comb K R) : Comb L R where
  ι := Comb.MulIndex A B
  term y := (A.term y.1.1).mul (B.term y.1.2) y.2

/-- All products of terms of `A` and `B` are boundary-compatible. -/
def Comb.MulCompatible (A : Comb L K) (B : Comb K R) : Prop :=
  ∀ i j, Shape.BoundaryCompatible (A.term i).shape (B.term j).shape ((A.term i).link (B.term j))

/-- **Products of combinations.** -/
theorem Comb.matrix_mul (A : Comb L K) (B : Comb K R) (hk : A.MulCompatible B)
    (v : Fin m → Fin d → ℝ) : A.matrix v * B.matrix v = (A.mul B).matrix v := by
  calc A.matrix v * B.matrix v = ∑ i, ∑ j, (A.term i).matrix v * (B.term j).matrix v := by
        simp only [Comb.matrix, Matrix.sum_mul, Matrix.mul_sum]
        exact Finset.sum_comm
    _ = ∑ x : A.ι × B.ι, (A.term x.1).matrix v * (B.term x.2).matrix v :=
        (Fintype.sum_prod_type (fun x : A.ι × B.ι => (A.term x.1).matrix v * (B.term x.2).matrix v)).symm
    _ = ∑ x : A.ι × B.ι, ∑ p, ((A.term x.1).mul (B.term x.2) p).matrix v :=
        Finset.sum_congr rfl fun x _ => Term.matrix_mul _ _ (hk x.1 x.2) v
    _ = ∑ y : Comb.MulIndex A B, ((A.term y.1.1).mul (B.term y.1.2) y.2).matrix v :=
        (Fintype.sum_sigma (fun y : Comb.MulIndex A B =>
          ((A.term y.1.1).mul (B.term y.1.2) y.2).matrix v)).symm
    _ = (A.mul B).matrix v := rfl

/-! ## Transposes -/

/-- The transpose of a term. -/
def Term.transpose (t : Term L R) : Term R L where
  shape := t.shape.transpose
  coeff := t.coeff
  eL := t.eR
  eR := t.eL

theorem Term.matrix_transpose (t : Term L R) (v : Fin m → Fin d → ℝ) :
    t.transpose.matrix v = (t.matrix v).transpose := by
  ext r q
  simp only [Term.matrix, Term.transpose, Matrix.smul_apply, Matrix.submatrix_apply,
    Matrix.transpose_apply, Shape.matrix_transpose]
  rfl

/-- The transpose of a combination. -/
def Comb.transpose (A : Comb L R) : Comb R L where
  ι := A.ι
  term i := (A.term i).transpose

theorem Comb.matrix_transpose (A : Comb L R) (v : Fin m → Fin d → ℝ) :
    A.transpose.matrix v = (A.matrix v).transpose := by
  simp only [Comb.matrix, Comb.transpose, Term.matrix_transpose, Matrix.transpose_sum]
  rfl

/-! ## Traces -/

/-- The matching of the right boundary of a square term with its left boundary. -/
def Term.closing (t : Term L L) : t.shape.R ≃ t.shape.L := t.eR.trans t.eL.symm

theorem Term.trace_matrix (t : Term L L) (hk : Shape.SelfCompatible t.shape t.closing)
    (v : Fin m → Fin d → ℝ) :
    (t.matrix v).trace = t.coeff * ∑ p : OverlapPattern (Shape.traceConstraints t.shape t.closing),
      (t.shape.quotient p.square p.circle).value v := by
  rw [← Shape.trace_matrix_eq_sum t.shape t.closing hk v, Term.matrix, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply, id]
  exact Fintype.sum_equiv (Shape.boundaryEquiv t.eL.symm m d) _ _ (fun r => by
    congr 1
    funext x
    simp [Shape.boundaryEquiv, Term.closing])

/-- All terms of a square combination can be closed into a trace. -/
def Comb.TraceCompatible (A : Comb L L) : Prop :=
  ∀ i, Shape.SelfCompatible (A.term i).shape (A.term i).closing

/-- The traced value of a square combination: coefficients times total values of closures. -/
noncomputable def Comb.traceValue (A : Comb L L) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ i, (A.term i).coeff * ∑ p : OverlapPattern (Shape.traceConstraints (A.term i).shape (A.term i).closing),
    ((A.term i).shape.quotient p.square p.circle).value v

/-- **Traces of combinations.** -/
theorem Comb.trace_matrix (A : Comb L L) (hk : A.TraceCompatible) (v : Fin m → Fin d → ℝ) :
    (A.matrix v).trace = A.traceValue v := by
  simp only [Comb.matrix, Matrix.trace_sum, Comb.traceValue]
  exact Finset.sum_congr rfl fun i _ => Term.trace_matrix _ (hk i) v

set_option maxHeartbeats 1000000 in
/-- **Expected traces of combinations.** -/
theorem Comb.integral_trace (A : Comb L L) (hk : A.TraceCompatible) :
    (∫ v, (A.matrix v).trace ∂gaussianSample d m) =
      ∑ i, (A.term i).coeff * ∑ p : OverlapPattern
          (Shape.traceConstraints (A.term i).shape (A.term i).closing),
        (m.descFactorial (Fintype.card ((A.term i).shape.quotient p.square p.circle).S) : ℝ) *
          (d.descFactorial (Fintype.card ((A.term i).shape.quotient p.square p.circle).C) : ℝ) *
            ((A.term i).shape.quotient p.square p.circle).edgeMomentProduct d := by
  simp_rw [Comb.trace_matrix A hk, Comb.traceValue]
  have hint : ∀ i, Integrable (fun v : Fin m → Fin d → ℝ => (A.term i).coeff *
      ∑ p : OverlapPattern (Shape.traceConstraints (A.term i).shape (A.term i).closing),
        ((A.term i).shape.quotient p.square p.circle).value v) (gaussianSample d m) := fun i =>
    (integrable_finsetSum (f := fun (p : OverlapPattern
        (Shape.traceConstraints (A.term i).shape (A.term i).closing)) (v : Fin m → Fin d → ℝ) =>
        ((A.term i).shape.quotient p.square p.circle).value v) Finset.univ fun p _ =>
      ((A.term i).shape.quotient p.square p.circle).value_integrable).const_mul _
  refine (integral_finsetSum (μ := gaussianSample d m) Finset.univ fun i _ => hint i).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (integral_const_mul _ _).trans ?_
  congr 1
  refine (integral_finsetSum (μ := gaussianSample d m) Finset.univ fun p _ =>
    ((A.term i).shape.quotient p.square p.circle).value_integrable).trans ?_
  exact Finset.sum_congr rfl fun p _ => ((A.term i).shape.quotient p.square p.circle).integral_value

/-! ## Coordinate boundaries -/

/-- Every boundary vertex of every term is a coordinate vertex. -/
def Comb.CoordinateBoundary (A : Comb L R) : Prop :=
  ∀ i, (∀ x, ((A.term i).shape.left x).isRight) ∧ ∀ x, ((A.term i).shape.right x).isRight

theorem Comb.mulCompatible_of_coordinate (A : Comb L K) (B : Comb K R)
    (hA : A.CoordinateBoundary) (hB : B.CoordinateBoundary) : A.MulCompatible B := by
  intro i j t
  have h1 := (hA i).2 t
  have h2 := (hB j).1 ((A.term i).link (B.term j) t)
  rw [Sum.isRight_iff] at h1 h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  rw [ha, hb]
  rfl

theorem Comb.traceCompatible_of_coordinate (A : Comb L L) (hA : A.CoordinateBoundary) :
    A.TraceCompatible := by
  intro i t
  have h1 := (hA i).2 t
  have h2 := (hA i).1 ((A.term i).closing t)
  rw [Sum.isRight_iff] at h1 h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  rw [ha, hb]
  rfl

/-- Products of coordinate-boundary combinations have coordinate boundaries, so words of any length
expand by repeated `mul`. -/
theorem Comb.coordinateBoundary_mul (A : Comb L K) (B : Comb K R) (hA : A.CoordinateBoundary)
    (hB : B.CoordinateBoundary) : (A.mul B).CoordinateBoundary := by
  intro y
  constructor
  · intro x
    have h := (hA y.1.1).1 x
    change (Sum.map (Quotient.mk _) (Quotient.mk _)
      (Sum.map Sum.inl Sum.inl ((A.term y.1.1).shape.left x))).isRight
    rw [Sum.isRight_iff] at h
    obtain ⟨a, ha⟩ := h
    rw [ha]
    rfl
  · intro x
    have h := (hB y.1.2).2 x
    change (Sum.map (Quotient.mk _) (Quotient.mk _)
      (Sum.map Sum.inr Sum.inr ((B.term y.1.2).shape.right x))).isRight
    rw [Sum.isRight_iff] at h
    obtain ⟨a, ha⟩ := h
    rw [ha]
    rfl

theorem Comb.coordinateBoundary_transpose (A : Comb L R) (hA : A.CoordinateBoundary) :
    A.transpose.CoordinateBoundary := fun i => ⟨(hA i).2, (hA i).1⟩

/-! ## Norms of combinations -/

/-- The polynomial matrix of a combination. -/
noncomputable def Comb.matrixPoly (A : Comb L R) :
    Matrix (L → Label m d) (R → Label m d) (MvPolynomial (Fin m × Fin d) ℝ) :=
  ∑ i, (A.term i).coeff • ((A.term i).shape.matrixPoly).submatrix
    (Shape.boundaryEquiv (A.term i).eL.symm m d) (Shape.boundaryEquiv (A.term i).eR.symm m d)

theorem Comb.matrix_eq_map (A : Comb L R) (v : Fin m → Fin d → ℝ) :
    A.matrix v = A.matrixPoly.map (MvPolynomial.eval fun p => v p.1 p.2) := by
  ext r q
  simp only [Comb.matrix, Comb.matrixPoly, Term.matrix, Matrix.sum_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, map_sum, MvPolynomial.smul_eval,
    Shape.eval_matrixPoly]

/-- **High-probability norm bounds for combinations.** -/
theorem Comb.measure_opNorm_ge_le (A : Comb L R) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v | t ≤ ‖A.matrix v‖} ≤
      ENNReal.ofReal ((∫ v, (((A.matrix v).transpose * A.matrix v) ^ (2 ^ j)).trace
        ∂gaussianSample d m) / t ^ (2 * 2 ^ j)) := by
  apply GraphMatrix.measure_opNorm_ge_le _ (fun v => A.matrix v) j _ ht
  simp_rw [Comb.matrix_eq_map]
  exact (isPolyFn_trace_pow A.matrixPoly (2 ^ j)).integrable

end EllipsoidFitting.GraphMatrix
