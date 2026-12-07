import refactor.graph_matrices.product

/-!
# Moments of graph matrices

Under the Gaussian sample, an injective labeling puts every edge of a shape on its own coordinate,
so the expected weight factors over the edges (`integral_weight`):

`E[weight] = ∏_{a,b} edgeMoment(deg a b)`,

where `edgeMoment` is the Wick count of `refactor/graph_matrices/gaussian.lean`. Summing over the
injective labelings:

* `integral_value`: the expected total value of a shape is
  `(m)_{|S|} · (d)_{|C|} · ∏_{a,b} edgeMoment(deg a b)`, with `(n)_k` the descending factorial;
* `integral_matrix`: an expected entry is the number of injective labelings with the given boundary
  labels times the same product;
* `integral_value_eq_zero_of_singleton` and `integral_value_eq_zero_of_odd`: a shape with an edge
  carrying a single positive Hermite factor, or an edge of odd total degree, has mean zero;
* `integral_allValue`, `integral_trace`: by the exact identities of `partition.lean` and
  `product.lean`, the expectations of all-labelings values and of traces are sums of these over
  quotient shapes.

All weights are polynomials in the sample (`weight_isPolyFn`), hence integrable.
-/

open MeasureTheory
open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

namespace Shape

variable (τ : Shape) {m d : ℕ}

/-- The weight of a labeling is a polynomial in the sample. -/
theorem weight_isPolyFn (s : τ.S → Fin m) (c : τ.C → Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => τ.weight v s c) :=
  ⟨τ.weightPoly s c, fun v => (τ.eval_weightPoly v s c).symm⟩

theorem weight_integrable (s : τ.S → Fin m) (c : τ.C → Fin d) :
    Integrable (fun v : Fin m → Fin d → ℝ => τ.weight v s c) (gaussianSample d m) :=
  (τ.weight_isPolyFn s c).integrable

/-- The product over the edges of their Gaussian moments. -/
noncomputable def edgeMomentProduct (d : ℕ) : ℝ := ∏ a, ∏ b, edgeMoment d (τ.deg a b)

theorem edgeMomentProduct_nonneg (d : ℕ) : 0 ≤ τ.edgeMomentProduct d :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => edgeMoment_nonneg _ _

/-- **Expected weight of an injective labeling.** Every edge sits on its own coordinate, so the
expectation factors into edge moments. -/
theorem integral_weight (s : τ.S ↪ Fin m) (c : τ.C ↪ Fin d) :
    (∫ v, τ.weight v s c ∂gaussianSample d m) = τ.edgeMomentProduct d := by
  have h := integral_injective_product (d := d) (m := m) (s.prodMap c)
    (fun x : τ.S × τ.C => edgeProduct d (τ.deg x.1 x.2))
  have hw : (fun v : Fin m → Fin d → ℝ => τ.weight v s c) =
      fun v => ∏ x : τ.S × τ.C, edgeProduct d (τ.deg x.1 x.2)
        (v ((s.prodMap c) x).1 ((s.prodMap c) x).2) := by
    funext v
    rw [weight, ← Finset.univ_product_univ, Finset.prod_product]
    rfl
  rw [hw, h, edgeMomentProduct, ← Finset.univ_product_univ, Finset.prod_product]
  rfl

/-- **Expected total value.** -/
theorem integral_value :
    (∫ v, τ.value v ∂gaussianSample d m) =
      (m.descFactorial (Fintype.card τ.S) : ℝ) * (d.descFactorial (Fintype.card τ.C) : ℝ) *
        τ.edgeMomentProduct d := by
  unfold value
  have h1 := integral_finsetSum (μ := gaussianSample d m) (Finset.univ : Finset (τ.S ↪ Fin m))
    (f := fun (s : τ.S ↪ Fin m) (v : Fin m → Fin d → ℝ) => ∑ c : τ.C ↪ Fin d, τ.weight v s c)
    (fun s _ => integrable_finsetSum Finset.univ fun c _ => τ.weight_integrable s c)
  have h2 : ∀ s : τ.S ↪ Fin m, (∫ v, ∑ c : τ.C ↪ Fin d, τ.weight v s c ∂gaussianSample d m) =
      ∑ c : τ.C ↪ Fin d, τ.edgeMomentProduct d := fun s =>
    (integral_finsetSum (μ := gaussianSample d m) (Finset.univ : Finset (τ.C ↪ Fin d))
      (f := fun (c : τ.C ↪ Fin d) (v : Fin m → Fin d → ℝ) => τ.weight v s c)
      (fun c _ => τ.weight_integrable s c)).trans
      (Finset.sum_congr rfl fun c _ => τ.integral_weight s c)
  refine (h1.trans (Finset.sum_congr rfl fun s _ => h2 s)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- The number of injective labelings with given boundary labels. -/
noncomputable def boundaryCount (r : τ.L → Label m d) (q : τ.R → Label m d) : ℕ :=
  (Finset.univ.filter fun x : (τ.S ↪ Fin m) × (τ.C ↪ Fin d) =>
    τ.leftLabel x.1 x.2 = r ∧ τ.rightLabel x.1 x.2 = q).card

/-- **Expected entry.** -/
theorem integral_matrix (r : τ.L → Label m d) (q : τ.R → Label m d) :
    (∫ v, τ.matrix v r q ∂gaussianSample d m) = (τ.boundaryCount r q : ℝ) * τ.edgeMomentProduct d := by
  unfold matrix
  have hi : ∀ (s : τ.S ↪ Fin m) (c : τ.C ↪ Fin d), Integrable (fun v : Fin m → Fin d → ℝ =>
      if τ.leftLabel s c = r ∧ τ.rightLabel s c = q then τ.weight v s c else 0)
      (gaussianSample d m) := by
    intro s c
    split_ifs
    · exact τ.weight_integrable s c
    · exact integrable_zero _ _ _
  have hterm : ∀ (s : τ.S ↪ Fin m) (c : τ.C ↪ Fin d), (∫ v, (if τ.leftLabel s c = r ∧
      τ.rightLabel s c = q then τ.weight v s c else 0) ∂gaussianSample d m) =
      if τ.leftLabel s c = r ∧ τ.rightLabel s c = q then τ.edgeMomentProduct d else 0 := by
    intro s c
    split_ifs
    · exact τ.integral_weight s c
    · simp
  have h1 := integral_finsetSum (μ := gaussianSample d m) (Finset.univ : Finset (τ.S ↪ Fin m))
    (f := fun (s : τ.S ↪ Fin m) (v : Fin m → Fin d → ℝ) => ∑ c : τ.C ↪ Fin d,
      if τ.leftLabel s c = r ∧ τ.rightLabel s c = q then τ.weight v s c else 0)
    (fun s _ => integrable_finsetSum Finset.univ fun c _ => hi s c)
  have h2 : ∀ s : τ.S ↪ Fin m, (∫ v, ∑ c : τ.C ↪ Fin d, (if τ.leftLabel s c = r ∧
      τ.rightLabel s c = q then τ.weight v s c else 0) ∂gaussianSample d m) =
      ∑ c : τ.C ↪ Fin d, if τ.leftLabel s c = r ∧ τ.rightLabel s c = q then
        τ.edgeMomentProduct d else 0 := fun s =>
    (integral_finsetSum (μ := gaussianSample d m) (Finset.univ : Finset (τ.C ↪ Fin d))
      (f := fun (c : τ.C ↪ Fin d) (v : Fin m → Fin d → ℝ) =>
        if τ.leftLabel s c = r ∧ τ.rightLabel s c = q then τ.weight v s c else 0)
      (fun c _ => hi s c)).trans (Finset.sum_congr rfl fun c _ => hterm s c)
  refine (h1.trans (Finset.sum_congr rfl fun s _ => h2 s)).trans ?_
  refine (Fintype.sum_prod_type (fun z : (τ.S ↪ Fin m) × (τ.C ↪ Fin d) =>
    if τ.leftLabel z.1 z.2 = r ∧ τ.rightLabel z.1 z.2 = q then τ.edgeMomentProduct d else 0)).symm.trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- A shape with an edge carrying a single positive Hermite factor has mean zero. -/
theorem integral_value_eq_zero_of_singleton {a : τ.S} {b : τ.C} {k : ℕ} (hk : 0 < k)
    (hab : τ.deg a b = {k}) : (∫ v, τ.value v ∂gaussianSample d m) = 0 := by
  rw [integral_value]
  have h0 : τ.edgeMomentProduct d = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    rw [hab]
    exact edgeMoment_singleton hk
  rw [h0, mul_zero]

/-- A shape with an edge of odd total degree has mean zero. -/
theorem integral_value_eq_zero_of_odd {a : τ.S} {b : τ.C} (hab : Odd (τ.deg a b).sum) :
    (∫ v, τ.value v ∂gaussianSample d m) = 0 := by
  rw [integral_value]
  have h0 : τ.edgeMomentProduct d = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    exact edgeMoment_of_odd hab
  rw [h0, mul_zero]

theorem value_integrable : Integrable (fun v : Fin m → Fin d → ℝ => τ.value v) (gaussianSample d m) :=
  integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun c _ => τ.weight_integrable s c

theorem allValue_integrable :
    Integrable (fun v : Fin m → Fin d → ℝ => τ.allValue v) (gaussianSample d m) :=
  integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun c _ => τ.weight_integrable s c

/-- **Expected all-labelings value**, as a sum over quotient shapes. -/
theorem integral_allValue :
    (∫ v, τ.allValue v ∂gaussianSample d m) =
      ∑ π : Setoid τ.S × Setoid τ.C,
        (m.descFactorial (Fintype.card (τ.quotient π.1 π.2).S) : ℝ) *
          (d.descFactorial (Fintype.card (τ.quotient π.1 π.2).C) : ℝ) *
            (τ.quotient π.1 π.2).edgeMomentProduct d := by
  simp_rw [allValue_eq_sum_quotients]
  exact (integral_finsetSum Finset.univ fun π _ => (τ.quotient π.1 π.2).value_integrable).trans
    (Finset.sum_congr rfl fun π _ => (τ.quotient π.1 π.2).integral_value)

/-- **Expected trace**, as a sum over the closures of the shape. -/
theorem integral_trace (e : τ.R ≃ τ.L) (hk : SelfCompatible τ e) :
    (∫ v, ((τ.matrix v).submatrix id (boundaryEquiv e.symm m d)).trace ∂gaussianSample d m) =
      ∑ p : OverlapPattern (traceConstraints τ e),
        (m.descFactorial (Fintype.card (τ.quotient p.square p.circle).S) : ℝ) *
          (d.descFactorial (Fintype.card (τ.quotient p.square p.circle).C) : ℝ) *
            (τ.quotient p.square p.circle).edgeMomentProduct d := by
  simp_rw [trace_matrix_eq_sum τ e hk]
  exact (integral_finsetSum Finset.univ fun p _ => (τ.quotient p.square p.circle).value_integrable).trans
    (Finset.sum_congr rfl fun p _ => (τ.quotient p.square p.circle).integral_value)

end Shape

end EllipsoidFitting.GraphMatrix
