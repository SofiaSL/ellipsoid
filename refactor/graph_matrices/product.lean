import refactor.graph_matrices.overlap

/-!
# Products and traces of graph matrices

**Products.** Let `α`, `β` be shapes and `e : α.R ≃ β.L` match the right boundary of `α` with the
left boundary of `β`, with matched points of the same kind (`BoundaryCompatible`). Then the product
of their graph matrices is a finite sum of graph matrices, exactly:

`M_α · M_β = Σ_γ M_{(α ⊔ β)/γ}`  (`matrix_mul_eq_sum`),

over the overlap patterns `γ` of the disjoint union in which vertices of `α` stay distinct, vertices
of `β` stay distinct, and the matched boundary vertices are identified (`productConstraints`).
Vertices of `α` and of `β` may coincide, and those coincidences are the patterns. Multi-edges arise
when an edge of `α` and an edge of `β` land on the same pair of vertices; their degree multisets are
added. No coefficients and no error terms appear.

**Traces.** For a shape with `e : τ.R ≃ τ.L`, the trace of its graph matrix, with columns matched to
rows along `e`, is the sum of the total values of its closures
(`trace_matrix_eq_sum`): quotient shapes in which each right boundary vertex is identified with the
matched left boundary vertex, and other vertices may or may not be identified.

The all-labelings matrix of a product follows by expanding both factors with
`allMatrix_eq_sum_quotients` and applying `matrix_mul_eq_sum` to each pair of quotients.
-/

open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

namespace Shape

variable {m d : ℕ}

/-- A sum over a subtype is a sum over the whole type of a dependent indicator. -/
theorem sum_subtype_dite {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (F : {x // P x} → ℝ) : (∑ i, F i) = ∑ x, if h : P x then F ⟨x, h⟩ else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun x => if h : P x then F ⟨x, h⟩ else 0)]
  have h2 : (∑ i : {x // ¬P x}, (if h : P i.1 then F ⟨i.1, h⟩ else 0)) = 0 :=
    Finset.sum_eq_zero fun i _ => dif_neg i.2
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]

/-- Matched boundary points are of the same kind. -/
def BoundaryCompatible (α β : Shape) (e : α.R ≃ β.L) : Prop :=
  ∀ t, (α.right t).isLeft = (β.left (e t)).isLeft

/-- The constraints of a product: injective on each factor, matched boundary vertices identified. -/
def productConstraints (α β : Shape) (e : α.R ≃ β.L) :
    OverlapConstraints (join α β).S (join α β).C where
  squareDistinct x y := (∃ a a', a ≠ a' ∧ x = Sum.inl a ∧ y = Sum.inl a') ∨
    ∃ b b', b ≠ b' ∧ x = Sum.inr b ∧ y = Sum.inr b'
  circleDistinct x y := (∃ a a', a ≠ a' ∧ x = Sum.inl a ∧ y = Sum.inl a') ∨
    ∃ b b', b ≠ b' ∧ x = Sum.inr b ∧ y = Sum.inr b'
  squareGlue x y := ∃ t a b, α.right t = Sum.inl a ∧ β.left (e t) = Sum.inl b ∧
    x = Sum.inl a ∧ y = Sum.inr b
  circleGlue x y := ∃ t a b, α.right t = Sum.inr a ∧ β.left (e t) = Sum.inr b ∧
    x = Sum.inl a ∧ y = Sum.inr b

/-- The four injective labelings of a product whose matched boundary labels agree. -/
abbrev ProductLabels (α β : Shape) (e : α.R ≃ β.L) (m d : ℕ) :=
  {x : (α.S ↪ Fin m) × (α.C ↪ Fin d) × (β.S ↪ Fin m) × (β.C ↪ Fin d) //
    β.leftLabel x.2.2.1 x.2.2.2 = boundaryEquiv e m d (α.rightLabel x.1 x.2.1)}

theorem join_leftLabel (α β : Shape) (s : α.S → Fin m) (s' : β.S → Fin m) (c : α.C → Fin d)
    (c' : β.C → Fin d) :
    (join α β).leftLabel (Sum.elim s s') (Sum.elim c c') = α.leftLabel s c := by
  funext x
  show Sum.map (Sum.elim s s') (Sum.elim c c') (Sum.map Sum.inl Sum.inl (α.left x)) =
    Sum.map s c (α.left x)
  cases α.left x <;> rfl

theorem join_rightLabel (α β : Shape) (s : α.S → Fin m) (s' : β.S → Fin m) (c : α.C → Fin d)
    (c' : β.C → Fin d) :
    (join α β).rightLabel (Sum.elim s s') (Sum.elim c c') = β.rightLabel s' c' := by
  funext x
  show Sum.map (Sum.elim s s') (Sum.elim c c') (Sum.map Sum.inr Sum.inr (β.right x)) =
    Sum.map s' c' (β.right x)
  cases β.right x <;> rfl

theorem join_weight (α β : Shape) (v : Fin m → Fin d → ℝ) (s : α.S → Fin m) (s' : β.S → Fin m)
    (c : α.C → Fin d) (c' : β.C → Fin d) :
    (join α β).weight v (Sum.elim s s') (Sum.elim c c') = α.weight v s c * β.weight v s' c' :=
  weight_join α β v _ _

/-- Constrained labelings of the disjoint union are exactly pairs of injective labelings whose
matched boundary labels agree. -/
noncomputable def productLabelEquiv (α β : Shape) (e : α.R ≃ β.L) (hk : BoundaryCompatible α β e) :
    OverlapLabeling (productConstraints α β e) d m ≃ ProductLabels α β e m d where
  toFun l := ⟨(⟨l.square ∘ Sum.inl, fun a a' h => by
        by_contra hne; exact l.square_distinct _ _ (Or.inl ⟨a, a', hne, rfl, rfl⟩) h⟩,
      ⟨l.circle ∘ Sum.inl, fun a a' h => by
        by_contra hne; exact l.circle_distinct _ _ (Or.inl ⟨a, a', hne, rfl, rfl⟩) h⟩,
      ⟨l.square ∘ Sum.inr, fun a a' h => by
        by_contra hne; exact l.square_distinct _ _ (Or.inr ⟨a, a', hne, rfl, rfl⟩) h⟩,
      ⟨l.circle ∘ Sum.inr, fun a a' h => by
        by_contra hne; exact l.circle_distinct _ _ (Or.inr ⟨a, a', hne, rfl, rfl⟩) h⟩), by
      funext y
      obtain ⟨t, rfl⟩ := e.surjective y
      simp only [leftLabel, rightLabel, vertexLabel, boundaryEquiv, Equiv.arrowCongr_apply,
        Function.comp_apply, Equiv.symm_apply_apply, Equiv.refl_apply]
      have hkt := hk t
      rcases ha : α.right t with a | a <;> rcases hb : β.left (e t) with b | b <;>
        rw [ha, hb] at hkt <;> simp at hkt
      · exact congrArg Sum.inl (l.square_glue _ _ ⟨t, a, b, ha, hb, rfl, rfl⟩).symm
      · exact congrArg Sum.inr (l.circle_glue _ _ ⟨t, a, b, ha, hb, rfl, rfl⟩).symm⟩
  invFun x :=
    { square := Sum.elim x.1.1 x.1.2.2.1
      circle := Sum.elim x.1.2.1 x.1.2.2.2
      square_distinct := by
        rintro _ _ (⟨a, a', h, rfl, rfl⟩ | ⟨b, b', h, rfl, rfl⟩) he
        · exact h (x.1.1.injective he)
        · exact h (x.1.2.2.1.injective he)
      circle_distinct := by
        rintro _ _ (⟨a, a', h, rfl, rfl⟩ | ⟨b, b', h, rfl, rfl⟩) he
        · exact h (x.1.2.1.injective he)
        · exact h (x.1.2.2.2.injective he)
      square_glue := by
        rintro _ _ ⟨t, a, b, ha, hb, rfl, rfl⟩
        have h := congrFun x.2 (e t)
        simp only [leftLabel, rightLabel, vertexLabel, boundaryEquiv, Equiv.arrowCongr_apply,
          Function.comp_apply, Equiv.symm_apply_apply, Equiv.refl_apply, ha, hb, Sum.map_inl] at h
        exact (Sum.inl.inj h).symm
      circle_glue := by
        rintro _ _ ⟨t, a, b, ha, hb, rfl, rfl⟩
        have h := congrFun x.2 (e t)
        simp only [leftLabel, rightLabel, vertexLabel, boundaryEquiv, Equiv.arrowCongr_apply,
          Function.comp_apply, Equiv.symm_apply_apply, Equiv.refl_apply, ha, hb, Sum.map_inr] at h
        exact (Sum.inr.inj h).symm }
  left_inv l := by
    apply OverlapLabeling.ext
    · funext x; cases x <;> rfl
    · funext x; cases x <;> rfl
  right_inv x := rfl

@[simp] theorem productLabelEquiv_symm_square (α β : Shape) (e : α.R ≃ β.L)
    (hk : BoundaryCompatible α β e) (x : ProductLabels α β e m d) :
    ((productLabelEquiv α β e hk).symm x).square = Sum.elim x.1.1 x.1.2.2.1 := rfl

@[simp] theorem productLabelEquiv_symm_circle (α β : Shape) (e : α.R ≃ β.L)
    (hk : BoundaryCompatible α β e) (x : ProductLabels α β e m d) :
    ((productLabelEquiv α β e hk).symm x).circle = Sum.elim x.1.2.1 x.1.2.2.2 := rfl

/-- **Product of graph matrices.** The product of two graph matrices is the sum, over the overlap
patterns of the disjoint union that identify the matched boundary vertices, of the graph matrices of
the quotient shapes. -/
theorem matrix_mul_eq_sum (α β : Shape) (e : α.R ≃ β.L) (hk : BoundaryCompatible α β e)
    (v : Fin m → Fin d → ℝ) (r : α.L → Label m d) (q : β.R → Label m d) :
    (α.matrix v * (β.matrix v).submatrix (boundaryEquiv e m d) id) r q =
      ∑ p : OverlapPattern (productConstraints α β e),
        ((join α β).quotient p.square p.circle).matrix v r q := by
  rw [← (join α β).sum_overlapLabelings_matrix (productConstraints α β e) v r q,
    ← (productLabelEquiv α β e hk).symm.sum_comp, sum_subtype_dite]
  simp only [Fintype.sum_prod_type]
  have expand : ∀ k : α.R → Label m d, α.matrix v r k * β.matrix v (boundaryEquiv e m d k) q =
      ∑ sa : α.S ↪ Fin m, ∑ ca : α.C ↪ Fin d, ∑ sb : β.S ↪ Fin m, ∑ cb : β.C ↪ Fin d,
        (if α.leftLabel sa ca = r ∧ α.rightLabel sa ca = k then α.weight v sa ca else 0) *
          (if β.leftLabel sb cb = boundaryEquiv e m d k ∧ β.rightLabel sb cb = q then
            β.weight v sb cb else 0) := by
    intro k
    simp only [matrix]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun sa _ => ?_
    simp_rw [Finset.sum_mul_sum]
    exact Finset.sum_comm
  rw [Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, id]
  rw [Finset.sum_congr rfl fun k _ => expand k]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sa _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ca _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sb _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun cb _ => ?_
  rw [Finset.sum_eq_single (α.rightLabel sa ca)]
  · have hl := join_leftLabel α β sa sb ca cb
    have hr := join_rightLabel α β sa sb ca cb
    by_cases hc : β.leftLabel sb cb = boundaryEquiv e m d (α.rightLabel sa ca)
    · rw [dif_pos hc]
      simp only [productLabelEquiv_symm_square, productLabelEquiv_symm_circle]
      rw [join_weight]
      by_cases h1 : α.leftLabel sa ca = r
      · by_cases h2 : β.rightLabel sb cb = q
        · rw [if_pos ⟨h1, trivial⟩, if_pos ⟨hc, h2⟩]
          exact (if_pos ⟨hl.trans h1, hr.trans h2⟩).symm
        · rw [if_pos ⟨h1, trivial⟩, if_neg (fun h => h2 h.2), mul_zero]
          exact (if_neg (fun h => h2 (hr.symm.trans h.2))).symm
      · rw [if_neg (fun h => h1 h.1), zero_mul]
        exact (if_neg (fun h => h1 (hl.symm.trans h.1))).symm
    · rw [dif_neg hc]
      by_cases h1 : α.leftLabel sa ca = r
      · rw [if_pos ⟨h1, rfl⟩, if_neg (fun h => hc h.1), mul_zero]
      · rw [if_neg (fun h => h1 h.1), zero_mul]
  · intro k _ hk
    rw [if_neg (fun h => hk h.2.symm), zero_mul]
  · simp

/-! ## Traces -/

/-- Matched boundary points of a square shape are of the same kind. -/
def SelfCompatible (τ : Shape) (e : τ.R ≃ τ.L) : Prop :=
  ∀ t, (τ.right t).isLeft = (τ.left (e t)).isLeft

/-- The constraints of a trace: injective, and each right boundary vertex identified with the matched
left boundary vertex. -/
def traceConstraints (τ : Shape) (e : τ.R ≃ τ.L) : OverlapConstraints τ.S τ.C where
  squareDistinct x y := x ≠ y
  circleDistinct x y := x ≠ y
  squareGlue x y := ∃ t, τ.right t = Sum.inl x ∧ τ.left (e t) = Sum.inl y
  circleGlue x y := ∃ t, τ.right t = Sum.inr x ∧ τ.left (e t) = Sum.inr y

/-- Injective labelings whose right boundary labels equal the matched left boundary labels. -/
abbrev TraceLabels (τ : Shape) (e : τ.R ≃ τ.L) (m d : ℕ) :=
  {x : (τ.S ↪ Fin m) × (τ.C ↪ Fin d) //
    τ.rightLabel x.1 x.2 = boundaryEquiv e.symm m d (τ.leftLabel x.1 x.2)}

noncomputable def traceLabelEquiv (τ : Shape) (e : τ.R ≃ τ.L) (hk : SelfCompatible τ e) :
    OverlapLabeling (traceConstraints τ e) d m ≃ TraceLabels τ e m d where
  toFun l := ⟨(⟨l.square, fun a a' h => by by_contra hne; exact l.square_distinct _ _ hne h⟩,
      ⟨l.circle, fun a a' h => by by_contra hne; exact l.circle_distinct _ _ hne h⟩), by
      funext t
      simp only [leftLabel, rightLabel, vertexLabel, boundaryEquiv, Equiv.arrowCongr_apply,
        Function.comp_apply, Equiv.symm_symm, Equiv.refl_apply]
      have hkt := hk t
      rcases ha : τ.right t with a | a <;> rcases hb : τ.left (e t) with b | b <;>
        rw [ha, hb] at hkt <;> simp at hkt
      · exact congrArg Sum.inl (l.square_glue _ _ ⟨t, ha, hb⟩)
      · exact congrArg Sum.inr (l.circle_glue _ _ ⟨t, ha, hb⟩)⟩
  invFun x :=
    { square := x.1.1
      circle := x.1.2
      square_distinct := fun a a' h he => h (x.1.1.injective he)
      circle_distinct := fun a a' h he => h (x.1.2.injective he)
      square_glue := by
        rintro a b ⟨t, ha, hb⟩
        have h := congrFun x.2 t
        simp only [leftLabel, rightLabel, vertexLabel, boundaryEquiv, Equiv.arrowCongr_apply,
          Function.comp_apply, Equiv.symm_symm, Equiv.refl_apply, ha, hb, Sum.map_inl] at h
        exact Sum.inl.inj h
      circle_glue := by
        rintro a b ⟨t, ha, hb⟩
        have h := congrFun x.2 t
        simp only [leftLabel, rightLabel, vertexLabel, boundaryEquiv, Equiv.arrowCongr_apply,
          Function.comp_apply, Equiv.symm_symm, Equiv.refl_apply, ha, hb, Sum.map_inr] at h
        exact Sum.inr.inj h }
  left_inv l := OverlapLabeling.ext rfl rfl
  right_inv x := rfl

/-- **Trace of a graph matrix.** With columns matched to rows along `e`, the trace of a graph matrix
is the sum of the total values of the closures of the shape. -/
theorem trace_matrix_eq_sum (τ : Shape) (e : τ.R ≃ τ.L) (hk : SelfCompatible τ e)
    (v : Fin m → Fin d → ℝ) :
    ((τ.matrix v).submatrix id (boundaryEquiv e.symm m d)).trace =
      ∑ p : OverlapPattern (traceConstraints τ e), (τ.quotient p.square p.circle).value v := by
  rw [← τ.sum_overlapLabelings_value (traceConstraints τ e) v,
    ← (traceLabelEquiv τ e hk).symm.sum_comp, sum_subtype_dite]
  simp only [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply, id, matrix]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (τ.leftLabel s c)]
  · by_cases h : τ.rightLabel s c = boundaryEquiv e.symm m d (τ.leftLabel s c)
    · rw [if_pos ⟨rfl, h⟩, dif_pos h]
      rfl
    · rw [if_neg (fun h' => h h'.2), dif_neg h]
  · intro r _ hr
    rw [if_neg (fun h => hr h.1.symm)]
  · simp


/-! ## Compatibility of quotients and disjoint unions

These let the product and trace identities be iterated: the quotient shapes they produce have the
boundaries of the factors, so they can be multiplied again or closed into a trace. -/

theorem isLeft_quotient_right (τ : Shape) (πS : Setoid τ.S) (πC : Setoid τ.C) (t : τ.R) :
    ((τ.quotient πS πC).right t).isLeft = (τ.right t).isLeft := by
  change (Sum.map (Quotient.mk πS) (Quotient.mk πC) (τ.right t)).isLeft = _
  cases τ.right t <;> rfl

theorem isLeft_quotient_left (τ : Shape) (πS : Setoid τ.S) (πC : Setoid τ.C) (t : τ.L) :
    ((τ.quotient πS πC).left t).isLeft = (τ.left t).isLeft := by
  change (Sum.map (Quotient.mk πS) (Quotient.mk πC) (τ.left t)).isLeft = _
  cases τ.left t <;> rfl

theorem isLeft_join_left (α β : Shape) (t : α.L) : ((join α β).left t).isLeft = (α.left t).isLeft := by
  change (Sum.map Sum.inl Sum.inl (α.left t)).isLeft = _
  cases α.left t <;> rfl

theorem isLeft_join_right (α β : Shape) (t : β.R) :
    ((join α β).right t).isLeft = (β.right t).isLeft := by
  change (Sum.map Sum.inr Sum.inr (β.right t)).isLeft = _
  cases β.right t <;> rfl

/-- A quotient of a product can be multiplied by a shape on the right whenever the second factor
could. -/
theorem boundaryCompatible_quotient_join (α β γ : Shape) (πS : Setoid (join α β).S)
    (πC : Setoid (join α β).C) (e : β.R ≃ γ.L) (h : BoundaryCompatible β γ e) :
    BoundaryCompatible ((join α β).quotient πS πC) γ e := fun t =>
  ((isLeft_quotient_right (join α β) πS πC t).trans (isLeft_join_right α β t)).trans (h t)

/-- A quotient of a product can be multiplied by a shape on the left whenever the first factor
could. -/
theorem boundaryCompatible_join_quotient (γ α β : Shape) (πS : Setoid (join α β).S)
    (πC : Setoid (join α β).C) (e : γ.R ≃ α.L) (h : BoundaryCompatible γ α e) :
    BoundaryCompatible γ ((join α β).quotient πS πC) e := fun t =>
  (h t).trans ((isLeft_quotient_left (join α β) πS πC (e t)).trans (isLeft_join_left α β (e t))).symm

/-- A quotient of a product can be closed into a trace whenever the right boundary of the second
factor matches the left boundary of the first. -/
theorem selfCompatible_quotient_join (α β : Shape) (πS : Setoid (join α β).S)
    (πC : Setoid (join α β).C) (e : β.R ≃ α.L) (h : BoundaryCompatible β α e) :
    SelfCompatible ((join α β).quotient πS πC) e := fun t =>
  (((isLeft_quotient_right (join α β) πS πC t).trans (isLeft_join_right α β t)).trans (h t)).trans
    ((isLeft_quotient_left (join α β) πS πC (e t)).trans (isLeft_join_left α β (e t))).symm

end Shape

end EllipsoidFitting.GraphMatrix
