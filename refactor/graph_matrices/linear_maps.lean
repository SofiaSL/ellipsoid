import refactor.graph_matrices.bridges
import graph.compressed.mp_inverse_identity

/-!
# The linear maps of the construction as shape operations

The proof is built from the constraint map `𝓛(X)ᵢ = vᵢᵀ X vᵢ`, its adjoint `𝓛*(w) = Σᵢ wᵢ vᵢvᵢᵀ`,
the Gram matrix `M = (⟨vᵢ,vⱼ⟩²)` and the off-diagonal Gram matrix. In the all-labelings convention
these are exact operations on shapes:

* `constraintShape`: `𝓛` applied to the all-labelings matrix of a shape with coordinate boundaries
  is the all-labelings matrix of the shape with a new sample vertex joined to both boundary
  coordinates (`constraintMap_allMatrix`);
* `liftShape`: `𝓛*` applied to the all-labelings vector of a shape with a sample boundary is the
  all-labelings matrix of the shape with two new coordinate vertices joined to it
  (`liftMap_sampleVector`);
* `Shape.sampleAllMatrix`: all labelings on samples, injective labelings on coordinates; the
  off-diagonal Gram matrix is `gramShape.sampleAllMatrix` (`offdiagGram_eq`).
-/

open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

open EllipsoidFitting.Graph

namespace Shape

variable {m d : ℕ}

/-! ## Sum manipulations -/

theorem sum_swap4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ e, F a b c e) = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e :=
  calc _ = ∑ a, ∑ c, ∑ b, ∑ e, F a b c e := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ e, F a b c e := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, F a b c e :=
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- A sum over labelings of `Option S` splits into the label of `none` and a labeling of `S`. -/
theorem sum_option_fun {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (G : (Option S → Fin n) → ℝ) :
    (∑ s, G s) = ∑ t : Fin n, ∑ s' : S → Fin n, G (fun o => o.elim t s') := by
  rw [← Fintype.sum_prod_type' (f := fun t s' => G (fun o => o.elim t s'))]
  exact Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ => Fin n)) _ _ (fun s => by
    congr 1
    funext o
    cases o <;> rfl)

/-! ## The constraint map -/

/-- The degrees of a new sample vertex joined by degree-one edges to `cl` and `cr`. -/
def pinDeg {C : Type} [DecidableEq C] (cl cr : C) (b : C) : Multiset ℕ :=
  (if b = cl then {1} else 0) + (if b = cr then {1} else 0)

theorem prod_pinDeg {C : Type} [Fintype C] [DecidableEq C] (cl cr : C) (d : ℕ) (x : C → ℝ) :
    (∏ b, edgeProduct d (pinDeg cl cr b) (x b)) = x cl * x cr := by
  simp only [pinDeg, edgeProduct_add, Finset.prod_mul_distrib]
  have h : ∀ c : C, (∏ b, edgeProduct d (if b = c then {1} else 0) (x b)) = x c := by
    intro c
    rw [Finset.prod_eq_single c (fun b _ hb => by rw [if_neg hb]; simp) (by simp)]
    simp
  rw [h cl, h cr]

/-- `𝓛` on shapes: a new sample vertex, the row index, joined to the two boundary coordinates. -/
abbrev constraintShape (σ : Shape) (cl cr : σ.C) : Shape where
  S := Option σ.S
  C := σ.C
  L := Unit
  R := Empty
  deg
    | none, b => pinDeg cl cr b
    | some a, b => σ.deg a b
  left _ := Sum.inl none
  right x := x.elim

theorem leftLabel_eq_iff_of_coordinate (σ : Shape) [Nonempty σ.L] {cl : σ.C}
    (hl : ∀ x, σ.left x = Sum.inr cl) (s : σ.S → Fin m) (c : σ.C → Fin d) (a : Fin d) :
    σ.leftLabel s c = (fun _ => Sum.inr a) ↔ c cl = a := by
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty σ.L›
    have hx := congrFun h x
    simp only [leftLabel, vertexLabel, Function.comp_apply, hl, Sum.map_inr] at hx
    exact Sum.inr.inj hx
  · intro h
    funext x
    simp [leftLabel, vertexLabel, hl, h]

theorem rightLabel_eq_iff_of_coordinate (σ : Shape) [Nonempty σ.R] {cr : σ.C}
    (hr : ∀ x, σ.right x = Sum.inr cr) (s : σ.S → Fin m) (c : σ.C → Fin d) (b : Fin d) :
    σ.rightLabel s c = (fun _ => Sum.inr b) ↔ c cr = b := by
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty σ.R›
    have hx := congrFun h x
    simp only [rightLabel, vertexLabel, Function.comp_apply, hr, Sum.map_inr] at hx
    exact Sum.inr.inj hx
  · intro h
    funext x
    simp [rightLabel, vertexLabel, hr, h]

/-- The all-labelings matrix of a shape with coordinate boundaries `cl` and `cr`, as a `d × d`
matrix. -/
noncomputable def coordinateMatrix (σ : Shape) (v : Fin m → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => σ.allMatrix v (fun _ => Sum.inr a) (fun _ => Sum.inr b)

/-- The all-labelings matrix of a coordinate-boundary shape, summed over its labelings. -/
theorem coordinateMatrix_apply (σ : Shape) [Nonempty σ.L] [Nonempty σ.R] {cl cr : σ.C}
    (hl : ∀ x, σ.left x = Sum.inr cl) (hr : ∀ x, σ.right x = Sum.inr cr)
    (v : Fin m → Fin d → ℝ) (a b : Fin d) :
    σ.coordinateMatrix v a b = ∑ s : σ.S → Fin m, ∑ c : σ.C → Fin d,
      if c cl = a ∧ c cr = b then σ.weight v s c else 0 := by
  simp only [coordinateMatrix, Matrix.of_apply, allMatrix]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ =>
    if_congr (and_congr (leftLabel_eq_iff_of_coordinate σ hl s c a)
      (rightLabel_eq_iff_of_coordinate σ hr s c b)) rfl rfl

/-- **`𝓛` on shapes.** -/
theorem constraintMap_allMatrix (σ : Shape) [Nonempty σ.L] [Nonempty σ.R] {cl cr : σ.C}
    (hl : ∀ x, σ.left x = Sum.inr cl) (hr : ∀ x, σ.right x = Sum.inr cr)
    (v : Fin m → Fin d → ℝ) (i : Fin m) :
    constraintMap v (σ.coordinateMatrix v) i =
      (σ.constraintShape cl cr).allMatrix v (fun _ => Sum.inl i) (fun x => x.elim) := by
  have hL : constraintMap v (σ.coordinateMatrix v) i =
      ∑ s : σ.S → Fin m, ∑ c : σ.C → Fin d, v i (c cl) * v i (c cr) * σ.weight v s c := by
    calc constraintMap v (σ.coordinateMatrix v) i
        = ∑ a, ∑ b, v i a * σ.coordinateMatrix v a b * v i b := by
          simp only [constraintMap, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec,
            Finset.mul_sum, mul_assoc]
      _ = ∑ a, ∑ b, ∑ s : σ.S → Fin m, ∑ c : σ.C → Fin d,
          (if c cl = a ∧ c cr = b then v i a * σ.weight v s c * v i b else 0) := by
          simp only [coordinateMatrix_apply σ hl hr, Finset.mul_sum, Finset.sum_mul, mul_ite,
            ite_mul, mul_zero, zero_mul]
      _ = ∑ s : σ.S → Fin m, ∑ c : σ.C → Fin d, ∑ a, ∑ b,
          (if c cl = a ∧ c cr = b then v i a * σ.weight v s c * v i b else 0) := sum_swap4 _
      _ = _ := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single (c cl) (fun a _ ha => Finset.sum_eq_zero fun b _ => by
            rw [if_neg (fun h => ha h.1.symm)]) (by simp)]
          rw [Finset.sum_eq_single (c cr) (fun b _ hb => by rw [if_neg (fun h => hb h.2.symm)])
            (by simp)]
          rw [if_pos ⟨rfl, rfl⟩]
          ring
  have hR : (σ.constraintShape cl cr).allMatrix v (fun _ => Sum.inl i) (fun x => x.elim) =
      ∑ s : σ.S → Fin m, ∑ c : σ.C → Fin d, v i (c cl) * v i (c cr) * σ.weight v s c := by
    unfold allMatrix
    rw [sum_option_fun]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun c _ => ?_
      rw [if_pos ⟨funext fun _ => rfl, funext fun x => x.elim⟩]
      show (∏ A : Option σ.S, ∏ b, edgeProduct d ((σ.constraintShape cl cr).deg A b)
        (v (A.elim i s') (c b))) = _
      rw [Fintype.prod_option]
      show (∏ b, edgeProduct d (pinDeg cl cr b) (v i (c b))) * σ.weight v s' c = _
      rw [prod_pinDeg]
    · intro t _ ht
      refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun c _ => if_neg ?_
      intro h
      exact ht (Sum.inl.inj (congrFun h.1 ()))
    · simp
  rw [hL, hR]

/-! ## The lift -/

/-- `𝓛*` on shapes: two new coordinate vertices, the row and the column, joined to the sample
boundary vertex `si`. -/
abbrev liftShape (ρ : Shape) (si : ρ.S) : Shape where
  S := ρ.S
  C := Fin 2 ⊕ ρ.C
  L := Unit
  R := Unit
  deg
    | s, Sum.inl _ => if s = si then {1} else 0
    | s, Sum.inr b => ρ.deg s b
  left _ := Sum.inr (Sum.inl 0)
  right _ := Sum.inr (Sum.inl 1)

/-- The all-labelings vector of a shape at its sample vertex `si`: entry `i` sums the weights of the
labelings that put `si` at `i`. -/
noncomputable def sampleVector (ρ : Shape) (si : ρ.S) (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  fun i => ∑ s : ρ.S → Fin m, ∑ c : ρ.C → Fin d, if s si = i then ρ.weight v s c else 0

/-- A sum over labelings of `Fin 2 ⊕ C` splits into the two new labels and a labeling of `C`. -/
theorem sum_sum_fun {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
    (G : (Fin 2 ⊕ C → Fin n) → ℝ) :
    (∑ c, G c) = ∑ c0 : Fin 2 → Fin n, ∑ c' : C → Fin n, G (Sum.elim c0 c') := by
  rw [← Fintype.sum_prod_type' (f := fun c0 c' => G (Sum.elim c0 c'))]
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ (fun c => by
    congr 1
    funext x
    cases x <;> rfl)

/-- **`𝓛*` on shapes.** -/
theorem liftMap_sampleVector (ρ : Shape) (si : ρ.S) (v : Fin m → Fin d → ℝ) (a b : Fin d) :
    liftMap v (ρ.sampleVector si v) a b =
      (ρ.liftShape si).allMatrix v (fun _ => Sum.inr a) (fun _ => Sum.inr b) := by
  have hL : liftMap v (ρ.sampleVector si v) a b =
      ∑ s : ρ.S → Fin m, ∑ c : ρ.C → Fin d, v (s si) a * v (s si) b * ρ.weight v s c := by
    simp only [liftMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, sampleVector, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (s si) (fun i _ hi => by rw [if_neg (Ne.symm hi), zero_mul])
      (by simp), if_pos rfl]
    ring
  rw [hL]
  unfold allMatrix
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_sum_fun]
  rw [Finset.sum_eq_single ![a, b]]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [if_pos ⟨funext fun _ => rfl, funext fun _ => rfl⟩]
    show _ = ∏ x : ρ.S, ∏ y : Fin 2 ⊕ ρ.C, edgeProduct d ((ρ.liftShape si).deg x y)
      (v (s x) (Sum.elim ![a, b] c y))
    simp only [Fintype.prod_sum_type, Finset.prod_mul_distrib]
    have h1 : (∏ x : ρ.S, ∏ k : Fin 2, edgeProduct d (if x = si then {1} else 0)
        (v (s x) (![a, b] k))) = v (s si) a * v (s si) b := by
      rw [Finset.prod_eq_single si (fun x _ hx => by simp [hx]) (by simp)]
      simp [Fin.prod_univ_two]
    change _ = (∏ x : ρ.S, ∏ k : Fin 2, edgeProduct d (if x = si then {1} else 0)
        (v (s x) (![a, b] k))) * ρ.weight v s c
    rw [h1]
  · intro c0 _ hc0
    refine Finset.sum_eq_zero fun c _ => if_neg ?_
    intro h
    apply hc0
    have h0 := Sum.inr.inj (congrFun h.1 ())
    have h1 := Sum.inr.inj (congrFun h.2 ())
    funext k
    fin_cases k
    · exact h0
    · exact h1
  · simp

/-! ## The off-diagonal Gram matrix -/

/-- All labelings on samples, injective labelings on coordinates. -/
noncomputable def sampleAllMatrix (τ : Shape) (v : Fin m → Fin d → ℝ) :
    Matrix (τ.L → Label m d) (τ.R → Label m d) ℝ :=
  fun r q => ∑ s : τ.S → Fin m, ∑ c : τ.C ↪ Fin d,
    if τ.leftLabel s c = r ∧ τ.rightLabel s c = q then τ.weight v s c else 0

/-- Injective pairs are ordered pairs of distinct labels. -/
theorem sum_embedding_fin_two {α : Type*} [Fintype α] [DecidableEq α] (F : α → α → ℝ) :
    (∑ c : Fin 2 ↪ α, F (c 0) (c 1)) = ∑ a, ∑ b, if a = b then 0 else F a b := by
  let e : (Fin 2 ↪ α) ≃ {p : α × α // p.1 ≠ p.2} :=
    { toFun := fun c => ⟨(c 0, c 1), fun h => absurd (c.injective h) (by decide)⟩
      invFun := fun p => ⟨![p.1.1, p.1.2], by
        intro x y h
        fin_cases x <;> fin_cases y <;> simp_all [eq_comm] <;>
          first | exact p.2 h | exact p.2 h.symm⟩
      left_inv := fun c => by
        apply Function.Embedding.ext
        intro x
        fin_cases x <;> rfl
      right_inv := fun p => rfl }
  refine (Fintype.sum_equiv e _ (fun p => F p.1.1 p.1.2) (fun c => rfl)).trans ?_
  rw [sum_subtype_dite (fun p : α × α => p.1 ≠ p.2) (fun p => F p.1.1 p.1.2)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a = b
  · simp [h]
  · simp [h]

end Shape

/-- **The off-diagonal Gram matrix is a graph matrix.** -/
theorem offdiagGram_eq {m d : ℕ} (v : Fin m → Fin d → ℝ) (i j : Fin m) :
    CompressedLiftGram.offdiagGram v i j =
      gramShape.sampleAllMatrix v (fun _ => Sum.inl i) (fun _ => Sum.inl j) := by
  rw [CompressedLiftGram.offdiagGram_apply]
  unfold Shape.sampleAllMatrix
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
  refine Eq.trans ?_ (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ =>
    (if_congr (hcond s c) rfl rfl).symm)
  rw [Finset.sum_eq_single ![i, j] (fun s _ hs => Finset.sum_eq_zero fun c _ => if_neg hs)
    (by simp)]
  simp only [if_true]
  rw [show (∑ c : Fin 2 ↪ Fin d, gramShape.weight v ![i, j] c) =
      ∑ c : Fin 2 ↪ Fin d, (fun x y : Fin d => v i x * v i y * (v j x * v j y)) (c 0) (c 1) from
    Finset.sum_congr rfl fun c _ => by
      simp only [Shape.weight, gramShape, edgeProduct_singleton, hermite, sampleHermite_one,
        Polynomial.eval_X, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]]
  rw [Shape.sum_embedding_fin_two (fun x y : Fin d => v i x * v i y * (v j x * v j y))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rfl
  · ring

end EllipsoidFitting.GraphMatrix
