import refactor.graph_matrices.examples
import refactor.graph_matrices.bookkeeping

/-!
# Bridges to the shapes built by the proof

* `ofFramed`: a `FramedShape` of `graph/cactus.lean` is a shape, with the same matrix as its
  `toShape` (`ofFramed_matrix`).
* `Shape.wrap`: the cactus `wrap` at the level of shapes: a new sample vertex joined by degree-one
  edges to two new boundary coordinates and to the two old boundary coordinates.
  `wrapIso : Iso (ofFramed τ.wrap) ((ofFramed τ).wrap 0 1)`.
* `Iso.trans`, `Iso.wrap`: isomorphisms compose and are respected by `wrap`; `stemShape`, the
  `l`-fold wrap, and `stemIso : Iso (ofFramed (stem l τ)) (stemShape l (ofFramed τ) 0 1)`.
-/

open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

open EllipsoidFitting.Graph

/-! ## Framed shapes -/

/-- A framed shape as a shape, through its bipartite shape. -/
abbrev ofFramed (τ : FramedShape) : Shape := ofBipartite τ.toShape

theorem ofFramed_matrix (τ : FramedShape) {m d : ℕ} (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    (ofFramed τ).matrix v (fun _ => Sum.inr i) (fun _ => Sum.inr j) = τ.toShape.matrix v i j :=
  ofBipartite_matrix τ.toShape v i j

/-! ## Composition of isomorphisms -/

namespace Shape

/-- The identity isomorphism. -/
def Iso.refl (τ : Shape) : Iso τ τ where
  eS := Equiv.refl _
  eC := Equiv.refl _
  eL := Equiv.refl _
  eR := Equiv.refl _
  deg _ _ := rfl
  left x := by
    show τ.left x = Sum.map id id (τ.left x)
    cases τ.left x <;> rfl
  right x := by
    show τ.right x = Sum.map id id (τ.right x)
    cases τ.right x <;> rfl

/-- Isomorphisms of shapes compose. -/
def Iso.trans {τ σ ρ : Shape} (e : Iso τ σ) (f : Iso σ ρ) : Iso τ ρ where
  eS := e.eS.trans f.eS
  eC := e.eC.trans f.eC
  eL := e.eL.trans f.eL
  eR := e.eR.trans f.eR
  deg a b := (f.deg _ _).trans (e.deg a b)
  left x := by
    simp only [Equiv.trans_apply, f.left, e.left]
    cases τ.left x <;> rfl
  right x := by
    simp only [Equiv.trans_apply, f.right, e.right]
    cases τ.right x <;> rfl

/-! ## Wrapping -/

/-- The degrees of the new sample vertex of a wrap: one on each new outer coordinate, and one on each
old boundary coordinate (two if they coincide). -/
def wrapDeg (σ : Shape) (cl cr : σ.C) : Fin 2 ⊕ σ.C → Multiset ℕ
  | Sum.inl _ => {1}
  | Sum.inr b => (if b = cl then {1} else 0) + (if b = cr then {1} else 0)

/-- **Wrap.** A new sample vertex joined by degree-one edges to two new outer coordinates, which
become the boundary, and to the two old boundary coordinates `cl` and `cr`. -/
def wrap (σ : Shape) (cl cr : σ.C) : Shape where
  S := Option σ.S
  C := Fin 2 ⊕ σ.C
  L := Unit
  R := Unit
  deg
    | none, b => wrapDeg σ cl cr b
    | some a, Sum.inl _ => 0
    | some a, Sum.inr b => σ.deg a b
  left _ := Sum.inr (Sum.inl 0)
  right _ := Sum.inr (Sum.inl 1)

/-- Wrapping respects isomorphisms that match the chosen boundary coordinates. -/
def Iso.wrap {σ σ' : Shape} (e : Iso σ σ') (cl cr : σ.C) :
    Iso (σ.wrap cl cr) (σ'.wrap (e.eC cl) (e.eC cr)) where
  eS := Equiv.optionCongr e.eS
  eC := Equiv.sumCongr (Equiv.refl _) e.eC
  eL := Equiv.refl _
  eR := Equiv.refl _
  deg a b := by
    cases a with
    | none =>
      cases b with
      | inl k => rfl
      | inr b =>
        show (if e.eC b = e.eC cl then {1} else 0) + (if e.eC b = e.eC cr then {1} else 0) =
          (if b = cl then {1} else 0) + (if b = cr then {1} else 0)
        simp only [e.eC.injective.eq_iff]
    | some a =>
      cases b with
      | inl k => rfl
      | inr b => exact e.deg a b
  left _ := rfl
  right _ := rfl

end Shape

/-! ## The cactus wrap -/

/-- The circle equivalence of a wrap: the two new outer circles first, then the old circles. -/
def wrapCircleEquiv (k : ℕ) : Fin (k + 2 + 2) ≃ Fin 2 ⊕ Fin (k + 2) :=
  (finCongr (by omega)).trans finSumFinEquiv.symm

theorem wrapCircleEquiv_symm_inl (k : ℕ) (x : Fin 2) :
    ((wrapCircleEquiv k).symm (Sum.inl x)).val = x.val := by
  simp [wrapCircleEquiv]

theorem wrapCircleEquiv_symm_inr (k : ℕ) (x : Fin (k + 2)) :
    ((wrapCircleEquiv k).symm (Sum.inr x)).val = x.val + 2 := by
  simp [wrapCircleEquiv]

/-- **The cactus wrap is the shape wrap.** -/
noncomputable def wrapIso (τ : FramedShape) :
    Shape.Iso (ofFramed τ.wrap) ((ofFramed τ).wrap ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩) where
  eS := finSuccEquiv τ.squares
  eC := wrapCircleEquiv τ.interior
  eL := Equiv.refl _
  eR := Equiv.refl _
  deg a b := by
    obtain ⟨x, rfl⟩ := (finSuccEquiv τ.squares).symm.surjective a
    obtain ⟨y, rfl⟩ := (wrapCircleEquiv τ.interior).symm.surjective b
    set S := (finSuccEquiv τ.squares).symm x with hSdef
    set C := (wrapCircleEquiv τ.interior).symm y with hCdef
    show ((ofFramed τ).wrap _ _).deg ((finSuccEquiv τ.squares) S) ((wrapCircleEquiv τ.interior) C) =
      (if τ.wrap.edge S C = 0 then (0 : Multiset ℕ) else {τ.wrap.edge S C})
    rw [show (finSuccEquiv τ.squares) S = x from Equiv.apply_symm_apply _ _,
      show (wrapCircleEquiv τ.interior) C = y from Equiv.apply_symm_apply _ _]
    have hw : τ.wrap.edge S C = if S.val = 0 then (if C.val < 4 then 1 else 0)
        else if 2 ≤ C.val then τ.value (S.val - 1) (C.val - 2) else 0 := rfl
    cases x with
    | none =>
      have hS : S.val = 0 := by simp [S]
      cases y with
      | inl k =>
        have hC : C.val = k.val := wrapCircleEquiv_symm_inl τ.interior k
        have hk := k.isLt
        have he : τ.wrap.edge S C = 1 := by rw [hw, if_pos hS, if_pos (by omega)]
        rw [he]
        rfl
      | inr b =>
        have hC : C.val = b.val + 2 := wrapCircleEquiv_symm_inr τ.interior b
        show (if b = ⟨0, by omega⟩ then ({1} : Multiset ℕ) else 0) +
          (if b = ⟨1, by omega⟩ then ({1} : Multiset ℕ) else 0) = _
        by_cases h0 : b.val = 0
        · have hb0 : b = ⟨0, by omega⟩ := Fin.ext h0
          have he : τ.wrap.edge S C = 1 := by rw [hw, if_pos hS, if_pos (by omega)]
          rw [if_pos hb0, if_neg (by rw [hb0]; exact fun h => absurd (congrArg Fin.val h) (by simp)),
            he]
          rfl
        · by_cases h1 : b.val = 1
          · have hb1 : b = ⟨1, by omega⟩ := Fin.ext h1
            have he : τ.wrap.edge S C = 1 := by rw [hw, if_pos hS, if_pos (by omega)]
            rw [if_neg (fun h => h0 (congrArg Fin.val h)), if_pos hb1, he]
            rfl
          · have he : τ.wrap.edge S C = 0 := by rw [hw, if_pos hS, if_neg (by omega)]
            rw [if_neg (fun h => h0 (congrArg Fin.val h)), if_neg (fun h => h1 (congrArg Fin.val h)),
              he]
            rfl
    | some i =>
      have hS : S.val = i.val + 1 := by simp [S]
      cases y with
      | inl k =>
        have hC : C.val = k.val := wrapCircleEquiv_symm_inl τ.interior k
        have hk := k.isLt
        have he : τ.wrap.edge S C = 0 := by rw [hw, if_neg (by omega), if_neg (by omega)]
        rw [he]
        rfl
      | inr b =>
        have hC : C.val = b.val + 2 := wrapCircleEquiv_symm_inr τ.interior b
        have he : τ.wrap.edge S C = τ.edge i b := by
          rw [hw, if_neg (by omega), if_pos (by omega), hS, hC,
            show i.val + 1 - 1 = i.val by omega, show b.val + 2 - 2 = b.val by omega]
          simp [FramedShape.value, i.isLt, b.isLt]
        rw [he]
        rfl
  left _ := rfl
  right _ := rfl

/-! ## Stems -/

/-- The `l`-fold wrap of a shape, starting from the boundary coordinates `cl` and `cr`. -/
def stemShape : ℕ → (σ : Shape) → σ.C → σ.C → Shape
  | 0, σ, _, _ => σ
  | l + 1, σ, cl, cr => stemShape l (σ.wrap cl cr) (Sum.inl 0) (Sum.inl 1)

theorem FramedShape_stem_succ (l : ℕ) (τ : FramedShape) :
    FramedShape.stem (l + 1) τ = FramedShape.stem l τ.wrap := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change FramedShape.wrap (FramedShape.stem (l + 1) τ) = FramedShape.wrap (FramedShape.stem l τ.wrap)
    rw [ih]

/-- Stem shapes respect isomorphisms that match the chosen boundary coordinates. -/
def Shape.Iso.stem : (l : ℕ) → {σ σ' : Shape} → (e : Shape.Iso σ σ') → (cl cr : σ.C) →
    Shape.Iso (stemShape l σ cl cr) (stemShape l σ' (e.eC cl) (e.eC cr))
  | 0, _, _, e, _, _ => e
  | l + 1, _, _, e, cl, cr => Shape.Iso.stem l (e.wrap cl cr) (Sum.inl 0) (Sum.inl 1)

/-- **The cactus stem is the iterated shape wrap.** -/
noncomputable def stemIso : (l : ℕ) → (τ : FramedShape) →
    Shape.Iso (ofFramed (FramedShape.stem l τ)) (stemShape l (ofFramed τ) ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩)
  | 0, τ => Shape.Iso.refl _
  | l + 1, τ => by
    rw [FramedShape_stem_succ]
    exact (stemIso l τ.wrap).trans ((wrapIso τ).stem l ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩)

end EllipsoidFitting.GraphMatrix
