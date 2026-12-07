import refactor.graph_matrices.partition

/-!
# Bookkeeping for shapes

Simp lemmas for the projections of the shape constructions, and the identities that let sums over
quotients be reorganized:

* the projections of `transpose`, `join` and `quotient`, and of the boundary labels;
* `quotientBotIso`: the quotient by the trivial identifications is isomorphic to the shape itself,
  so the injective term appears explicitly in `allMatrix_eq_sum_quotients`;
* `quotientQuotientIso`: a quotient of a quotient is a single quotient;
* `sum_by_class`: a sum of a function that depends only on a class (for instance the isomorphism
  class of a quotient shape) is a sum over classes weighted by their sizes.
-/

open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

namespace Shape

variable (τ : Shape) {m d : ℕ}

/-! ## Simp lemmas -/

@[simp] theorem leftLabel_apply (s : τ.S → Fin m) (c : τ.C → Fin d) (x : τ.L) :
    τ.leftLabel s c x = Sum.map s c (τ.left x) := rfl

@[simp] theorem rightLabel_apply (s : τ.S → Fin m) (c : τ.C → Fin d) (x : τ.R) :
    τ.rightLabel s c x = Sum.map s c (τ.right x) := rfl

@[simp] theorem transpose_deg (a : τ.S) (b : τ.C) : τ.transpose.deg a b = τ.deg a b := rfl
@[simp] theorem transpose_left (x : τ.R) : τ.transpose.left x = τ.right x := rfl
@[simp] theorem transpose_right (x : τ.L) : τ.transpose.right x = τ.left x := rfl

@[simp] theorem join_deg_inl_inl (α β : Shape) (a : α.S) (b : α.C) :
    (join α β).deg (Sum.inl a) (Sum.inl b) = α.deg a b := rfl
@[simp] theorem join_deg_inr_inr (α β : Shape) (a : β.S) (b : β.C) :
    (join α β).deg (Sum.inr a) (Sum.inr b) = β.deg a b := rfl
@[simp] theorem join_deg_inl_inr (α β : Shape) (a : α.S) (b : β.C) :
    (join α β).deg (Sum.inl a) (Sum.inr b) = 0 := rfl
@[simp] theorem join_deg_inr_inl (α β : Shape) (a : β.S) (b : α.C) :
    (join α β).deg (Sum.inr a) (Sum.inl b) = 0 := rfl
@[simp] theorem join_left (α β : Shape) (x : α.L) :
    (join α β).left x = Sum.map Sum.inl Sum.inl (α.left x) := rfl
@[simp] theorem join_right (α β : Shape) (x : β.R) :
    (join α β).right x = Sum.map Sum.inr Sum.inr (β.right x) := rfl

@[simp] theorem quotient_left (πS : Setoid τ.S) (πC : Setoid τ.C) (x : τ.L) :
    (τ.quotient πS πC).left x = Sum.map (Quotient.mk πS) (Quotient.mk πC) (τ.left x) := rfl
@[simp] theorem quotient_right (πS : Setoid τ.S) (πC : Setoid τ.C) (x : τ.R) :
    (τ.quotient πS πC).right x = Sum.map (Quotient.mk πS) (Quotient.mk πC) (τ.right x) := rfl

/-- The degrees of a quotient at two representatives: the sum over the two classes. -/
theorem quotient_deg_mk (πS : Setoid τ.S) (πC : Setoid τ.C) (a : τ.S) (b : τ.C) :
    letI : DecidableEq (Quotient πS) := Classical.decEq _
    letI : DecidableEq (Quotient πC) := Classical.decEq _
    (τ.quotient πS πC).deg (Quotient.mk πS a) (Quotient.mk πC b) =
      ∑ a' ∈ Finset.univ.filter (fun a' => Quotient.mk πS a' = Quotient.mk πS a),
        ∑ b' ∈ Finset.univ.filter (fun b' => Quotient.mk πC b' = Quotient.mk πC b), τ.deg a' b' := rfl

/-! ## The trivial quotient -/

/-- The quotient map by the trivial identification is a bijection. -/
noncomputable def botEquiv (α : Type*) : α ≃ Quotient (⊥ : Setoid α) :=
  Equiv.ofBijective (Quotient.mk ⊥)
    ⟨fun a b h => Quotient.exact h, Quotient.mk_surjective⟩

theorem filter_bot_eq {α : Type*} [Fintype α] [DecidableEq (Quotient (⊥ : Setoid α))] (a : α) :
    Finset.univ.filter (fun a' => Quotient.mk (⊥ : Setoid α) a' = Quotient.mk ⊥ a) = {a} := by
  ext a'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => Quotient.exact h, fun h => h ▸ rfl⟩

/-- **The trivial quotient is the shape itself.** -/
noncomputable def quotientBotIso : Iso τ (τ.quotient ⊥ ⊥) where
  eS := botEquiv τ.S
  eC := botEquiv τ.C
  eL := Equiv.refl _
  eR := Equiv.refl _
  deg a b := by
    letI : DecidableEq (Quotient (⊥ : Setoid τ.S)) := Classical.decEq _
    letI : DecidableEq (Quotient (⊥ : Setoid τ.C)) := Classical.decEq _
    change (τ.quotient ⊥ ⊥).deg (Quotient.mk ⊥ a) (Quotient.mk ⊥ b) = _
    rw [quotient_deg_mk, filter_bot_eq, filter_bot_eq, Finset.sum_singleton, Finset.sum_singleton]
  left x := rfl
  right x := rfl

/-! ## Quotients of quotients -/

/-- The identification of the original vertices induced by an identification of classes. -/
def liftSetoid {α : Type*} (π : Setoid α) (ρ : Setoid (Quotient π)) : Setoid α :=
  ρ.comap (Quotient.mk π)

/-- Classes of classes are classes of the induced identification. -/
noncomputable def quotientQuotientEquiv {α : Type*} (π : Setoid α) (ρ : Setoid (Quotient π)) :
    Quotient (liftSetoid π ρ) ≃ Quotient ρ :=
  Equiv.ofBijective
    (Quotient.lift (fun a => Quotient.mk ρ (Quotient.mk π a)) (fun _ _ h => Quotient.sound h))
    ⟨by
      intro x y h
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact @Quotient.sound _ (liftSetoid π ρ) _ _ (@Quotient.exact _ ρ _ _ h),
     by
      intro z
      induction z using Quotient.inductionOn with
      | h A =>
        induction A using Quotient.inductionOn with
        | h a => exact ⟨Quotient.mk _ a, rfl⟩⟩

@[simp] theorem quotientQuotientEquiv_mk {α : Type*} (π : Setoid α) (ρ : Setoid (Quotient π))
    (a : α) : quotientQuotientEquiv π ρ (Quotient.mk _ a) = Quotient.mk ρ (Quotient.mk π a) := rfl

private theorem sum_fiber_fiber {α : Type*} [Fintype α] (π : Setoid α) (ρ : Setoid (Quotient π))
    [Fintype (Quotient π)] [DecidableEq (Quotient π)] [DecidableEq (Quotient ρ)]
    [DecidableEq (Quotient (liftSetoid π ρ))] (f : α → Multiset ℕ) (a : α) :
    (∑ A ∈ Finset.univ.filter (fun A => Quotient.mk ρ A = Quotient.mk ρ (Quotient.mk π a)),
      ∑ a' ∈ Finset.univ.filter (fun a' => Quotient.mk π a' = A), f a') =
    ∑ a' ∈ Finset.univ.filter
      (fun a' => Quotient.mk (liftSetoid π ρ) a' = Quotient.mk (liftSetoid π ρ) a), f a' := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk π)
    (s := Finset.univ.filter (fun a' =>
      Quotient.mk (liftSetoid π ρ) a' = Quotient.mk (liftSetoid π ρ) a))
    (t := Finset.univ.filter (fun A => Quotient.mk ρ A = Quotient.mk ρ (Quotient.mk π a)))
    (fun a' ha' => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      @Quotient.sound _ ρ _ _ (@Quotient.exact _ (liftSetoid π ρ) _ _ (Finset.mem_filter.mp ha').2)⟩)]
  apply Finset.sum_congr rfl
  intro A hA
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨?_, h⟩
    have hA' := (Finset.mem_filter.mp hA).2
    rw [← h] at hA'
    exact @Quotient.sound _ (liftSetoid π ρ) _ _ (@Quotient.exact _ ρ _ _ hA')
  · exact fun h => h.2

/-- **A quotient of a quotient is a single quotient.** -/
noncomputable def quotientQuotientIso (πS : Setoid τ.S) (πC : Setoid τ.C)
    (ρS : Setoid (Quotient πS)) (ρC : Setoid (Quotient πC)) :
    Iso (τ.quotient (liftSetoid πS ρS) (liftSetoid πC ρC))
      ((τ.quotient πS πC).quotient ρS ρC) where
  eS := quotientQuotientEquiv πS ρS
  eC := quotientQuotientEquiv πC ρC
  eL := Equiv.refl _
  eR := Equiv.refl _
  deg A B := by
    let _ : Fintype (Quotient πS) := Fintype.ofFinite _
    let _ : Fintype (Quotient πC) := Fintype.ofFinite _
    letI : DecidableEq (Quotient πS) := Classical.decEq _
    letI : DecidableEq (Quotient πC) := Classical.decEq _
    letI : DecidableEq (Quotient ρS) := Classical.decEq _
    letI : DecidableEq (Quotient ρC) := Classical.decEq _
    letI : DecidableEq (Quotient (liftSetoid πS ρS)) := Classical.decEq _
    letI : DecidableEq (Quotient (liftSetoid πC ρC)) := Classical.decEq _
    induction A using Quotient.inductionOn with
    | h a =>
    induction B using Quotient.inductionOn with
    | h b =>
    show (∑ A ∈ Finset.univ.filter (fun A : Quotient πS =>
        Quotient.mk ρS A = Quotient.mk ρS (Quotient.mk πS a)),
      ∑ B ∈ Finset.univ.filter (fun B : Quotient πC =>
        Quotient.mk ρC B = Quotient.mk ρC (Quotient.mk πC b)),
      ∑ a' ∈ Finset.univ.filter (fun a' => Quotient.mk πS a' = A),
        ∑ b' ∈ Finset.univ.filter (fun b' => Quotient.mk πC b' = B), τ.deg a' b') =
      ∑ a' ∈ Finset.univ.filter (fun a' =>
          Quotient.mk (liftSetoid πS ρS) a' = Quotient.mk (liftSetoid πS ρS) a),
        ∑ b' ∈ Finset.univ.filter (fun b' =>
          Quotient.mk (liftSetoid πC ρC) b' = Quotient.mk (liftSetoid πC ρC) b), τ.deg a' b'
    have inner : ∀ A : Quotient πS,
        (∑ B ∈ Finset.univ.filter (fun B => Quotient.mk ρC B = Quotient.mk ρC (Quotient.mk πC b)),
          ∑ a' ∈ Finset.univ.filter (fun a' => Quotient.mk πS a' = A),
            ∑ b' ∈ Finset.univ.filter (fun b' => Quotient.mk πC b' = B), τ.deg a' b') =
        ∑ a' ∈ Finset.univ.filter (fun a' => Quotient.mk πS a' = A),
          ∑ b' ∈ Finset.univ.filter (fun b' =>
            Quotient.mk (liftSetoid πC ρC) b' = Quotient.mk (liftSetoid πC ρC) b), τ.deg a' b' := by
      intro A
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a' _ => sum_fiber_fiber πC ρC (fun b' => τ.deg a' b') b
    rw [Finset.sum_congr rfl fun A _ => inner A]
    exact sum_fiber_fiber πS ρS (fun a' => ∑ b' ∈ Finset.univ.filter (fun b' =>
      Quotient.mk (liftSetoid πC ρC) b' = Quotient.mk (liftSetoid πC ρC) b), τ.deg a' b') a
  left x := by
    show Sum.map (Quotient.mk ρS) (Quotient.mk ρC)
        (Sum.map (Quotient.mk πS) (Quotient.mk πC) (τ.left x)) =
      Sum.map (quotientQuotientEquiv πS ρS) (quotientQuotientEquiv πC ρC)
        (Sum.map (Quotient.mk _) (Quotient.mk _) (τ.left x))
    cases τ.left x <;> rfl
  right x := by
    show Sum.map (Quotient.mk ρS) (Quotient.mk ρC)
        (Sum.map (Quotient.mk πS) (Quotient.mk πC) (τ.right x)) =
      Sum.map (quotientQuotientEquiv πS ρS) (quotientQuotientEquiv πC ρC)
        (Sum.map (Quotient.mk _) (Quotient.mk _) (τ.right x))
    cases τ.right x <;> rfl

/-! ## Grouping sums by classes -/

/-- A sum of a function that depends only on a class is a sum over the classes that occur, each
weighted by its number of members. -/
theorem sum_by_class {ι κ : Type*} [Fintype ι] [DecidableEq κ] (cls : ι → κ) (G : κ → ℝ) :
    (∑ i, G (cls i)) = ∑ k ∈ Finset.univ.image cls,
      ((Finset.univ.filter fun i => cls i = k).card : ℝ) * G k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ.image cls)
    (fun i _ => Finset.mem_image_of_mem cls (Finset.mem_univ i))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
    nsmul_eq_mul]

end Shape

end EllipsoidFitting.GraphMatrix
