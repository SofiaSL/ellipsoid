import graph.wick.glue

/-!
# Extension of a setoid by fresh classes

Inserting a clean cell or a loop into a sample adds fresh rows (or circles) `K` to the old ones
`V`, through an equivalence `ρ : V ⊕ K ≃ W`. The generated relation on `W` then consists of the old
classes and new classes formed by the fresh elements, labeled by `κ : K → C`. Each insertion layout
proves three facts:

- the new relation respects `FreshClass.labelBy` (old elements keep their old class, fresh ones get
  their label);
- related old elements stay related;
- fresh elements with the same label are related.

`FreshClass.IsLabeled` records them. From these facts this module derives the quotient
`Quotient t ≃ Quotient s ⊕ C` and the fibers of both kinds of classes, with their cardinalities.
`IsLabeled.chart` transports an extension along charts, which carries the stationary results to the
multi-walk models. `FreshClass.IsExtension` is the case of a single fresh class.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.FreshClass

/-! ## Labeled extensions -/

section Labeled

variable {V W K C : Type*} (s : Setoid V) (t : Setoid W) (ρ : V ⊕ K ≃ W) (κ : K → C)

/-- Old elements keep their old class; fresh elements get their label. -/
def labelBy (w : W) : Quotient s ⊕ C := Sum.map (Quotient.mk s) κ (ρ.symm w)

@[simp] theorem labelBy_old (v : V) : labelBy s ρ κ (ρ (.inl v)) = .inl (Quotient.mk s v) := by
  simp [labelBy]

@[simp] theorem labelBy_fresh (k : K) : labelBy s ρ κ (ρ (.inr k)) = .inr (κ k) := by
  simp [labelBy]

/-- `t` extends `s` by fresh classes, those of the label `κ`. -/
structure IsLabeled : Prop where
  le_label : t ≤ Setoid.ker (labelBy s ρ κ)
  old : ∀ {x y : V}, s.r x y → t.r (ρ (.inl x)) (ρ (.inl y))
  fresh : ∀ i j : K, κ i = κ j → t.r (ρ (.inr i)) (ρ (.inr j))

variable {s t ρ κ} (h : IsLabeled s t ρ κ)
include h

theorem IsLabeled.ker_le : Setoid.ker (labelBy s ρ κ) ≤ t := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := ρ.surjective x
  obtain ⟨y, rfl⟩ := ρ.surjective y
  change labelBy s ρ κ (ρ x) = labelBy s ρ κ (ρ y) at hxy
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      simp only [labelBy_old, Sum.inl.injEq] at hxy
      exact h.old (Quotient.exact hxy)
    | inr j => simp at hxy
  | inr i =>
    cases y with
    | inl y => simp at hxy
    | inr j => exact h.fresh i j (by simpa using hxy)

theorem IsLabeled.rel_iff (x y : W) : t.r x y ↔ labelBy s ρ κ x = labelBy s ρ κ y :=
  ⟨fun hxy => h.le_label hxy, fun hxy => h.ker_le hxy⟩

theorem IsLabeled.old_iff (x y : V) : t.r (ρ (.inl x)) (ρ (.inl y)) ↔ s.r x y := by
  rw [h.rel_iff, labelBy_old, labelBy_old, Sum.inl.injEq, Quotient.eq]

theorem IsLabeled.fresh_iff (i j : K) : t.r (ρ (.inr i)) (ρ (.inr j)) ↔ κ i = κ j := by
  rw [h.rel_iff, labelBy_fresh, labelBy_fresh, Sum.inr.injEq]

theorem IsLabeled.not_old_fresh (v : V) (k : K) : ¬ t.r (ρ (.inl v)) (ρ (.inr k)) := by
  rw [h.rel_iff, labelBy_old, labelBy_fresh]
  simp

/-- The classes of the extension: the old classes and the labels. -/
noncomputable def IsLabeled.quotientEquiv (hκ : Function.Surjective κ) :
    Quotient t ≃ Quotient s ⊕ C :=
  Equiv.ofBijective (Quotient.lift (labelBy s ρ κ) fun _ _ hxy => h.le_label hxy)
    ⟨fun x y => Quotient.inductionOn₂ x y fun x y hxy => Quotient.sound (h.ker_le hxy), by
      rintro (c | c)
      · induction c using Quotient.inductionOn with
        | h v => exact ⟨Quotient.mk _ (ρ (.inl v)), labelBy_old s ρ κ v⟩
      · obtain ⟨k, rfl⟩ := hκ c
        exact ⟨Quotient.mk _ (ρ (.inr k)), labelBy_fresh s ρ κ k⟩⟩

@[simp] theorem IsLabeled.quotientEquiv_old (hκ : Function.Surjective κ) (v : V) :
    h.quotientEquiv hκ (Quotient.mk _ (ρ (.inl v))) = .inl (Quotient.mk _ v) :=
  labelBy_old s ρ κ v

@[simp] theorem IsLabeled.quotientEquiv_fresh (hκ : Function.Surjective κ) (k : K) :
    h.quotientEquiv hκ (Quotient.mk _ (ρ (.inr k))) = .inr (κ k) :=
  labelBy_fresh s ρ κ k

/-- The fiber of an old class is unchanged. -/
noncomputable def IsLabeled.oldFiberEquiv (v : V) :
    {w : V // s.r w v} ≃ {w : W // t.r w (ρ (.inl v))} :=
  Equiv.ofBijective (fun w => ⟨ρ (.inl w.val), h.old w.property⟩)
    ⟨fun x y hxy => Subtype.ext (Sum.inl.inj (ρ.injective (congrArg Subtype.val hxy))), by
      rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := ρ.surjective w
      cases z with
      | inl z => exact ⟨⟨z, (h.old_iff z v).1 hw⟩, rfl⟩
      | inr k => exact absurd (t.symm hw) (h.not_old_fresh v k)⟩

/-- The fiber of a fresh class consists of the fresh elements with the same label. -/
noncomputable def IsLabeled.freshFiberEquiv (k : K) :
    {j : K // κ j = κ k} ≃ {w : W // t.r w (ρ (.inr k))} :=
  Equiv.ofBijective (fun j => ⟨ρ (.inr j.val), h.fresh _ _ j.property⟩)
    ⟨fun x y hxy => Subtype.ext (Sum.inr.inj (ρ.injective (congrArg Subtype.val hxy))), by
      rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := ρ.surjective w
      cases z with
      | inl z => exact absurd hw (h.not_old_fresh z k)
      | inr j => exact ⟨⟨j, (h.fresh_iff j k).1 hw⟩, rfl⟩⟩

theorem IsLabeled.oldFiber_card (v : V) :
    Nat.card {w : W // t.r w (ρ (.inl v))} = Nat.card {w : V // s.r w v} :=
  Nat.card_congr (h.oldFiberEquiv v).symm

theorem IsLabeled.freshFiber_card (k : K) :
    Nat.card {w : W // t.r w (ρ (.inr k))} = Nat.card {j : K // κ j = κ k} :=
  Nat.card_congr (h.freshFiberEquiv k).symm

omit h in
/-- A labeled extension is determined by how the fresh and old elements relate. -/
theorem IsLabeled.of_rel (hold : ∀ x y, t.r (ρ (.inl x)) (ρ (.inl y)) ↔ s.r x y)
    (hnot : ∀ v k, ¬ t.r (ρ (.inl v)) (ρ (.inr k)))
    (hfresh : ∀ i j, t.r (ρ (.inr i)) (ρ (.inr j)) ↔ κ i = κ j) : IsLabeled s t ρ κ := by
  refine ⟨fun x y hxy => ?_, fun hxy => (hold _ _).2 hxy, fun i j hij => (hfresh i j).2 hij⟩
  obtain ⟨x, rfl⟩ := ρ.surjective x
  obtain ⟨y, rfl⟩ := ρ.surjective y
  change labelBy s ρ κ (ρ x) = labelBy s ρ κ (ρ y)
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rw [labelBy_old, labelBy_old]; exact congrArg Sum.inl (Quotient.sound ((hold x y).1 hxy))
    | inr k => exact absurd hxy (hnot x k)
  | inr i =>
    cases y with
    | inl y => exact absurd (t.symm hxy) (hnot y i)
    | inr j => rw [labelBy_fresh, labelBy_fresh, (hfresh i j).1 hxy]

/-- Extensions transport along charts of the old and the new elements. -/
theorem IsLabeled.chart {V' W' : Type*} {s' : Setoid V'} {t' : Setoid W'} (eV : V ≃ V')
    (eW : W ≃ W') (hs : ∀ x y, s.r x y ↔ s'.r (eV x) (eV y))
    (ht : ∀ x y, t.r x y ↔ t'.r (eW x) (eW y)) :
    IsLabeled s' t' ((Equiv.sumCongr eV.symm (Equiv.refl K)).trans (ρ.trans eW)) κ := by
  refine .of_rel (fun x y => ?_) (fun v k => ?_) (fun i j => ?_)
  · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
    rw [← ht, h.old_iff, hs, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
    rw [← ht]
    exact h.not_old_fresh _ k
  · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
    rw [← ht]
    exact h.fresh_iff i j

end Labeled

/-! ## A single fresh class -/

section Single

variable {V W K : Type*} (s : Setoid V) (t : Setoid W) (ρ : V ⊕ K ≃ W)

/-- Old elements keep their old class; all fresh elements share the one new class. -/
def label (w : W) : Quotient s ⊕ Fin 1 := labelBy s ρ (fun _ : K => (0 : Fin 1)) w

@[simp] theorem label_old (v : V) : label s ρ (ρ (.inl v)) = .inl (Quotient.mk s v) :=
  labelBy_old ..

@[simp] theorem label_fresh (k : K) : label s ρ (ρ (.inr k)) = .inr 0 :=
  labelBy_fresh ..

/-- `t` extends `s` by one class consisting of the fresh elements. -/
structure IsExtension : Prop where
  le_label : t ≤ Setoid.ker (label s ρ)
  old : ∀ {x y : V}, s.r x y → t.r (ρ (.inl x)) (ρ (.inl y))
  fresh : ∀ i j : K, t.r (ρ (.inr i)) (ρ (.inr j))

variable {s t ρ} (h : IsExtension s t ρ)
include h

theorem IsExtension.toLabeled : IsLabeled s t ρ (fun _ : K => (0 : Fin 1)) :=
  ⟨h.le_label, h.old, fun i j _ => h.fresh i j⟩

theorem IsExtension.old_iff (x y : V) : t.r (ρ (.inl x)) (ρ (.inl y)) ↔ s.r x y :=
  h.toLabeled.old_iff x y

theorem IsExtension.not_old_fresh (v : V) (k : K) : ¬ t.r (ρ (.inl v)) (ρ (.inr k)) :=
  h.toLabeled.not_old_fresh v k

/-- The classes of the extension: the old classes and the fresh class. -/
noncomputable def IsExtension.quotientEquiv [Nonempty K] : Quotient t ≃ Quotient s ⊕ Fin 1 :=
  h.toLabeled.quotientEquiv fun _ => ⟨Classical.arbitrary K, Subsingleton.elim _ _⟩

@[simp] theorem IsExtension.quotientEquiv_old [Nonempty K] (v : V) :
    h.quotientEquiv (Quotient.mk _ (ρ (.inl v))) = .inl (Quotient.mk _ v) :=
  label_old s ρ v

@[simp] theorem IsExtension.quotientEquiv_fresh [Nonempty K] (k : K) :
    h.quotientEquiv (Quotient.mk _ (ρ (.inr k))) = .inr 0 :=
  label_fresh s ρ k

/-- The fiber of an old class is unchanged. -/
noncomputable def IsExtension.oldFiberEquiv (v : V) :
    {w : V // s.r w v} ≃ {w : W // t.r w (ρ (.inl v))} :=
  h.toLabeled.oldFiberEquiv v

theorem IsExtension.oldFiber_card (v : V) :
    Nat.card {w : W // t.r w (ρ (.inl v))} = Nat.card {w : V // s.r w v} :=
  h.toLabeled.oldFiber_card v

theorem IsExtension.freshFiber_card (k : K) :
    Nat.card {w : W // t.r w (ρ (.inr k))} = Nat.card K :=
  (h.toLabeled.freshFiber_card k).trans (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl))

/-- Extensions transport along charts of the old and the new elements. -/
theorem IsExtension.chart {V' W' : Type*} {s' : Setoid V'} {t' : Setoid W'} (eV : V ≃ V')
    (eW : W ≃ W') (hs : ∀ x y, s.r x y ↔ s'.r (eV x) (eV y))
    (ht : ∀ x y, t.r x y ↔ t'.r (eW x) (eW y)) :
    IsExtension s' t' ((Equiv.sumCongr eV.symm (Equiv.refl K)).trans (ρ.trans eW)) :=
  have h' := h.toLabeled.chart eV eW hs ht
  ⟨h'.le_label, h'.old, fun i j => h'.fresh i j rfl⟩

end Single

/-! ## Collapsing onto the old elements -/

section Collapse

variable {V W : Type*} {s : Setoid V} {t : Setoid W} {κ : W → V} {σ : V → W}

/-- When new elements collapse onto old ones through `κ`, with section `σ`, the classes are the old
classes: `t` respects the collapse, old related elements stay related, and every element is related
to the section of its collapse. -/
def collapseEquiv (hκσ : ∀ v, κ (σ v) = v) (hle : t ≤ Setoid.ker fun w => Quotient.mk s (κ w))
    (hold : s ≤ Setoid.comap σ t) (hsec : ∀ w, t.r (σ (κ w)) w) : Quotient t ≃ Quotient s where
  toFun := Quotient.lift (fun w => Quotient.mk s (κ w)) fun _ _ h => hle h
  invFun := Quotient.lift (fun v => Quotient.mk t (σ v)) fun _ _ h => Quotient.sound (hold h)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h w => exact Quotient.sound (hsec w)
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h v => exact congrArg (Quotient.mk s) (hκσ v)

end Collapse

/-- "Every class has at least two elements" transports along a chart. -/
theorem nonsingleton_iff_of_chart {V V' : Type*} {s : Setoid V} {s' : Setoid V'} (e : V ≃ V')
    (hs : ∀ x y, s.r x y ↔ s'.r (e x) (e y)) :
    (∀ v, ∃ w, w ≠ v ∧ s.r w v) ↔ (∀ v, ∃ w, w ≠ v ∧ s'.r w v) := by
  constructor
  · intro H v
    obtain ⟨w, hw, hr⟩ := H (e.symm v)
    refine ⟨e w, fun he => hw (by simpa using congrArg e.symm he), ?_⟩
    simpa using (hs _ _).1 hr
  · intro H v
    obtain ⟨w, hw, hr⟩ := H (e v)
    refine ⟨e.symm w, fun he => hw (by simpa using congrArg e he), ?_⟩
    exact (hs _ _).2 (by simpa using hr)

end EllipsoidFitting.Graph.FreshClass
