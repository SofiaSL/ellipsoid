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

/-! ## Labeled extensions from gluing

Gluing a fresh pairing `Q` into an old pairing `P` along a slot chart `S` gives a pairing `P'`
(`hold`, `hnew`). When the old, fresh and glued relations are generated by the mates of `P`, `Q`
and `P'` through circle maps compatible with the circle chart `ρ` (`hcA`, `hcB`), plus a retained
relation on old circles, the glued relation is the labeled extension of the old one. The labels
`κ` must be constant on fresh mates and identify only related fresh circles. -/

section Glue

/-- A relation on the old summand `C` of `C ⊕ X` only. -/
def retainedRel {C X : Type*} (U : Setoid C) : C ⊕ X → C ⊕ X → Prop
  | .inl a, .inl b => U a b
  | _, _ => False

variable {V W K C A B A' : Type*} {s : Setoid V} {t : Setoid W} {q : Setoid K} {ρ : V ⊕ K ≃ W}
  {κ : K → C} (S : A ⊕ B ≃ A') {P : A → A} {Q : B → B} {P' : A' → A'}
  {cA : A → V} {cB : B → K} {c' : A' → W} {R : V → V → Prop} {R' : W → W → Prop}

theorem IsLabeled.of_glue
    (hold : ∀ z, P' (S (.inl z)) = S (.inl (P z))) (hnew : ∀ z, P' (S (.inr z)) = S (.inr (Q z)))
    (hcA : ∀ z, c' (S (.inl z)) = ρ (.inl (cA z))) (hcB : ∀ z, c' (S (.inr z)) = ρ (.inr (cB z)))
    (s_ind : ∀ r : Setoid V, (∀ z, r.r (cA (P z)) (cA z)) → (∀ x y, R x y → r.r x y) → s ≤ r)
    (s_mate : ∀ z, s.r (cA (P z)) (cA z)) (s_ret : ∀ x y, R x y → s.r x y)
    (t_ind : ∀ r : Setoid W, (∀ z, r.r (c' (P' z)) (c' z)) → (∀ x y, R' x y → r.r x y) → t ≤ r)
    (t_mate : ∀ z, t.r (c' (P' z)) (c' z)) (t_ret : ∀ x y, R' x y → t.r x y)
    (hR : ∀ x y, R' x y → ∃ a b, R a b ∧ x = ρ (.inl a) ∧ y = ρ (.inl b))
    (hR' : ∀ a b, R a b → R' (ρ (.inl a)) (ρ (.inl b)))
    (q_ind : ∀ r : Setoid K, (∀ z, r.r (cB (Q z)) (cB z)) → q ≤ r)
    (hκ : ∀ z, κ (cB (Q z)) = κ (cB z)) (hfresh : ∀ i j, κ i = κ j → q.r i j) :
    IsLabeled s t ρ κ := by
  refine ⟨t_ind _ (fun z => ?_) (fun x y h => ?_),
    fun hxy => s_ind (Setoid.comap (fun v => ρ (.inl v)) t) (fun z => ?_)
      (fun x y h => t_ret _ _ (hR' x y h)) hxy,
    fun i j hij => q_ind (Setoid.comap (fun k => ρ (.inr k)) t) (fun z => ?_) (hfresh i j hij)⟩
  · obtain ⟨x, rfl⟩ := S.surjective z
    change labelBy s ρ κ (c' (P' (S x))) = labelBy s ρ κ (c' (S x))
    cases x with
    | inl z =>
      rw [hold, hcA, hcA, labelBy_old, labelBy_old]
      exact congrArg Sum.inl (Quotient.sound (s_mate z))
    | inr z => rw [hnew, hcB, hcB, labelBy_fresh, labelBy_fresh, hκ]
  · obtain ⟨a, b, hab, rfl, rfl⟩ := hR x y h
    change labelBy s ρ κ (ρ (.inl a)) = labelBy s ρ κ (ρ (.inl b))
    rw [labelBy_old, labelBy_old]
    exact congrArg Sum.inl (Quotient.sound (s_ret a b hab))
  · change t.r (ρ (.inl (cA (P z)))) (ρ (.inl (cA z)))
    rw [← hcA, ← hcA, ← hold]
    exact t_mate _
  · change t.r (ρ (.inr (cB (Q z)))) (ρ (.inr (cB z)))
    rw [← hcB, ← hcB, ← hnew]
    exact t_mate _

/-- `of_glue` when the circles are `C ⊕ X`, the retained relation lives on `C`, and the circle chart
fixes `C`. -/
theorem IsLabeled.of_glue_retained {X X' L : Type*} {U : Setoid C} {s : Setoid (C ⊕ X)}
    {t : Setoid (C ⊕ X')} {ρ : (C ⊕ X) ⊕ K ≃ C ⊕ X'} {cA : A → C ⊕ X} {c' : A' → C ⊕ X'}
    {κ : K → L} (hρ : ∀ a, ρ (.inl (.inl a)) = .inl a)
    (hold : ∀ z, P' (S (.inl z)) = S (.inl (P z))) (hnew : ∀ z, P' (S (.inr z)) = S (.inr (Q z)))
    (hcA : ∀ z, c' (S (.inl z)) = ρ (.inl (cA z))) (hcB : ∀ z, c' (S (.inr z)) = ρ (.inr (cB z)))
    (s_ind : ∀ r : Setoid (C ⊕ X), (∀ z, r.r (cA (P z)) (cA z)) →
      (∀ x y, retainedRel U x y → r.r x y) → s ≤ r)
    (s_mate : ∀ z, s.r (cA (P z)) (cA z)) (s_ret : ∀ x y, retainedRel U x y → s.r x y)
    (t_ind : ∀ r : Setoid (C ⊕ X'), (∀ z, r.r (c' (P' z)) (c' z)) →
      (∀ x y, retainedRel U x y → r.r x y) → t ≤ r)
    (t_mate : ∀ z, t.r (c' (P' z)) (c' z)) (t_ret : ∀ x y, retainedRel U x y → t.r x y)
    (q_ind : ∀ r : Setoid K, (∀ z, r.r (cB (Q z)) (cB z)) → q ≤ r)
    (hκ : ∀ z, κ (cB (Q z)) = κ (cB z)) (hfresh : ∀ i j, κ i = κ j → q.r i j) :
    IsLabeled s t ρ κ :=
  .of_glue S hold hnew hcA hcB s_ind s_mate s_ret t_ind t_mate t_ret
    (fun x y h => by
      rcases x with a | _ <;> rcases y with b | _
      · exact ⟨.inl a, .inl b, h, (hρ a).symm, (hρ b).symm⟩
      all_goals exact h.elim)
    (fun x y h => by
      rcases x with a | _ <;> rcases y with b | _
      · rw [hρ, hρ]; exact h
      all_goals exact h.elim)
    q_ind hκ hfresh

end Glue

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

section GlueCollapse

/-! Gluing a fresh pairing whose circles collapse onto old ones: the glued relation respects the
collapse `κ` and contains the image of the old relation under its section `σ`. The relations are
generated by mates and a retained relation on the old summand `C`, which `κ` and `σ` fix. -/

variable {C X X' A B A' : Type*} {U : Setoid C} {s : Setoid (C ⊕ X)} {t : Setoid (C ⊕ X')}
  {κ : C ⊕ X' → C ⊕ X} {σ : C ⊕ X → C ⊕ X'} (S : A ⊕ B ≃ A') {P : A → A} {Q : B → B}
  {P' : A' → A'} {cA : A → C ⊕ X} {c' : A' → C ⊕ X'}

theorem collapse_le_of_glue (hκ : ∀ a, κ (.inl a) = .inl a)
    (hold : ∀ z, P' (S (.inl z)) = S (.inl (P z))) (hnew : ∀ z, P' (S (.inr z)) = S (.inr (Q z)))
    (hcA : ∀ z, κ (c' (S (.inl z))) = cA z)
    (hcB : ∀ z, κ (c' (S (.inr (Q z)))) = κ (c' (S (.inr z))))
    (s_mate : ∀ z, s.r (cA (P z)) (cA z)) (s_ret : ∀ x y, retainedRel U x y → s.r x y)
    (t_ind : ∀ r : Setoid (C ⊕ X'), (∀ z, r.r (c' (P' z)) (c' z)) →
      (∀ x y, retainedRel U x y → r.r x y) → t ≤ r) :
    t ≤ Setoid.ker fun w => Quotient.mk s (κ w) := by
  refine t_ind _ (fun z => ?_) (fun x y h => ?_)
  · obtain ⟨x, rfl⟩ := S.surjective z
    change Quotient.mk s (κ (c' (P' (S x)))) = Quotient.mk s (κ (c' (S x)))
    cases x with
    | inl z => rw [hold, hcA, hcA]; exact Quotient.sound (s_mate z)
    | inr z => rw [hnew, hcB]
  · rcases x with a | _ <;> rcases y with b | _
    · change Quotient.mk s (κ (.inl a)) = Quotient.mk s (κ (.inl b))
      rw [hκ, hκ]
      exact Quotient.sound (s_ret (.inl a) (.inl b) h)
    all_goals exact h.elim

theorem collapse_old_of_glue (hσ : ∀ a, σ (.inl a) = .inl a)
    (hold : ∀ z, P' (S (.inl z)) = S (.inl (P z))) (hcA : ∀ z, κ (c' (S (.inl z))) = cA z)
    (hsec : ∀ w, t.r (σ (κ w)) w)
    (s_ind : ∀ r : Setoid (C ⊕ X), (∀ z, r.r (cA (P z)) (cA z)) →
      (∀ x y, retainedRel U x y → r.r x y) → s ≤ r)
    (t_mate : ∀ z, t.r (c' (P' z)) (c' z)) (t_ret : ∀ x y, retainedRel U x y → t.r x y) :
    s ≤ Setoid.comap σ t := by
  have hat (z : A) : t.r (σ (cA z)) (c' (S (.inl z))) := by
    have h := hsec (c' (S (.inl z)))
    rwa [hcA] at h
  refine s_ind _ (fun z => ?_) (fun x y h => ?_)
  · have h := t_mate (S (.inl z))
    rw [hold] at h
    exact t.trans (hat (P z)) (t.trans h (t.symm (hat z)))
  · rcases x with a | _ <;> rcases y with b | _
    · change t.r (σ (.inl a)) (σ (.inl b))
      rw [hσ, hσ]
      exact t_ret _ _ h
    all_goals exact h.elim

end GlueCollapse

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
