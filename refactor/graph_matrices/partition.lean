import refactor.graph_matrices.shape

/-!
# All labelings versus injective labelings

Every labeling of a finite set is uniquely the partition into its level sets (its kernel) together
with an injective label of each part (`kerFiberEquiv`). Hence a sum over all labelings is a sum over
partitions of sums over injective labels of the parts (`sum_fun_eq_sum_setoid`).

Applied to the two vertex kinds of a shape, this gives the exact, coefficient-free identity

`allMatrix τ = Σ_{πS, πC} matrix (τ.quotient πS πC)`  (`allMatrix_eq_sum_quotients`),

and the same for total values (`allValue_eq_sum_quotients`): the sum over all labelings is the sum,
over all identifications of vertices of the same kind, of the graph matrices of the quotient shapes.
-/

open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

noncomputable instance setoidFintype (α : Type*) [Finite α] : Fintype (Setoid α) := Fintype.ofFinite _

noncomputable instance setoidDecEq (α : Type*) : DecidableEq (Setoid α) := Classical.decEq _

/-- Labelings with a given kernel are exactly the injective labelings of the classes. -/
noncomputable def kerFiberEquiv {α : Type*} {n : ℕ} (π : Setoid α) [Fintype (Quotient π)]
    [DecidableEq (Quotient π)] :
    {f : α → Fin n // Setoid.ker f = π} ≃ (Quotient π ↪ Fin n) where
  toFun f := ⟨Quotient.lift f.1 (fun a b h => by
      have h' : (Setoid.ker f.1).r a b := by rw [f.2]; exact h
      exact h'), by
      intro x y hxy
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      apply Quotient.sound
      have h' : (Setoid.ker f.1).r _ _ := hxy
      rw [f.2] at h'
      exact h'⟩
  invFun g := ⟨g ∘ Quotient.mk π, by
      apply Setoid.ext
      intro a b
      change g (Quotient.mk π a) = g (Quotient.mk π b) ↔ π.r a b
      rw [g.injective.eq_iff, Quotient.eq]⟩
  left_inv f := Subtype.ext rfl
  right_inv g := by
    ext x
    induction x using Quotient.inductionOn
    rfl

/-- **Sums over labelings by kernel.** A sum over all labelings is a sum over partitions of sums over
injective labels of the parts. -/
theorem sum_fun_eq_sum_setoid {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} {M : Type*}
    [AddCommMonoid M] (F : (α → Fin n) → M) :
    (∑ f, F f) = ∑ π : Setoid α,
      letI : Fintype (Quotient π) := Fintype.ofFinite _
      letI : DecidableEq (Quotient π) := Classical.decEq _
      ∑ g : Quotient π ↪ Fin n, F (g ∘ Quotient.mk π) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun f : α → Fin n => Setoid.ker f)]
  apply Finset.sum_congr rfl
  intro π _
  let _ : Fintype (Quotient π) := Fintype.ofFinite _
  let _ : DecidableEq (Quotient π) := Classical.decEq _
  rw [Finset.sum_subtype (Finset.univ.filter fun f : α → Fin n => Setoid.ker f = π)
    (p := fun f => Setoid.ker f = π) (by simp) F]
  exact Fintype.sum_equiv (kerFiberEquiv π) _ _ (fun f => rfl)

namespace Shape

variable (τ : Shape) {m d : ℕ}

theorem leftLabel_quotient (πS : Setoid τ.S) (πC : Setoid τ.C) (s : Quotient πS → Fin m)
    (c : Quotient πC → Fin d) :
    (τ.quotient πS πC).leftLabel s c = τ.leftLabel (s ∘ Quotient.mk πS) (c ∘ Quotient.mk πC) := by
  funext x
  change Sum.map s c (Sum.map (Quotient.mk πS) (Quotient.mk πC) (τ.left x)) = Sum.map _ _ (τ.left x)
  cases τ.left x <;> rfl

theorem rightLabel_quotient (πS : Setoid τ.S) (πC : Setoid τ.C) (s : Quotient πS → Fin m)
    (c : Quotient πC → Fin d) :
    (τ.quotient πS πC).rightLabel s c = τ.rightLabel (s ∘ Quotient.mk πS) (c ∘ Quotient.mk πC) := by
  funext x
  change Sum.map s c (Sum.map (Quotient.mk πS) (Quotient.mk πC) (τ.right x)) = Sum.map _ _ (τ.right x)
  cases τ.right x <;> rfl

/-- The matrix of a quotient shape, written over the original vertices. -/
theorem matrix_quotient_apply (πS : Setoid τ.S) (πC : Setoid τ.C) (v : Fin m → Fin d → ℝ)
    (r : τ.L → Label m d) (q : τ.R → Label m d) :
    (τ.quotient πS πC).matrix v r q =
      letI : Fintype (Quotient πS) := Fintype.ofFinite _
      letI : DecidableEq (Quotient πS) := Classical.decEq _
      letI : Fintype (Quotient πC) := Fintype.ofFinite _
      letI : DecidableEq (Quotient πC) := Classical.decEq _
      ∑ s : Quotient πS ↪ Fin m, ∑ c : Quotient πC ↪ Fin d,
        if τ.leftLabel (s ∘ Quotient.mk πS) (c ∘ Quotient.mk πC) = r ∧
            τ.rightLabel (s ∘ Quotient.mk πS) (c ∘ Quotient.mk πC) = q then
          τ.weight v (s ∘ Quotient.mk πS) (c ∘ Quotient.mk πC) else 0 := by
  unfold matrix
  apply Fintype.sum_equiv (Equiv.refl _)
  intro s
  apply Fintype.sum_equiv (Equiv.refl _)
  intro c
  simp only [Equiv.refl_apply]
  have hl := leftLabel_quotient τ πS πC s c
  have hr := rightLabel_quotient τ πS πC s c
  have hw := weight_quotient τ πS πC v s c
  by_cases h : τ.leftLabel (s ∘ Quotient.mk πS) (c ∘ Quotient.mk πC) = r ∧
      τ.rightLabel (s ∘ Quotient.mk πS) (c ∘ Quotient.mk πC) = q
  · rw [if_pos ⟨hl.trans h.1, hr.trans h.2⟩, hw]
    exact (if_pos h).symm
  · rw [if_neg (fun h' => h ⟨hl.symm.trans h'.1, hr.symm.trans h'.2⟩)]
    exact (if_neg h).symm

/-- **All labelings are sums of injective ones.** The sum over all labelings of a shape is the sum,
over all identifications of vertices of the same kind, of the graph matrices of the quotient
shapes. Every coefficient is one. -/
theorem allMatrix_eq_sum_quotients (v : Fin m → Fin d → ℝ) (r : τ.L → Label m d)
    (q : τ.R → Label m d) :
    τ.allMatrix v r q = ∑ π : Setoid τ.S × Setoid τ.C, (τ.quotient π.1 π.2).matrix v r q := by
  unfold allMatrix
  rw [sum_fun_eq_sum_setoid]
  simp_rw [sum_fun_eq_sum_setoid (α := τ.C)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro πS _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro πC _
  rw [matrix_quotient_apply]

/-- The total value over all labelings is the sum of the total values of the quotient shapes. -/
theorem allValue_eq_sum_quotients (v : Fin m → Fin d → ℝ) :
    τ.allValue v = ∑ π : Setoid τ.S × Setoid τ.C, (τ.quotient π.1 π.2).value v := by
  unfold allValue
  rw [sum_fun_eq_sum_setoid]
  simp_rw [sum_fun_eq_sum_setoid (α := τ.C)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro πS _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro πC _
  unfold value
  symm
  apply Fintype.sum_equiv (Equiv.refl _)
  intro s
  apply Fintype.sum_equiv (Equiv.refl _)
  intro c
  exact weight_quotient τ πS πC v s c

end Shape

end EllipsoidFitting.GraphMatrix
