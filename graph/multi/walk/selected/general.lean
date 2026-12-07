import graph.multi.walk.source_model

/-!
# Selecting walks of a multi-walk source

A multi-walk source has Gram walks indexed by `I`. Selecting the walks indexed by `J`, through a
decomposition `d : K ⊕ J ≃ I` into kept walks `K` and selected walks `J`, gives a multi-walk source
over `J` whose retained factors are all the original factors outside the selected walks. This
module builds that chart once, for any decomposition:

- `factorEquiv`: the factors, with the selected walks reset to lengths `n`;
- `rowEquiv`: the rows, the kept walks' rows becoming retained rows;
- `retainedAttachment` and `factorRow_chart`: attachments and the row map commute with the chart.

The one-walk and two-walk selection charts are instances (`J = Unit` and `J = Fin 2`).
-/

open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.Selection
open InitialWrapHermite

variable {F R I J K : Type} (d : K ⊕ J ≃ I) {L L0 : I → ℕ} {n : J → ℕ} {M : K → ℕ}

/-- The length conditions: selected walks have lengths `n` in `L` and are empty in `L0`; kept walks
have the same length `M` in both. -/
structure Lengths (d : K ⊕ J ≃ I) (L L0 : I → ℕ) (n : J → ℕ) (M : K → ℕ) : Prop where
  sel : ∀ j, L (d (.inr j)) = n j
  zero : ∀ j, L0 (d (.inr j)) = 0
  kept : ∀ k, L0 (d (.inl k)) = L (d (.inl k))
  row : ∀ k, M k = L (d (.inl k))

variable {d} (h : Lengths d L L0 n M)
include h

theorem Lengths.lt_of_retained {i : I} {e : ℕ} (he : e < L0 i) : e < L i := by
  rcases hi : d.symm i with k | j
  · have := h.kept k; rw [← hi, Equiv.apply_symm_apply] at this; omega
  · have := h.zero j; rw [← hi, Equiv.apply_symm_apply] at this; omega

/-- Factors after selection: retained factors are those of `L0`; selected walks have lengths
`n`. -/
def factorForward : Factor (Factor F I L0) J n → Factor F I L
  | .inl (.inl f) => .inl f
  | .inl (.inr ⟨i, (e, u)⟩) => .inr ⟨i, (⟨e.val, h.lt_of_retained e.isLt⟩, u)⟩
  | .inr ⟨j, (e, u)⟩ => .inr ⟨d (.inr j), (⟨e.val, by rw [h.sel]; exact e.isLt⟩, u)⟩

/-- The inverse of `factorForward`, splitting along `d`. -/
def factorBackward : Factor F I L → Factor (Factor F I L0) J n
  | .inl f => .inl (.inl f)
  | .inr ⟨i, (e, u)⟩ =>
    match hi : d.symm i with
    | .inl k => .inl (.inr ⟨i, (⟨e.val, by
        have := h.kept k; rw [← hi, Equiv.apply_symm_apply] at this; omega⟩, u)⟩)
    | .inr j => .inr ⟨j, (⟨e.val, by
        have := h.sel j; rw [← hi, Equiv.apply_symm_apply] at this; omega⟩, u)⟩

theorem factorBackward_forward (x : Factor (Factor F I L0) J n) :
    factorBackward h (factorForward h x) = x := by
  rcases x with (f | ⟨i, e, u⟩) | ⟨j, e, u⟩
  · rfl
  · simp only [factorForward, factorBackward]
    split
    · rfl
    · next j hi =>
      have := h.zero j; rw [← hi, Equiv.apply_symm_apply] at this; have := e.isLt; omega
  · simp only [factorForward, factorBackward]
    split
    · next k hi => simp at hi
    · next j' hi =>
      obtain rfl : j' = j := by simpa using hi.symm
      rfl

theorem factorForward_backward (x : Factor F I L) :
    factorForward h (factorBackward h x) = x := by
  rcases x with f | ⟨i, e, u⟩
  · rfl
  · simp only [factorBackward]
    split
    · rfl
    · next j hi =>
      have hi' : d (.inr j) = i := by rw [← hi, Equiv.apply_symm_apply]
      subst hi'
      rfl

/-- The factor chart of a selection. -/
def factorEquiv : Factor (Factor F I L0) J n ≃ Factor F I L where
  toFun := factorForward h
  invFun := factorBackward h
  left_inv := factorBackward_forward h
  right_inv := factorForward_backward h

theorem factorEquiv_degree (r : F → ℕ) (x : Factor (Factor F I L0) J n) :
    degree r L (factorEquiv h x) = degree (degree r L0) n x := by
  rcases x with (f | ⟨i, e, u⟩) | ⟨j, e, u⟩ <;> rfl

/-- Rows of the kept walks, and the original rows. -/
abbrev RetainedRow (R : Type) (M : K → ℕ) := R ⊕ Σ k : K, Fin (M k + 1)

/-- Rows after selection: kept walks' rows are retained rows. -/
def rowForward : Row (RetainedRow R M) J n → Row R I L
  | .inl (.inl q) => .inl q
  | .inl (.inr ⟨k, q⟩) => .inr ⟨d (.inl k), ⟨q.val, by rw [← h.row]; exact q.isLt⟩⟩
  | .inr ⟨j, q⟩ => .inr ⟨d (.inr j), ⟨q.val, by rw [h.sel]; exact q.isLt⟩⟩

/-- The inverse of `rowForward`, splitting along `d`. -/
def rowBackward : Row R I L → Row (RetainedRow R M) J n
  | .inl q => .inl (.inl q)
  | .inr ⟨i, q⟩ =>
    match hi : d.symm i with
    | .inl k => .inl (.inr ⟨k, ⟨q.val, by
        have hi' : d (.inl k) = i := by rw [← hi, Equiv.apply_symm_apply]
        rw [h.row, hi']; exact q.isLt⟩⟩)
    | .inr j => .inr ⟨j, ⟨q.val, by
        have hi' : d (.inr j) = i := by rw [← hi, Equiv.apply_symm_apply]
        rw [← h.sel, hi']; exact q.isLt⟩⟩

theorem rowBackward_forward (x : Row (RetainedRow R M) J n) :
    rowBackward h (rowForward h x) = x := by
  rcases x with (q | ⟨k, q⟩) | ⟨j, q⟩
  · rfl
  · simp only [rowForward, rowBackward]
    split
    · next k' hi =>
      obtain rfl : k' = k := by simpa using hi.symm
      rfl
    · next j hi => simp at hi
  · simp only [rowForward, rowBackward]
    split
    · next k hi => simp at hi
    · next j' hi =>
      obtain rfl : j' = j := by simpa using hi.symm
      rfl

theorem rowForward_backward (x : Row R I L) : rowForward h (rowBackward h x) = x := by
  rcases x with q | ⟨i, q⟩
  · rfl
  · simp only [rowBackward]
    split
    · next k hi =>
      have hi' : d (.inl k) = i := by rw [← hi, Equiv.apply_symm_apply]
      subst hi'
      rfl
    · next j hi =>
      have hi' : d (.inr j) = i := by rw [← hi, Equiv.apply_symm_apply]
      subst hi'
      rfl

/-- The row chart of a selection. -/
def rowEquiv : Row (RetainedRow R M) J n ≃ Row R I L where
  toFun := rowForward h
  invFun := rowBackward h
  left_inv := rowBackward_forward h
  right_inv := rowForward_backward h

omit h in
/-- Attachments after selection, for a classifier `cl` of the walks into kept and selected ones: an
attachment to a kept walk's endpoint becomes a retained row; an attachment to a selected walk stays
a walk attachment. It needs only that selected walks are empty in `L0` and that kept walks have row
lengths `M`. -/
def retainedAttachment (cl : I → K ⊕ J) (hz : ∀ i j, cl i = .inr j → L0 i = 0)
    (hm : ∀ i k, cl i = .inl k → M k = L0 i) (α : F → Attachment R I) :
    Factor F I L0 → Attachment (RetainedRow R M) J
  | .inl f =>
    match α f with
    | .inl q => .inl (.inl q)
    | .inr (i, t) =>
      match cl i with
      | .inl k => .inl (.inr ⟨k, if t = 0 then 0 else Fin.last (M k)⟩)
      | .inr j => .inr (j, t)
  | .inr ⟨i, (e, u)⟩ =>
    match hi : cl i with
    | .inl k => .inl (.inr ⟨k, ⟨if u.val < 2 then e.val else e.val + 1, by
        have hk := hm i k hi
        have he := e.isLt
        split_ifs <;> omega⟩⟩)
    | .inr j => False.elim (by have := hz i j hi; have := e.isLt; omega)

theorem Lengths.zero_of (i : I) (j : J) (hi : d.symm i = .inr j) : L0 i = 0 := by
  rw [← Equiv.apply_symm_apply d i, hi]; exact h.zero j

theorem Lengths.row_of (i : I) (k : K) (hi : d.symm i = .inl k) : M k = L0 i := by
  rw [← Equiv.apply_symm_apply d i, hi]; exact (h.row k).trans (h.kept k).symm

/-- The row map commutes with the selection chart. -/
theorem factorRow_chart (α : F → Attachment R I) (z : Factor (Factor F I L0) J n) :
    rowEquiv h (factorRow (retainedAttachment d.symm h.zero_of h.row_of α) n z) = factorRow α L (factorEquiv h z) := by
  rcases z with (f | ⟨i, e, u⟩) | ⟨j, e, u⟩
  · change rowForward h (attachRow n (retainedAttachment d.symm h.zero_of h.row_of α (.inl f))) = attachRow L (α f)
    rcases hα : α f with q | ⟨i, t⟩
    · simp [retainedAttachment, hα, attachRow, rowForward]
    · rcases hi : d.symm i with k | j
      · obtain rfl : i = d (.inl k) := by rw [← hi, Equiv.apply_symm_apply]
        simp only [retainedAttachment, hα, Equiv.symm_apply_apply, attachRow, rowForward]
        split_ifs <;> exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [h.row]))))
      · obtain rfl : i = d (.inr j) := by rw [← hi, Equiv.apply_symm_apply]
        simp only [retainedAttachment, hα, Equiv.symm_apply_apply, attachRow, rowForward]
        split_ifs <;> exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [h.sel]))))
  · change rowForward h (attachRow n (retainedAttachment d.symm h.zero_of h.row_of α (.inr ⟨i, (e, u)⟩))) =
      factorRow α L (factorForward h (.inl (.inr ⟨i, (e, u)⟩)))
    simp only [retainedAttachment]
    split
    · next k hi =>
      have hi' : d (.inl k) = i := by rw [← hi, Equiv.apply_symm_apply]
      subst hi'
      simp only [attachRow, rowForward, factorForward, factorRow]
      split_ifs <;> rfl
    · next j hi =>
      have := h.zero j; rw [← hi, Equiv.apply_symm_apply] at this
      exact absurd e.isLt (by omega)
  · simp only [factorRow, rowEquiv, Equiv.coe_fn_mk, rowForward, factorEquiv, factorForward]
    split_ifs <;> rfl

end EllipsoidFitting.Graph.MultiWalkSource.Selection
