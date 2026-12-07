import Mathlib.Tactic

/-!
# Facts about `Fin 2`

Injectivity of maps out of `Fin 2`, and the two-element case split against `Fin.rev`.
-/

namespace EllipsoidFitting

theorem injective_fin_two {α : Sort*} {f : Fin 2 → α} (h : f 0 ≠ f 1) : Function.Injective f := by
  intro u v huv
  fin_cases u <;> fin_cases v
  · rfl
  · exact (h huv).elim
  · exact (h huv.symm).elim
  · rfl

theorem fin_two_eq_or_rev (u v : Fin 2) : u = v ∨ u = v.rev := by
  fin_cases u <;> fin_cases v <;> decide

theorem fin_two_rev_ne (e : Fin 2) : e.rev ≠ e := by fin_cases e <;> decide

end EllipsoidFitting
