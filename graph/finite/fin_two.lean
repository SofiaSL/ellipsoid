import Mathlib.Tactic

/-!
# Maps out of `Fin 2`

A map out of `Fin 2` is injective once its two values differ.
-/

namespace EllipsoidFitting

theorem injective_fin_two {α : Sort*} {f : Fin 2 → α} (h : f 0 ≠ f 1) : Function.Injective f := by
  intro u v huv
  fin_cases u <;> fin_cases v
  · rfl
  · exact (h huv).elim
  · exact (h huv.symm).elim
  · rfl

end EllipsoidFitting
