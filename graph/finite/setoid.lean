import Mathlib.Tactic

/-!
# Finitely many setoids

A finite type has finitely many equivalence relations.
-/

namespace EllipsoidFitting

instance finite_setoid (α : Type*) [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => r.r) fun r s h => by cases r; cases s; cases h; rfl

end EllipsoidFitting
