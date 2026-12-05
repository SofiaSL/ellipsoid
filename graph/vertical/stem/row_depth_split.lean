import graph.vertical.actual.mp_recurrence
import graph.mp.forced_recurrence

/-!
# Row depth split

Exact MP error propagation for the actual vertical stem sequence
-/

/-! ## `mp_duhamel` -/

section

/-!
# Exact MP error propagation for the actual vertical stem sequence

Only the initial actual lift defect and the explicit root/nonroot collision
errors are propagated. The finite sample-count bound is needed only through
the requested cutoff, never at arbitrarily high stem levels.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalRepeatedRowSplit

open WrapTelescope MPForcedRecurrence

noncomputable def actualStemMatrix (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (n : ℕ) : Mat d :=
  (FramedShape.stem n τ.wrap).toShape.matrix v

noncomputable def actualStemInitialDefect (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat d :=
  actualStemMatrix τ v 1 -
    shiftedOperator γ (offdiagLiftConstraint v) (actualStemMatrix τ v 0)

noncomputable def actualStemForcing (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : ℕ → Mat d
  | 0 => actualStemInitialDefect τ v γ
  | n + 1 => verticalMPError (FramedShape.stem n τ.wrap) v γ

/-- The actual forcing residual is the explicit pair/root/nonroot error at
each level for which sample labels can be chosen. -/
theorem actualStem_forcing_eq (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (N r : ℕ)
    (hm : τ.squares + N ≤ m) (hr : r < N) :
    forcing γ (offdiagLiftConstraint v) (actualStemMatrix τ v) r =
      actualStemForcing τ v γ r := by
  cases r with
  | zero => rfl
  | succ r =>
    have hrows : (FramedShape.stem r τ.wrap).squares + 1 ≤ m := by
      rw [FramedShape.stem_squares]
      change r + (τ.squares + 1) + 1 ≤ m
      omega
    have hrec := actual_wrap_mp_recurrence_with_error (FramedShape.stem r τ.wrap)
      (FramedShape.stem_boundarySymmetric r (FramedShape.wrap_boundarySymmetric τ))
      v γ hrows hratio
    change actualStemMatrix τ v (r + 2) =
      offdiagLiftConstraint v (actualStemMatrix τ v (r + 1)) -
        (1 + γ) • actualStemMatrix τ v (r + 1) -
        γ • actualStemMatrix τ v r +
        verticalMPError (FramedShape.stem r τ.wrap) v γ at hrec
    simp only [forcing, actualStemForcing, shiftedOperator, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [hrec]
    module

end EllipsoidFitting.Graph.VerticalRepeatedRowSplit

end
