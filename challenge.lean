import model.basic

/-!
# Challenge: the ellipsoid fitting threshold at half-width `K·d^(15/8)`

This file is the trusted half of a `lake comparator` pair (configuration in `comparator.json`). It
imports only the model (`model/basic.lean`, which imports only Mathlib) and states the two threshold
theorems with `sorry`. `lake comparator` checks that `solution.lean` proves exactly these statements,
using no axiom beyond `propext`, `Quot.sound` and `Classical.choice`, and that the kernel accepts
the proofs. A reader of the result therefore needs to trust only this file, `model/basic.lean` and
Mathlib, not the rest of the project.

For independent Gaussian points `v₁, …, vₘ ∼ 𝒩(0, I_d/d)` in `ℝᵈ`, there is a constant `K > 0` such
that the probability that an origin-centered ellipsoid passes through all of them tends to one if
`m ≤ d²/4 − K·d^(15/8)` eventually, and to zero if `m ≥ d²/4 + K·d^(15/8)` eventually.
-/

open Filter Topology EllipsoidFitting

namespace EllipsoidFittingChallenge

/-- Below `d²/4 − K·d^(15/8)`, including equality, the fitting probability tends to one. -/
theorem threshold_positive :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ) ^ 2 / 4 - K * (d : ℝ) ^ (15 / 8 : ℝ)) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  sorry

/-- Above `d²/4 + K·d^(15/8)`, including equality, the fitting probability tends to zero. -/
theorem threshold_negative :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 4 + K * (d : ℝ) ^ (15 / 8 : ℝ) ≤ (m d : ℝ)) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  sorry

end EllipsoidFittingChallenge
