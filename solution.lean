import model.basic
import window.critical_thirty_one_sixteenths

/-!
# Solution: the ellipsoid fitting threshold at half-width `d^(31/16)`

The untrusted half of the `lake comparator` pair in `comparator.json`. It proves the two theorems of
`challenge.lean`, about the same model (`model/basic.lean`), from
`EllipsoidFitting.Window.thirty_one_sixteenths` in `window/critical_thirty_one_sixteenths.lean`.
That theorem gives the same two limits for every fixed half-width exponent strictly greater than
`29/15`; here it is applied at `3/2 + 7/16 = 31/16`.
-/

open Filter Topology EllipsoidFitting

namespace EllipsoidFittingChallenge

/-- Below `d²/4 − d^(31/16)`, including equality, the fitting probability tends to one. -/
theorem threshold_positive :
    ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ) ^ 2 / 4 - (d : ℝ) ^ (31 / 16 : ℝ)) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := fun m hm =>
  (Window.thirty_one_sixteenths m).1
    (by rw [show (3 / 2 + 7 / 16 : ℝ) = 31 / 16 by norm_num]; exact hm)

/-- Above `d²/4 + d^(31/16)`, including equality, the fitting probability tends to zero. -/
theorem threshold_negative :
    ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 4 + (d : ℝ) ^ (31 / 16 : ℝ) ≤ (m d : ℝ)) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := fun m hm =>
  (Window.thirty_one_sixteenths m).2
    (by rw [show (3 / 2 + 7 / 16 : ℝ) = 31 / 16 by norm_num]; exact hm)

end EllipsoidFittingChallenge
