import model.basic
import tighter.main

/-!
# Solution: the ellipsoid fitting threshold at half-width `K·d^(15/8)`

The untrusted half of the `lake comparator` pair in `comparator.json`. It proves the two theorems of
`challenge.lean`, about the same model (`model/basic.lean`), from
`EllipsoidFitting.TighterWindow.relativeWindow_one_eighth` in `tighter/main.lean`: the two limits
outside `(1 ∓ K'·d^(−1/8))·d(d+1)/4` for some `K' > 0`. With `K = K' + 1`, for `d ≥ 1`,
`d²/4 ± K·d^(15/8)` lies outside that relative window, since
`K'·d^(−1/8)·d(d+1)/4 = K'·(d^(15/8) + d^(7/8))/4` and `d, d^(7/8) ≤ d^(15/8)`.
-/

open Filter Topology EllipsoidFitting

namespace EllipsoidFittingChallenge

/-- The scalar facts used to move from the relative window to the absolute one. -/
private lemma window_scalars {x : ℝ} (hx : 1 ≤ x) :
    x ≤ x ^ (15 / 8 : ℝ) ∧ x ^ (7 / 8 : ℝ) ≤ x ^ (15 / 8 : ℝ) ∧
      x ^ (-(1 / 8 : ℝ)) * (x * (x + 1)) = x ^ (15 / 8 : ℝ) + x ^ (7 / 8 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h7 : x ^ (7 / 8 : ℝ) = x ^ (-(1 / 8 : ℝ)) * x := by
    rw [show (7 / 8 : ℝ) = -(1 / 8) + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have h15 : x ^ (15 / 8 : ℝ) = x ^ (7 / 8 : ℝ) * x := by
    rw [show (15 / 8 : ℝ) = 7 / 8 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  refine ⟨?_, Real.rpow_le_rpow_of_exponent_le hx (by norm_num), ?_⟩
  · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (15 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  · rw [h15, h7]; ring

/-- Below `d²/4 − K·d^(15/8)`, including equality, the fitting probability tends to one. -/
theorem threshold_positive :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ) ^ 2 / 4 - K * (d : ℝ) ^ (15 / 8 : ℝ)) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  obtain ⟨K', hK', hW⟩ := TighterWindow.relativeWindow_one_eighth
  refine ⟨K' + 1, by linarith, fun m hm => (hW m).1 ?_⟩
  filter_upwards [hm, eventually_ge_atTop 1] with d hd hd1
  have hx : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨-, h7, hmul⟩ := window_scalars hx
  have hb : K' * (d : ℝ) ^ (7 / 8 : ℝ) ≤ K' * (d : ℝ) ^ (15 / 8 : ℝ) :=
    mul_le_mul_of_nonneg_left h7 hK'.le
  have ha : 0 ≤ (d : ℝ) ^ (15 / 8 : ℝ) := by positivity
  have hc : (1 - K' * (d : ℝ) ^ (-(1 / 8 : ℝ))) * TighterWindow.center d =
      (d : ℝ) * (d + 1) / 4 - K' * ((d : ℝ) ^ (15 / 8 : ℝ) + (d : ℝ) ^ (7 / 8 : ℝ)) / 4 := by
    unfold TighterWindow.center
    rw [← hmul]; ring
  rw [hc]
  nlinarith

/-- Above `d²/4 + K·d^(15/8)`, including equality, the fitting probability tends to zero. -/
theorem threshold_negative :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 4 + K * (d : ℝ) ^ (15 / 8 : ℝ) ≤ (m d : ℝ)) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  obtain ⟨K', hK', hW⟩ := TighterWindow.relativeWindow_one_eighth
  refine ⟨K' + 1, by linarith, fun m hm => (hW m).2 ?_⟩
  filter_upwards [hm, eventually_ge_atTop 1] with d hd hd1
  have hx : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨hxa, h7, hmul⟩ := window_scalars hx
  have hb : K' * (d : ℝ) ^ (7 / 8 : ℝ) ≤ K' * (d : ℝ) ^ (15 / 8 : ℝ) :=
    mul_le_mul_of_nonneg_left h7 hK'.le
  have ha : 0 ≤ (d : ℝ) ^ (15 / 8 : ℝ) := by positivity
  have hc : (1 + K' * (d : ℝ) ^ (-(1 / 8 : ℝ))) * TighterWindow.center d =
      (d : ℝ) * (d + 1) / 4 + K' * ((d : ℝ) ^ (15 / 8 : ℝ) + (d : ℝ) ^ (7 / 8 : ℝ)) / 4 := by
    unfold TighterWindow.center
    rw [← hmul]; ring
  rw [hc]
  nlinarith

end EllipsoidFittingChallenge
