import graph.exact_covariance
import graph.semicircle.recurrence
import graph.horizontal.terminal_norm
import graph.finite.matching_sparse_count

/-!
# Norm deficit

Finite depletion of the exact backtrack norm coefficient
-/

/-! ## `norm_deficit` -/

section

/-!
# Finite depletion of the exact backtrack norm coefficient

This scalar bound keeps the actual tail sizes. It applies to the exact norm
matrix proved in horizontal_norm_extension, prior to coefficient summation.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

noncomputable def backtrackPowerFactor (μ : FramedShape) (d m : ℕ) : ℝ :=
  (m:ℝ)^μ.toShape.squares*(d:ℝ)^(μ.toShape.circles-1)

noncomputable def backtrackExtensionRatio (μ ν : FramedShape) (d m : ℕ) : ℝ :=
  finiteExtensionRatio m ν.toShape.squares μ.toShape.squares *
    finiteExtensionRatio d ν.toShape.circles (μ.toShape.circles-1)

theorem backtrackExtensionFactor_eq_power_mul_ratio (μ ν : FramedShape)
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    backtrackExtensionFactor μ ν d m =
      backtrackPowerFactor μ d m*backtrackExtensionRatio μ ν d m := by
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold backtrackExtensionFactor backtrackPowerFactor backtrackExtensionRatio finiteExtensionRatio
  field_simp [hdR,hmR]

end EllipsoidFitting.Graph.HorizontalJoin

end
