import graph.backtrack_leading_covariance
import graph.variance.classes
import graph.polynomial.matrix_norm_moments
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import graph.offdiag.graph_terminal_decay

/-!
# Offdiag measurement response

This module collects the following parts, each in its own section:

- `backtrack_variance`: Signed coefficient summation of the finite backtrack norm correction
- `sum_moment_transfer`: Weighted finite convolution sums retain the sum of moment radii
-/

/-! ## `backtrack_variance` -/

section

/-!
# Signed coefficient summation of the finite backtrack norm correction

The finite extension ratio is constant on genuine graph-isomorphism classes.
Consequently signed coefficients are collected before bounding the depletion;
their entire leading covariance mass is the existing variance, not an L1 loss.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open Quantitative ProperRecursion BipartiteShape FramedShape

noncomputable def graphClassCost : Cactus.GraphClass → ℕ :=
  Quotient.lift (fun t : DerivationTree => t.cost) (by
    intro t u h
    obtain ⟨e⟩ := h
    simpa only [Fintype.card_fin,FramedShape.toShape_squares,Cactus.encode_squares] using
      Fintype.card_congr e.square)

@[simp] theorem graphClassCost_mk (t : DerivationTree) :
    graphClassCost (Cactus.graphClass t)=t.cost := rfl

noncomputable def weightedCovariance (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (r : Cactus.GraphClass → ℝ) : ℝ :=
  ∑ t ∈ f.support, ∑ u ∈ f.support,
    f t*f u*Cactus.leadingCovariance γ t u*r (Cactus.graphClass u)

theorem weightedCovariance_eq_classes (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (r : Cactus.GraphClass → ℝ) :
    weightedCovariance γ f r = ∑ C ∈ f.support.image Cactus.graphClass,
      (Cactus.classWeight γ C*r C)*(∑ t ∈ f.support with Cactus.graphClass t=C, f t)^2 := by
  unfold weightedCovariance
  calc
    _ = ∑ t ∈ f.support, ∑ u ∈ f.support, f t*f u*
        (if Cactus.graphClass t=Cactus.graphClass u then
          Cactus.classWeight γ (Cactus.graphClass t)*r (Cactus.graphClass t) else 0) := by
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro u hu
      rw [Cactus.leadingCovariance_eq_classWeight]
      by_cases h : Cactus.graphClass t=Cactus.graphClass u
      · simp only [h,ite_true]
        ring
      · simp only [h,ite_false,mul_zero,zero_mul]
    _ = _ := sum_class_kernel_eq f.support f Cactus.graphClass (fun C => Cactus.classWeight γ C*r C)

noncomputable def classBacktrackRatio (ν : FramedShape) (d m : ℕ)
    (C : Cactus.GraphClass) : ℝ :=
  finiteExtensionRatio m ν.toShape.squares (graphClassCost C)*
    finiteExtensionRatio d ν.toShape.circles (2*graphClassCost C)

@[simp] theorem classBacktrackRatio_mk (ν : FramedShape) (d m : ℕ) (t : DerivationTree) :
    classBacktrackRatio ν d m (Cactus.graphClass t)=
      backtrackExtensionRatio (Cactus.encode t) ν d m := by
  simp only [classBacktrackRatio,graphClassCost_mk,backtrackExtensionRatio,
    FramedShape.toShape_squares,Cactus.encode_squares,Cactus.encode_circles,Nat.add_sub_cancel]

noncomputable def normTailCoefficient (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (ν : FramedShape) (d m : ℕ) : ℝ := weightedCovariance γ f (classBacktrackRatio ν d m)

noncomputable def classTerminalRatio (d m : ℕ) (C : Cactus.GraphClass) : ℝ :=
  finiteExtensionRatio m 0 (graphClassCost C)*finiteExtensionRatio d 1 (2*graphClassCost C)

@[simp] theorem classTerminalRatio_mk (d m : ℕ) (t : DerivationTree) :
    classTerminalRatio d m (Cactus.graphClass t)=terminalBacktrackRatio (Cactus.encode t) d m := by
  simp only [classTerminalRatio,graphClassCost_mk,terminalBacktrackRatio,
    FramedShape.toShape_squares,Cactus.encode_squares,Cactus.encode_circles,Nat.add_sub_cancel]

noncomputable def normTerminalCoefficient (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (d m : ℕ) : ℝ := weightedCovariance γ f (classTerminalRatio d m)

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `sum_moment_transfer` -/

section

/-! # Weighted finite convolution sums retain the sum of moment radii -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Jensen with weights proportional to the desired radii. This pays the
sum of radii, without a factor equal to the number of summands. -/
theorem sum_pow_le_weighted_radii {ι : Type*} (s : Finset ι) (p : ℕ)
    (x r : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (hr : ∀ i ∈ s, 0 < r i)
    (hR : 0 < ∑ i ∈ s, r i) :
    (∑ i ∈ s, x i)^p ≤ (∑ i ∈ s, r i)^p*
      ∑ i ∈ s, (r i/(∑ i ∈ s, r i))*(x i/r i)^p := by
  let R := ∑ i ∈ s, r i
  have hR0 : 0 < R := hR
  have hw : ∑ i ∈ s, r i/R = 1 := by rw [← Finset.sum_div]; exact div_self hR0.ne'
  have hsum : ∑ i ∈ s, (r i/R)*(x i/r i) = (∑ i ∈ s, x i)/R := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [(hr i hi).ne',hR0.ne']
  have hj := (convexOn_pow (𝕜 := ℝ) p).map_sum_le
    (t := s) (w := fun i => r i/R) (p := fun i => x i/r i)
    (fun i hi => div_nonneg (hr i hi).le hR0.le) hw
    (fun i hi => div_nonneg (hx i hi) (hr i hi).le)
  simp only [smul_eq_mul] at hj
  rw [hsum,div_pow] at hj
  have hm := mul_le_mul_of_nonneg_left hj (pow_nonneg hR0.le p)
  simpa only [mul_div_cancel₀ _ (pow_ne_zero p hR0.ne')] using hm

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
