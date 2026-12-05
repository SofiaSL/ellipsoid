import graph.original.estimates
import graph.vertical.tail_variance

/-!
# From raw vertical estimates to the actual proper cutoff

The padded raw expansion differs from the proper expansion by exactly two
finite path levels. Their geometric variance is proved in VerticalTailVariance;
this file applies the original uniform graph-moment estimate and takes a finite
union of failures. No estimate about a hereditary cutoff is an input field.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalTailVariance
open Quantitative ProperRecursion VerticalRawEvaluation

/-- Remove the constant mode when representing only the nonlinear vertical
operation. Its supported arities are unchanged. -/
noncomputable def nonconstantCoefficients (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else b j

@[simp] theorem nonconstantCoefficients_zero (b : ℕ → ℝ) : nonconstantCoefficients b 0 = 0 := by
  simp [nonconstantCoefficients]

@[simp] theorem nonconstantCoefficients_one (b : ℕ → ℝ) : nonconstantCoefficients b 1 = b 1 := by
  simp [nonconstantCoefficients]

theorem nonconstant_horizontal (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) :
    properHorizontalPolynomial (nonconstantCoefficients b) D f = properHorizontalPolynomial b D f := by
  apply Finset.sum_congr rfl
  intro j hj
  have hj0 : j.val ≠ 0 := by have := (Finset.mem_filter.mp hj).2; omega
  simp [nonconstantCoefficients, hj0]

theorem nonconstant_square_sum_le (b : ℕ → ℝ) (D : ℕ) :
    (∑ j : Fin (D + 1), nonconstantCoefficients b j.val ^ 2) ≤
      ∑ j : Fin (D + 1), b j.val ^ 2 := by
  apply Finset.sum_le_sum
  intro j hj
  by_cases hz : j.val = 0
  · simp [nonconstantCoefficients, hz, sq_nonneg]
  · simp [nonconstantCoefficients, hz]

/-- The seed and vertical cutoff failures control the actual dual step error,
with the bounded scalar conversion already proved in ProperCorrection. -/
theorem dualStepError_failure_le {d m : ℕ} {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1)
    (C c : ℝ) (b bDual : ℕ → ℝ) (hb : bDual 1 = 0) (hzero : bDual 0 = C * c)
    (hscale : ∀ j, 2 ≤ j → bDual j = dualRatio γ * b j) (L D S : ℕ)
    (eSeed eVertical : ℝ) :
    let H := properHorizontalPolynomial b D (retained bDual L D S)
    gaussianSample d m {v | ¬ QFBound
      (dualStepError v γ C c (evaluateFramed v H) bDual L D S)
      (|C * c| * eSeed + |dualRatio γ| * eVertical)} ≤
      gaussianSample d m {v | ¬ QFBound (seedError v L) eSeed} +
      gaussianSample d m {v | ¬ QFBound (verticalError v γ L H) eVertical} := by
  dsimp only
  have hsub : {v : Fin m → Fin d → ℝ | ¬ QFBound
      (dualStepError v γ C c
        (evaluateFramed v (properHorizontalPolynomial b D (retained bDual L D S))) bDual L D S)
      (|C * c| * eSeed + |dualRatio γ| * eVertical)} ⊆
      {v | ¬ QFBound (seedError v L) eSeed} ∪
      {v | ¬ QFBound (verticalError v γ L (properHorizontalPolynomial b D (retained bDual L D S)))
        eVertical} := by
    intro v hv
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hv (dualStepError_bound v hγ0 hγ1 C c b bDual hb hzero hscale L D S hn.1 hn.2)
  exact (measure_mono hsub).trans (measure_union_le _ _)

end EllipsoidFitting.Graph.VerticalTailVariance
