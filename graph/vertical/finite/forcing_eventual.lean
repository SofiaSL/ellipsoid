import graph.vertical.finite.forcing
import Mathlib.Analysis.MeanInequalities

/-!
# Forcing eventual

This module collects the following parts, each in its own section:

- `forcing_probability`
- `forcing_eventual`
-/

/-! ## `forcing_probability` -/

section

open Matrix MeasureTheory Filter Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
open Quantitative ProperRecursion HorizontalMPEvolution HorizontalStemExpansion
  HorizontalSpaceSupport HorizontalSourceMoments VerticalRepeatedRowSplit
  OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  CompressedLiftGram MPInverse WrapTelescope MPForcedRecurrence

theorem finiteCoefficientForcing_isPolyFn {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (γ : ℝ) (r : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => finiteCoefficientForcing H v γ r i j) := by
  cases r with
  | zero =>
    have hY : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
        weightedHorizontalEvaluation v (fun τ => previousCoefficient τ d γ) H i j) := by
      simpa only [evaluate_weightedSourceCombination] using
        evaluateFramed_isPolyFn (m := m)
          (weightedSourceCombination (fun τ => previousCoefficient τ d γ) H) i j
    exact (evaluate_isPolyFn (weightedStem H 0 (fun τ => currentCoefficient τ d γ)) i j).add hY
  | succ r =>
    simpa only [laterFiniteCombination_evaluate H hH, finiteCoefficientForcing] using
      evaluate_isPolyFn (m := m) (laterFiniteCombination H r d γ) i j

theorem finiteCoefficientComponent_isPolyFn {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (γ : ℝ) (N : ℕ) (a : Fin (N + 1)) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => finiteCoefficientComponent H v γ N a i j) := by
  unfold finiteCoefficientComponent
  by_cases ha : a.val = 0
  · simp only [ha, ite_true]
    exact usedRowCorrection_isPolyFn H i j
  · simp only [ha, ite_false]
    exact finiteCoefficientForcing_isPolyFn H hH γ (a.val - 1) i j

theorem frob_pow_integrable {d m : ℕ} (X : (Fin m → Fin d → ℝ) → Mat d)
    (hX : ∀ i j, IsPolyFn (fun v => X v i j)) (q : ℕ) :
    Integrable (fun v => frobInner (X v) (X v) ^ q) (gaussianSample d m) := by
  have hf : IsPolyFn (fun v => frobInner (X v) (X v)) := by
    simp only [frobInner_eq_sum]
    exact IsPolyFn.sum Finset.univ (fun i _ =>
      IsPolyFn.sum Finset.univ (fun j _ => (hX i j).mul (hX i j)))
  exact (hf.pow q).integrable

end EllipsoidFitting.Graph.VerticalLongFiniteCoefficients

end
