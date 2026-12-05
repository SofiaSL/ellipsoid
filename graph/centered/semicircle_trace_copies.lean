import graph.horizontal.space_support
import graph.trace.overlap
import graph.gram_positive_rank_one_decomposition
import graph.wrap
import graph.centered.semicircle

/-!
# Semicircle trace copies

This module collects the following parts, each in its own section:

- `collision_convolution`: Exact centering of the complete collision convolution
- `gram_lift_algebra`: Exact centered Gram lift and constraint algebra
-/

/-! ## `collision_convolution` -/

section

/-!
# Exact centering of the complete collision convolution

Center each complete convolution term, including its Chebyshev multiplier.
The mean of a product is retained as the mean of that actual product.
The resulting finite trace expansion keeps one collision-step choice for
each ordered residual copy. No collision moment estimate is assumed.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion HorizontalJoin

private theorem poly_sub {d m : ℕ}
    {f g : (Fin m → Fin d → ℝ) → ℝ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => f v-g v) := by
  simpa only [sub_eq_add_neg,neg_mul,one_mul] using hf.add (hg.smul (-1))

private theorem poly_matrix_mul {d m : ℕ}
    {A B : (Fin m → Fin d → ℝ) → Mat d}
    (hA : ∀ i l, IsPolyFn (fun v => A v i l))
    (hB : ∀ i l, IsPolyFn (fun v => B v i l)) (i l : Fin d) :
    IsPolyFn (fun v => (A v*B v) i l) := by
  simp only [Matrix.mul_apply]
  exact IsPolyFn.sum _ fun a _ => (hA i a).mul (hB a l)

theorem horizontalRecurrenceLevel_isPolyFn {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (s : ℕ) (i l : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => horizontalRecurrenceLevel f s v i l) := by
  by_cases hs : s=0
  · simp only [horizontalRecurrenceLevel,hs,ite_true]
    exact IsPolyFn.const _
  · simp only [horizontalRecurrenceLevel,hs,ite_false]
    exact evaluateFramed_isPolyFn _ i l

theorem semicircleCollision_isPolyFn {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (s : ℕ) (i l : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => semicircleCollision f s v i l) := by
  simp only [semicircleCollision,Matrix.sub_apply]
  exact poly_sub
    (poly_sub (poly_matrix_mul (evaluate_isPolyFn f)
      (horizontalRecurrenceLevel_isPolyFn f s) i l)
      (horizontalRecurrenceLevel_isPolyFn f (s+1) i l))
    (horizontalRecurrenceLevel_isPolyFn f (s-1) i l)

noncomputable def collisionConvolutionTerm {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  aeval (evaluate v f) (varianceChebyshev 1 (j-1-s))*semicircleCollision f s v

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `gram_lift_algebra` -/

section

/-! # Exact centered Gram lift and constraint algebra

These are the actual centered rank-one maps, including their scalar diagonal
and trace corrections. Their composition is the actual centered Gram matrix.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CenteredGramLift

variable {d m : ℕ}

noncomputable def centeredRankOne (v : Fin m → Fin d → ℝ) (a : Fin m) : Mat d :=
  vecMulVec (v a) (v a)-(d : ℝ)⁻¹ • (1 : Mat d)

end EllipsoidFitting.Graph.CenteredGramLift

end
