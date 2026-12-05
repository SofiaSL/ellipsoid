import graph.tuple_chain_boundary_links
import graph.overlap.rough_count

/-!
# Varying chain moment domination

Gaussian trace domination for injective horizontal chains
-/

/-! ## `chain_moment_domination` -/

section

/-!
# Gaussian trace domination for injective horizontal chains

An injective labeling of a horizontal chain restricts injectively to labelings
of all its original factors.  The corresponding labeled matrix atom is the
literal product of the original atoms.  Every Gaussian trace expectation of
an ordered family of those atoms is nonnegative.  Consequently summing only
the injective-chain labelings is bounded by summing all original labels.

This comparison uses original Hermite products; it does not replace a chain
by an encoded proper tree, and it introduces no coefficient-norm estimate.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.HorizontalChainMoments

open BipartiteShape FramedShape HorizontalChainGeometry OriginalEstimatesProof

theorem matrixProduct_entry_isPolyFn {d m k : ℕ}
    (A : Fin k → (Fin m → Fin d → ℝ) → Mat d)
    (hA : ∀ a i j, IsPolyFn (fun v => A a v i j)) (i j : Fin d) :
    IsPolyFn (fun v => (List.ofFn (fun a => A a v)).prod i j) := by
  induction k generalizing i j with
  | zero => exact IsPolyFn.const _
  | succ k ih =>
      simp only [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      exact IsPolyFn.sum _ (fun b _ => (hA 0 i b).mul
        (ih (fun a => A a.succ) (fun a => hA a.succ) b j))

theorem matrixProduct_trace_isPolyFn {d m k : ℕ}
    (A : Fin k → (Fin m → Fin d → ℝ) → Mat d)
    (hA : ∀ a i j, IsPolyFn (fun v => A a v i j)) :
    IsPolyFn (fun v => (List.ofFn (fun a => A a v)).prod.trace) :=
  IsPolyFn.sum _ (fun i _ => matrixProduct_entry_isPolyFn A hA i i)

def restrictChainLabels {d m n : ℕ} (τ : Fin (n+1) → FramedShape)
    (L : EllipsoidFitting.Graph.BipartiteShape.Labeling (chain (List.ofFn τ)).toShape d m) :
    ∀ i, EllipsoidFitting.Graph.BipartiteShape.Labeling (τ i).toShape d m := fun i =>
  ((actualEmbedding (n+1) τ i).square.trans L.1,
    (actualEmbedding (n+1) τ i).circle.trans L.2)

theorem restrictChainLabels_injective {d m n : ℕ} (τ : Fin (n+1) → FramedShape) :
    Function.Injective (restrictChainLabels (d := d) (m := m) τ) := by
  intro L K hLK
  apply Prod.ext
  · apply Function.Embedding.ext
    intro a
    obtain ⟨i,b,rfl⟩ := actual_square_cover (n+1) τ a
    exact congrArg (fun z : ∀ i, EllipsoidFitting.Graph.BipartiteShape.Labeling (τ i).toShape d m => (z i).1 b) hLK
  · apply Function.Embedding.ext
    intro a
    obtain ⟨i,b,rfl⟩ := actual_circle_cover (n+1) τ (by omega) a
    exact congrArg (fun z : ∀ i, EllipsoidFitting.Graph.BipartiteShape.Labeling (τ i).toShape d m => (z i).2 b) hLK

end EllipsoidFitting.Graph.HorizontalChainMoments

end
