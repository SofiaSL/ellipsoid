import graph.semicircle.recurrence
import graph.hermite_geometry

/-!
# Signed-permutation isotropy of graph polynomial means

The encoded graphs have odd coordinate degree at precisely their two boundary
vertices. Their matrices therefore transform by conjugation under coordinate
sign changes, and by simultaneous row and column permutation under coordinate
permutations. The Gaussian law has the same invariances. These facts force the
mean of every matrix polynomial to be a scalar identity matrix.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical NNReal

namespace EllipsoidFitting.Graph

open Quantitative ProperRecursion OriginalEstimatesProof

private theorem measurePreserving_permutePoint (d : ℕ) (e : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun x : Fin d → ℝ => fun i => x (e i))
      (gaussianPoint d) (gaussianPoint d) := by
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e.symm :
      (Fin d → ℝ) → Fin d → ℝ) = (fun x i => x (e i)) := by
    funext x i
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      Equiv.symm_symm, eq_rec_constant]
  simpa only [gaussianPoint, hfun] using
    measurePreserving_piCongrLeft (fun _ : Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹) e.symm

theorem measurePreserving_permuteSample (d m : ℕ) (e : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun v : Fin m → Fin d → ℝ => fun a i => v a (e i))
      (gaussianSample d m) (gaussianSample d m) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_permutePoint d e

end EllipsoidFitting.Graph
