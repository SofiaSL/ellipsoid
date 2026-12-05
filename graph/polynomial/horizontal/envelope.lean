import graph.polynomial.terminal_chain
import graph.polynomial.spectral_escape
import graph.offdiag.graph_terminal_decay
import graph.vertical.mp_collision_recurrence
import quantitative.polynomial

/-!
# Envelope

Empirical Gram matrix of the horizontal recurrence
-/

/-! ## `energy` -/

section

/-! # Empirical Gram matrix of the horizontal recurrence

Moving the symmetric first level from one side of a Frobenius pairing to the
other gives a scalar recurrence along adjacent diagonals of the Gram matrix.
Its boundary values are exact because every positive injective level is traceless.
-/

open Matrix Filter MeasureTheory Topology Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.ProperRecursion
open OriginalEstimatesProof Quantitative

/-- The nonlinear modes exclude the constant coefficient from the activation energy. -/
theorem nonlinear_activation_mass_le (K : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val), (activationCoefficients K j.val)^2) ≤
      activationMass (fun x => (positiveLocalizedActivation K).eval x) - (activationCoefficients K 0)^2 := by
  let S := Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val)
  have hz : (0 : Fin (12*K+2+1)) ∉ S := by simp [S]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert 0 S))
    (fun (i : Fin (12*K+2+1)) _ _ => sq_nonneg (activationCoefficients K i.val))
  rw [Finset.sum_insert hz] at hle
  have hm := primalActivationCoefficients_mass K
  simp only [primalActivationCoefficients, neg_sq] at hm
  rw [hm] at hle
  change (∑ j ∈ S, _) ≤ _
  exact le_sub_iff_add_le.mpr (by simpa only [Fin.val_zero, add_comm] using hle)

end EllipsoidFitting.Graph.ProperRecursion

end
