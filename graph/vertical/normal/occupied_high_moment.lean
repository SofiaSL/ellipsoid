import graph.vertical.row.creation_hilbert_moment
import graph.vertical.triple_creation_occupied
import graph.vertical.graph.chaos_membership

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianCreationMoment GaussianGraphChaos GaussianMehler

variable {d m : ℕ}

theorem degreeFourRows_graphChaosDegree (τ : FramedShape) (hτ : τ.DegreeFourRows) :
    graphChaosDegree τ.toShape = 4 * τ.squares := by
  unfold graphChaosDegree
  change (∑ r : Fin τ.squares, ∑ a : Fin (τ.interior + 2), τ.edge r a) = _
  have hrow (r : Fin τ.squares) : (∑ a : Fin (τ.interior + 2), τ.edge r a) = 4 := hτ r r.isLt
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  omega

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
