import graph.reference.marked_strata_count
import graph.partially_centered_trace_overlap
import graph.core.exceptional_encoding
import graph.positive.rank_one_inverse_error
import graph.overlap.reflection_steps
import graph.core.prefix_supported_streams
import graph.core.circle
import graph.sparse
import graph.core.square
import graph.cycle_ownership
import graph.cut.partition
import graph.regular.wick_partition
import graph.square.endpoint_balance
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import Mathlib.Data.Fintype.Vector
import graph.unrestricted_wick_pairing_count
import graph.proper.correction
import graph.coefficient_contraction
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.gaussian.fourier
import graph.rectangular_collision_intervals
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.finite.exceptional_count
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import graph.variance.seminorm
import Mathlib.Data.Finset.Sort
import graph.counting
import Mathlib.Algebra.Order.Chebyshev
import graph.critical.repeated_circle_completion
import graph.critical.zero_circle_root
import graph.parent_pairs
import Mathlib.Algebra.CharP.Two
import graph.block.closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import graph.defect_port_cut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import graph.exceptional.square_excess
import graph.minimal
import graph.critical.boundary

/-!
# Supported wick deficit partition

Actual surviving Wick weights transfer to the counted supported inputs
-/

/-! ## `surviving_wick_mass_transfer` -/

section

/-! # Actual surviving Wick weights transfer to the counted supported inputs -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

noncomputable local instance survivingOverlapWitnessFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

noncomputable instance supportedOriginalWickInputFintype
    (f : DerivationTree →₀ ℝ) (k : ℕ) : Fintype (SupportedOriginalWickInput f k) :=
  Sigma.instFintype

/-- The exact compensated Wick expansion has one label factor per actual
surviving mate witness. No contraction multiplicity or centering factor is
added to the counted input weight. -/
theorem partiallyCenteredOverlapWeight_eq_actual_surviving_wicks
    {k : ℕ} (ts : Fin k → DerivationTree) (d m : ℕ)
    {G : Type*} [Fintype G] (group : Fin k → G) (marked : Finset G)
    (p : TraceOverlapPattern (Shapes ts)) :
    partiallyCenteredOverlapWeight d m group marked p =
      ∑ W : OverlapWickWitness p,
        if Disjoint marked (wickIsolatedCopies group W) then actualWickLabelFactor ts d m p else 0 := by
  classical
  have hslots : Fintype.card (FourierSlotOccurrence (Shapes ts))/2 = 2*∑ i, (ts i).cost := by
    rw [← Nat.card_eq_fintype_card,original_slot_card_eq_four_total_cost]
    omega
  unfold partiallyCenteredOverlapWeight partiallyCenteredOverlapMoment actualWickLabelFactor
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro W _
  rw [hslots]
  split_ifs <;> simp [← Finset.mul_sum]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
