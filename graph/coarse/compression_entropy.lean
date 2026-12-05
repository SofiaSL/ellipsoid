import graph.semicircle.recurrence
import graph.lifted_inverse_energy_event
import graph.cut.partition
import graph.exceptional.zero
import graph.finite.exceptional_count
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.cycle_ownership
import graph.regular.wick_partition
import graph.square.endpoint_balance
import graph.overlap.wick_witness
import graph.wick.slot_color_relation_equiv
import graph.wick.matching_edge_chart
import Mathlib.Data.Sigma.Basic

/-!
# Compression entropy

This module collects the following parts, each in its own section:

- `primitives`
- `graph_bound`
- `compression_entropy`: Coarse physical compression entropy
-/

/-! ## `primitives` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph

namespace OriginalEstimatesProof

open Quantitative ProperRecursion VerticalRawEvaluation

theorem continuous_gramMatrix (d m : ℕ) :
    Continuous (gramMatrix : (Fin m → Fin d → ℝ) → Matrix (Fin m) (Fin m) ℝ) := by
  unfold gramMatrix
  fun_prop

@[fun_prop] theorem measurable_gramMatrix_inv_entry (d m : ℕ) (i j : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ => (gramMatrix v)⁻¹ i j) := by
  have hc := continuous_gramMatrix d m
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using
    hc.matrix_det.measurable.fun_inv.fun_mul
      (hc.matrix_adjugate.measurable.eval_matrix (i := i) (j := j))

end OriginalEstimatesProof
end EllipsoidFitting.Graph

end

/-! ## `compression_entropy` -/

section

/-!
# Coarse physical compression entropy

All component seeds, cut-root penalties and exceptional mates have polynomial
pool cost with an exponent linear in the total stored exceptional occurrences.
The factor two for each regular square class remains explicit, ready for the
actual aspect-ratio damping before the exceptional tags are summed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance coarseCompressionEntropyQuotientFintype
    {ι : Type*} [Finite ι] (r : Setoid ι) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
