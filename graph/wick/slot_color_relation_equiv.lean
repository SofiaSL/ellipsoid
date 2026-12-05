import graph.overlap.wick_witness
import graph.exceptional.zero
import graph.overlap.wick_global_pairing

/-!
# Slot color relation equiv

Reconstruction from actual slot mates and exceptional restricted partitions
-/

/-! ## `pattern_reconstruction` -/

section

/-!
# Reconstruction from actual slot mates and exceptional restricted partitions

Nonisolated vertex occurrences have an incident Fourier slot. Its actual Wick
mate belongs to the same vertex class in another block. Outside the stored
exceptional occurrence set, this forces exactly two occurrences, whose entire
relation is therefore determined by that mate. Exceptional relations are kept
as actual restricted setoids, rather than arbitrary assumed decoders.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance wickReconstructionQuotientFintype
    {ι : Type*} [Finite ι] (r : Setoid ι) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev PatternWickWitness {k : ℕ} (τ : Fin k → BipartiteShape) :=
  Σ p : TraceOverlapPattern τ, OverlapWickWitness p

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
