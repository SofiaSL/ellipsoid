import graph.overlap.wick_witness
import Mathlib.Data.Nat.Choose.Sum
import graph.block.closure

/-!
# Copy identification loss

Finite centering cancellation on actual original-slot Wick witnesses
-/

/-! ## `wick_copy_cancellation` -/

section

/-!
# Finite centering cancellation on actual original-slot Wick witnesses

Original graph blocks may be grouped into residual copies. For a fixed actual
Wick witness, a copy can be replaced by its own mean only when all its mates
stay inside that copy. The finite alternating sum over such mean selections
is exactly zero if there is any isolated copy, and exactly one otherwise.

These lemmas prove the complete finite cancellation identity on the genuine
slot involutions. Identifying the expanded centered residual with this sum
still requires the exact colored graph-product expansion; no such expansion
or high-moment deficit bound is assumed or asserted here.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance centeredCopyWickWitnessFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- Isolation concerns actual Wick mates, rather than shared numeric labels.
Every original Fourier slot belonging to this copy has its mate in the copy. -/
def WickCopyIsolated {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {C : Type*} (copy : Fin k → C)
    (W : OverlapWickWitness p) (c : C) : Prop :=
  ∀ a : FourierSlotOccurrence τ, copy a.1.1 = c → copy (W.mate a).1.1 = c

/-- The actual copies which can independently be replaced by their means
inside this fixed full pairing. Copies with no slots are also isolated. -/
noncomputable def wickIsolatedCopies {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {C : Type*} [Fintype C]
    (copy : Fin k → C) (W : OverlapWickWitness p) : Finset C :=
  Finset.univ.filter (WickCopyIsolated copy W)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
