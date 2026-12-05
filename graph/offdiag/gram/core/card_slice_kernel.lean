import graph.offdiag.gram.actual.marked_core_kernel
import graph.offdiag.gram.core.source_root_slices

/-! # The whole signed kernel on each actual source-cardinality slice

The genuine arbitrary-core family bijection and nonfree cyclic root
count identify the original slice at every length. Only after this exact
identity is the polynomial functional formed and its sums interchanged.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramRootedCoreSourceSlice_iff_zero_mem {q k : ℕ} [NeZero k]
    (A : GramMinimalConfiguration k) :
    GramRootedCoreSourceSlice q A ↔ GramCoreSourceCardSlice q A.1 ∧
      (0 : Fin k)∈gramIntrinsicCoreSourcePorts A.1 := by
  constructor
  · rintro ⟨hc,z,hz0,hz⟩
    have he : z=(0 : Fin k):=Fin.ext hz0
    exact ⟨hc,he ▸ hz⟩
  · rintro ⟨hc,hz⟩
    exact ⟨hc,0,rfl,hz⟩

noncomputable def gramActualCoreRootKernelFunctional {q : ℕ} (B : GramMinimalConfiguration q)
    (d m : ℕ) (p : ℝ[X]) : ℝ :=
  ∑k∈Finset.range (p.natDegree+1),(k : ℝ)*p.coeff k*
    PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℝ)^q*gramActualCoreDecorationSeries B d m)

end EllipsoidFitting.Graph.CompressedLiftGram
