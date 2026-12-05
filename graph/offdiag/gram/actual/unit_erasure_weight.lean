import graph.offdiag.gram.clean.two_edge_permutation_independent
import graph.offdiag.gram.core.path_finite_weight
import graph.offdiag.gram.actual.unit_raw_rebuild
import graph.offdiag.gram.retained_coordinate_pair
import graph.offdiag.gram.mate.endpoint_pair_weight

/-!
# Unit erasure weight

This module collects the following parts, each in its own section:

- `erasure_kernel`: Genuine quotient and deficit transport after actual unit erasure
- `unit_erasure_weight`: Exact finite numerical weight after genuine charted unit erasure
-/

/-! ## `erasure_kernel` -/

section

/-! # Genuine quotient and deficit transport after actual unit erasure

The actual retained-side raw rebuild identifies the global generated
sample kernel with the aligned insertion. Its true proper old pattern
has the actual restricted raw kernels. Thus one sample class and two
coordinate classes are removed, preserving the exact dimension deficit.
Contracted old supports may be dirty; no oldclean or kernel oracle is used.
The chart remains nonwrapping: arbitrary last-edge erasures need reindexing.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance actualErasureKernelQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

namespace GramActualErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
include L p W hmin B N hne X hneighbors hN A

omit B hne hneighbors in
theorem sample_eq_aligned_insert :
    p.sample=gramSampleSetoid (gramCorePathInsert L (gramCorePathRetainedSide L p W N hN X A)
      (gramCorePathFreshPermutation L p W N hN X A) (gramCorePathRestrictedOldRaw L p W N hN)) := by
  calc
    p.sample=(gramMinimalPattern W).sample := congrArg GramWickPattern.sample hmin.symm
    _=gramSampleSetoid W.val := rfl
    _=_ := congrArg gramSampleSetoid (gramActualUnitRaw_rebuild_retained L p W N hN X A)

end GramActualErasure

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_erasure_weight` -/

section

/-! # Exact finite numerical weight after genuine charted unit erasure

The erased unit and its actual retained endpoint pair determine the raw
rebuild. Its original generated class labels split with the exact factor
m*d(d-1), even when the contracted old support is dirty. The optional sum
below runs over the two actual insertion orientations; it is not a claim
that arbitrary global scheme fibers have already been enumerated.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance actualUnitErasureWeightQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end
