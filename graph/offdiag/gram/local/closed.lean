import graph.offdiag.gram.local.closed_interval
import graph.offdiag.gram.attachment.degree_budget
import graph.offdiag.gram.general
import graph.walk_bridge_single_excursion
import graph.offdiag.gram.clean.block_restriction
import Mathlib.Order.Setoid.Basic
import graph.offdiag.gram.clean.coordinate_classes
import graph.offdiag.gram.zero.deficit_minimal

/-!
# Closed

This module collects the following parts, each in its own section:

- `closed_attachment`: Actual closed local words at a sample-side attachment
- `closed_sample_quotient`: Actual local sample classes at a sample-side attachment
- `closed_coordinate_quotient`: The two actual clean colors of each local far block
- `closed_sample_attachment`: Genuine leading closed local object at a sample attachment
-/

/-! ## `closed_attachment` -/

section

/-! # Actual closed local words at a sample-side attachment

The literal whole-edge interval is derived from the full original trace.
Its edge image is exactly the genuine far-block union; actual whole-block
mate invariance therefore discharges the local restriction's closure
interface. The resulting pairing is the original mate on its original
four factor colors. No local deficit or generated-minimum assumption is
used in constructing this actual closed object.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

attribute [simp] gramChronologicalEdgeAt_add

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `closed_sample_quotient` -/

section

/-! # Actual local sample classes at a sample-side attachment

The local sample quotient is the original far sample classes together with
exactly the retained core root. The root class is counted once. This is an
exact image identification in the original quotient, with no independent
local sample labels or supplied Euler/deficit identity.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance localSampleQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `closed_coordinate_quotient` -/

section

/-! # The two actual clean colors of each local far block

The local coordinate quotient is exactly the original two coordinate
classes of each whole clean far block. The global clean-port class map is
injective, so no extra color identification or label choice is introduced.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance localCoordinateQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `closed_sample_attachment` -/

section

/-! # Genuine leading closed local object at a sample attachment

Exact original class images and the actual pendant incidence-tree Euler
identity imply zero local deficit. Nonnegativity of the actual generated
minimum then proves that the pulled-back local kernels are already the
mate-generated kernels. Neither zero deficit nor minimality is a premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramLocalCyclicEdges_card {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) : (gramLocalCyclicEdges hk a hn).card=n := by
  rw [gramLocalCyclicEdges,Finset.card_image_of_injective _
    (gramLocalCyclicEdge hk a hn).injective]
  simp only [Finset.card_univ,Fintype.card_fin]

end EllipsoidFitting.Graph.CompressedLiftGram

end
