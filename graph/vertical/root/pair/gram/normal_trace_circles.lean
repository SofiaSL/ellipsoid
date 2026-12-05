import graph.vertical.stem.row_depth_split
import graph.vertical.initial.entry_count
import graph.compressed.mp_inverse_identity
import graph.offdiag.gram.trace.wick
import graph.core.physical_circle

/-!
# Normal trace circles

Literal physical rows in the genuine source-plus-Gram walk
-/

/-! ## `rows` -/

section

/-! # Literal physical rows in the genuine source-plus-Gram walk

Free walk samples may repeat arbitrarily. The last position is the actual
marked source root. A source-row mate cannot remain in that PHYSICAL row;
it may lie in a different position of the same responded copy. Thus no
false source-injectivity assertion is made about the free transfer walk.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram

variable {B : Type*} {d m : ℕ}

def pathLabels {l d m : ℕ} (A : Fin (l+1)→ Fin m) (D : Fin l→ Fin d×Fin d) :
    GramTraceRawLabels l d m:=((fun e=>(A e.castSucc,A e.succ)),D)

abbrev SourceRowSlots (τ : FramedShape) (q : Fin τ.squares):=
  Σc : Fin (τ.interior+2),Fin (τ.edge q c)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
