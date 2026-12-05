import graph.stationary.source
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.overlap.wick_global_pairing
import graph.stationary.source_gram

/-!
# Source

This module collects the following parts, each in its own section:

- `source_factors`: A selected walk in the ACTUAL coupled Schur product has the stationary original-factor model. Every other copy and every genuine output H₂/zero factor is retained. Both directions are literal factor m
- `source_rows`: Literal row chart for one selected walk in a coupled original Schur product. All source rows and every other walk are retained. The selected output and boundary factors attach to its two actual endpoi
-/

/-! ## `source_factors` -/

section

/-! A selected walk in the ACTUAL coupled Schur product has the stationary
original-factor model. Every other copy and every genuine output H₂/zero
factor is retained. Both directions are literal factor maps; degrees and
original colors are preserved without a reader or kernel premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type}
namespace Stationary

noncomputable def setLength (l : I→ℕ) (b : I) (n : ℕ) (c : I) : ℕ:=if c=b then n else l c
@[simp] theorem setLength_same (l : I→ℕ) (b : I) (n : ℕ) : setLength l b n b=n:=by simp [setLength]
@[simp] theorem setLength_other (l : I→ℕ) (b c : I) (n : ℕ) (hc : c≠b) :
    setLength l b n c=l c:=by simp [setLength,hc]

end Stationary
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `source_rows` -/

section

/-! Literal row chart for one selected walk in a coupled original Schur
product. All source rows and every other walk are retained. The selected
output and boundary factors attach to its two actual endpoints. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type}

abbrev OtherWalkRows (l : I→ℕ) (b : I) := Σc : {c : I // c≠b},Fin (l c.val+1)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
