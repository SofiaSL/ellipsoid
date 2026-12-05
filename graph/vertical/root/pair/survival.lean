import graph.root.pair_extension_sum
import graph.vertical.stem.row_depth_split
import graph.vertical.initial.entry_count
import graph.compressed.mp_inverse_identity

/-!
# Survival

The actual root-pair response after summing both new coordinates
-/

/-! ## `norm_response` -/

section

/-! # The actual root-pair response after summing both new coordinates

All original source rows, source-coordinate injections and coefficients
remain literal. Only the two higher-Hermite root coordinates have been
summed. Their signed factor is the exact complementary sample-norm
polynomial, including its finite exclusion constant.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open PairLinearization VerticalRepeatedRowSplit InitialWrapHermite

noncomputable def rootPairFreshScalar {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares+1) ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) : ℝ :=
  v (S 0) (c 0)*v (S 0) (c 1)*τ.toShape.labelingWeight v (Fin.Embedding.tail S) c

end EllipsoidFitting.Graph.VerticalRootPairWick

end
