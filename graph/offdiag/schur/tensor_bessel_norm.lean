import graph.offdiag.gram.ordered.gap_mp_series
import graph.mp.rescaled_tail_coefficient_bessel
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Prod
import graph.finite.paired
import graph.offdiag.gram.finite.window_remainder

/-!
# Tensor bessel norm

Cap-independent bounds for the literal independent-gap series in the original d,m Gaussian normalization. The clean-pair weight aγ and the original source polynomial are both retained exactly.
-/

/-! ## `independent_gap_bessel` -/

section

/-! Cap-independent bounds for the literal independent-gap series in
the original d,m Gaussian normalization. The clean-pair weight aγ and
the original source polynomial are both retained exactly. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteNoncrossing

theorem gramFiniteFeatureScale_eq_one_sub_inv {d : ℕ} (hd : 1< d) :
    gramFiniteFeatureScale d=1-(d : ℝ)⁻¹:=by
  rw [gramFiniteFeatureScale_eq_pair_scale hd]
  have hdR : (0 : ℝ)< d:=by exact_mod_cast (show 0< d by omega)
  field_simp [hdR.ne']

end EllipsoidFitting.Graph.CompressedLiftGram

end
