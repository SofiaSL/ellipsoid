import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Forall2
import Mathlib.Order.Setoid.Basic
import Mathlib.Logic.Equiv.Prod
import graph.stationary.two_walk_clean
import graph.offdiag.schur.two.walk
import Mathlib.Data.Fintype.CardEmbedding
import graph.multi.walk.open.clean

/-!
# Open clean restriction unique

The old original restriction depends only on the genuine upper word and the deleted positions. Different valid endpoint charts give the same restriction, so a reader may recover the true sorted outwar
-/

/-! ## `open_clean_restriction_unique` -/

section

/-! The old original restriction depends only on the genuine upper word
and the deleted positions. Different valid endpoint charts give the same
restriction, so a reader may recover the true sorted outward ends later. -/
open scoped Classical
namespace EllipsoidFitting.Graph
open InitialWrapHermite
namespace StationaryGramSource.OpenClean
variable {F : Type} {n : ℕ}
theorem rawEraseClean_eq_of_freshMates (r : F→ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side side' : Fin 2→ Fin 2) (π π' : Equiv.Perm (Fin 2)) (U : RawPairing r (n+2))
    (h : CleanFreshMates r L side π U) (h' : CleanFreshMates r L side' π' U) :
    rawEraseClean r L side π U h=rawEraseClean r L side' π' U h':=by
  apply Wick.Pairing.ext
  intro z
  apply Sum.inl.inj
  apply (cleanSlotEquiv r L).injective
  exact (rawEraseClean_old r L side π U h z).symm.trans
    (rawEraseClean_old r L side' π' U h' z)
end StationaryGramSource.OpenClean
namespace MultiWalkSource.OpenClean
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F I : Type} {n : ℕ}
theorem rawEraseClean_eq_of_freshMates (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (side side' : Fin 2→ Fin 2)
    (π π' : Equiv.Perm (Fin 2)) (U : MultiWalkSource.RawPairing r (setLength l b (n+2)))
    (h : StationaryGramSource.OpenClean.CleanFreshMates (retainedDegree r l b) L side π
      ((rawPairingEquiv r l b (n+2)).symm U))
    (h' : StationaryGramSource.OpenClean.CleanFreshMates (retainedDegree r l b) L side' π'
      ((rawPairingEquiv r l b (n+2)).symm U)) :
    rawEraseClean r l b L side π U h=rawEraseClean r l b L side' π' U h':=by
  exact congrArg (rawPairingEquiv r l b n)
    (StationaryGramSource.OpenClean.rawEraseClean_eq_of_freshMates (retainedDegree r l b) L
      side side' π π' ((rawPairingEquiv r l b (n+2)).symm U) h h')
end MultiWalkSource.OpenClean
end EllipsoidFitting.Graph

end
