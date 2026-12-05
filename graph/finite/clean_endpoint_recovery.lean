import graph.mp.weighted_binomial_bound
import Mathlib.Data.Nat.Choose.Bounds
import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Setoid.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.CardEmbedding
import graph.offdiag.schur.clean.reverse_stops

/-!
# Clean endpoint recovery

An actual retained neighbor determines its insertion gap.
-/

/-! ## `clean_endpoint_recovery` -/

section

/-! An actual retained neighbor determines its insertion gap. -/
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
theorem endpointIndex_eq_of_inserted_neighbor {n : ℕ} (p : Fin (n+1)) (e : Fin n) (t : Fin 2)
    (h : if t=0 then p.val+1=(p.succAbove e).val else p.val=(p.succAbove e).val+1) :
    p=endpointIndex e t:=by
  apply Fin.ext
  by_cases ht : t=0
  · rw [ite_eq_left ht] at h
    simp only [endpointIndex,ite_eq_left ht,Fin.val_castSucc]
    by_cases he : e.castSucc< p
    · rw [Fin.succAbove_of_castSucc_lt p e he] at h
      have he' : e.val< p.val:=he
      change p.val+1=e.val at h
      omega
    · rw [Fin.succAbove_of_le_castSucc p e (le_of_not_gt he)] at h
      change p.val+1=e.val+1 at h
      omega
  · rw [ite_eq_right ht] at h
    simp only [endpointIndex,ite_eq_right ht,Fin.val_succ]
    by_cases he : e.castSucc< p
    · rw [Fin.succAbove_of_castSucc_lt p e he] at h
      change p.val=e.val+1 at h
      exact h
    · rw [Fin.succAbove_of_le_castSucc p e (le_of_not_gt he)] at h
      have he' : p.val≤ e.val:=le_of_not_gt he
      change p.val=(e.val+1)+1 at h
      omega
end EllipsoidFitting.Graph.StationaryTwoWalkSource

end
