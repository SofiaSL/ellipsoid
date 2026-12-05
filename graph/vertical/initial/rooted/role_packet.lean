import graph.vertical.initial.fresh.internal_middle
import graph.vertical.initial.forced_trace_seed
import graph.vertical.initial.local.separator_geometry
import graph.vertical.initial.global.middle_bookkeeping
import graph.vertical.initial.rooted.trace_count
import graph.vertical.initial.rooted.weight_bound
import graph.vertical.initial.trace.moment
import graph.vertical.initial.root.skeleton_sample
import graph.vertical.initial.local.source
import graph.vertical.initial.alternating_cycle_geometry
import graph.unrestricted_wick_pairing_count
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import graph.exceptional.square_excess

/-!
# Role packet

The full marked rooted dimension deficit
-/

/-! ## `deficit_gap` -/

section

/-! # The full marked rooted dimension deficit

Each internal chronological copy contributes two units of local charge.
The two trace endpoints contribute one each. Exact middle-appearance
bookkeeping therefore gives the full q deficit for 2q actual marked copies.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open HorizontalSpaceSupport

theorem localCharge_ge_two_of_internal {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : Fin K) (hb0 : 0 < b.val) (hb1 : b.val+1 < K) : 2 ≤ localCharge p k b := by
  by_contra h
  have hsmall : localCharge p k b < 2 := by omega
  obtain ⟨hM,hcases⟩ := localCharge_lt_two_forces_exception p k W hK hshape hm b hsmall
  rcases hcases with ⟨hk0,hL,_⟩ | ⟨hk4,hL,_⟩
  · have hpos := weightedMiddle_pos_of_repeated_zero_loss_internal p k W b hk0 hL hb0 hb1
    omega
  · have hpos := weightedMiddle_pos_of_fresh_loss_one_internal p k W hshape hm b hk4 hL hb0 hb1
    omega

/-- The marked geometric gap holds for every original colored pairing,
including additional rooted identifications beyond its minimal quotient. -/
theorem copies_le_twice_dimensionDeficit {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (K : ℤ) ≤ 2*dimensionDeficit p := by
  have hsum := sum_charge_ge_twice_sub_two hK (localCharge p k)
    (localCharge_ge_one p k W hK hshape hm)
    (localCharge_ge_two_of_internal p k W hK hshape hm)
  have hidentity := dimensionDeficit_eq_sum_localCharge_of_pairing p k W hshape hm
  omega

/-- The full deficit for 2q actual marked source copies. No gap or rate
estimate is assumed in the hypotheses. -/
theorem dimensionDeficit_ge_traceOrder {q : ℕ} {τ : Fin (2*q) → FramedShape}
    (p : Pattern τ) (k : Fin (2*q) → Fin 5) (W : Pairing p k) (hq : 0 < q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (q : ℤ) ≤ dimensionDeficit p := by
  have hK : 1 < 2*q := by omega
  have h := copies_le_twice_dimensionDeficit p k W hK hshape hm
  push_cast at h
  omega

end EllipsoidFitting.Graph.InitialRootedWick

end
