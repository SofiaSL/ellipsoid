import graph.multi.walk.clean.marked_gap
import graph.multi.walk.clean.marked_skeleton_run_bound
import graph.mp.long_cap_label_room
import graph.unrestricted_wick_pairing_count

/-!
# Marked gap long cap base room

This module collects the following parts, each in its own section:

- `bounded_skeleton_terminal_hit_sum`: Complete actual terminal/hit regrouping of the bounded skeleton family. Both bounds and finiteness are derived from the literal original profile and zero-gap embedding; no independent terminal alphabe
- `marked_gap_long_cap_base_room`: The actual logarithmic inverse cutoff fits the finite-feature base reserve uniformly in every original source budget. The trace order and auxiliary cap are both retained; their product is paid by dime
-/

/-! ## `bounded_skeleton_terminal_hit_sum` -/

section

/-! Complete actual terminal/hit regrouping of the bounded skeleton
family. Both bounds and finiteness are derived from the literal original
profile and zero-gap embedding; no independent terminal alphabet or
cardinality assumption is supplied. Arbitrary signed sums are preserved. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {n : ℕ}

abbrev BoundedMarkedGapTerminal (r : F→ℕ) (α : F→ Attachment R I) (n M : ℕ) :=
  {T : MarkedGapTerminal r α n // ∀b,T.val.length b ≤ M}

omit [Fintype F] in
/-- Zero gaps and no marked letters retain the SAME original terminal.
The profile is exactly its original length array. -/
noncomputable def boundedTerminalZeroSkeleton (M : ℕ)
    (T : BoundedMarkedGapTerminal r α n M) : BoundedMarkedGapSkeleton r α n M :=
  ⟨(T.val,fun _=>(0,[])),by
    intro b
    simpa only [markedGapSkeletonProfile,MarkedWordGaps.orientationLetterCount_eq,
      List.length_nil,List.sum_nil,zero_add,Nat.mul_zero,Finset.sum_const_zero,Nat.add_zero]
      using T.property b⟩

omit [Fintype F] in
theorem boundedTerminalZeroSkeleton_injective (M : ℕ) :
    Function.Injective (boundedTerminalZeroSkeleton (r:=r) (α:=α) (n:=n) M) := by
  intro T U he
  apply Subtype.ext
  exact congrArg (fun s : BoundedMarkedGapSkeleton r α n M=>s.val.1) he

instance boundedMarkedGapTerminal_finite (M : ℕ) :
    Finite (BoundedMarkedGapTerminal r α n M) :=
  Finite.of_injective (boundedTerminalZeroSkeleton M) (boundedTerminalZeroSkeleton_injective M)

noncomputable local instance boundedTerminalHitSumTerminalFintype (M : ℕ) :
    Fintype (BoundedMarkedGapTerminal r α n M):=Fintype.ofFinite _
noncomputable local instance boundedTerminalHitSumSkeletonFintype (M : ℕ) :
    Fintype (BoundedMarkedGapSkeleton r α n M):=Fintype.ofFinite _
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_gap_long_cap_base_room` -/

section

/-! The actual logarithmic inverse cutoff fits the finite-feature base
reserve uniformly in every original source budget. The trace order and
auxiliary cap are both retained; their product is paid by dimension. -/
open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.MPInverse
open Quantitative

theorem mpLongInverseCap_le_log_multiple_of_budget {κ : ℝ} (hκ : 0 ≤ κ)
    {d N Dv : ℕ} (hlog : 1 ≤ Real.log (d : ℝ))
    (hbudget : ((Dv+3*N+7 : ℕ) : ℝ) ≤ Real.log (d : ℝ)) :
    (mpLongInverseCap κ d N : ℝ) ≤ (κ+2)*Real.log (d : ℝ) := by
  have hlog0 : 0 ≤ Real.log (d : ℝ):=by linarith
  have hceil : (Nat.ceil (κ*Real.log (d : ℝ)) : ℝ) ≤ κ*Real.log (d : ℝ)+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hκ hlog0)).le
  have hN : (N : ℝ) ≤ Real.log (d : ℝ) := by
    push_cast at hbudget
    nlinarith [(Nat.cast_nonneg Dv : (0 : ℝ) ≤ Dv),(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hmax : mpLongInverseCap κ d N ≤ N+Nat.ceil (κ*Real.log (d : ℝ)) := by
    dsimp only [mpLongInverseCap]
    omega
  have hmaxR : (mpLongInverseCap κ d N : ℝ) ≤
      (N : ℝ)+(Nat.ceil (κ*Real.log (d : ℝ)) : ℝ) := by exact_mod_cast hmax
  nlinarith

end EllipsoidFitting.Graph.MPInverse

end
