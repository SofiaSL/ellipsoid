import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.linear.interval_maximal
import graph.vertical.root.pair.chronological
import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.pointed_label_gluing
import graph.wick.copy_partition
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.fresh.sample_restriction
import graph.vertical.root.pair.generated.continuation_ledger
import graph.offdiag.gram.one_edge_loop
import graph.vertical.root.pair.deleted.row_paths
import graph.finite.gap_interleaving

/-!
# Gap

This module collects the following parts, each in its own section:

- `gap_source_positions`: The native source map built from the actual forest is exactly the original retained-position map. Its positions are derived from the computed gap words and the proved chronological prefix identity.
- `gap_inserted_mates`: Every declared local word of an independent native array acts on its literal original inserted Gram slots. The affine positions and the mate transport are computed from the decoder and its true lookup
-/

/-! ## `gap_source_positions` -/

section

/-! The native source map built from the actual forest is exactly the
original retained-position map. Its positions are derived from the
computed gap words and the proved chronological prefix identity. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar
namespace FreeInterval

noncomputable def independentLeadingGapPrefix (r n : ℕ) (C : IndependentLeadingGapArray r n) (x : ℕ) : ℕ :=
  ∑i : Fin r,if i.val< x then (independentLeadingGapLookup C i).1 else 0

theorem independentLeadingGapPrefix_succ_of_le (r n : ℕ)
    (C : IndependentLeadingGapArray (r+1) n) (x : ℕ) (hx : x ≤ r) :
    independentLeadingGapPrefix (r+1) n C x=
      independentLeadingGapPrefix r (n-C.1.val) C.2.2 x := by
  have ht : (∑i : Fin r,if i.val< x then (independentLeadingGapLookup C i.castSucc).1 else 0)=
      ∑i : Fin r,if i.val< x then (independentLeadingGapLookup C.2.2 i).1 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun W : Σt : ℕ,GramRootedLeadingWord t => if i.val< x then W.1 else 0)
      (independentLeadingGapLookup_castSucc C i)
  have hl : (if (Fin.last r).val< x then (independentLeadingGapLookup C (Fin.last r)).1 else 0)=0 :=
    ite_eq_right (by change ¬r< x;omega)
  calc
    independentLeadingGapPrefix (r+1) n C x=
        (∑i : Fin r,if i.val< x then (independentLeadingGapLookup C i.castSucc).1 else 0)+
          (if (Fin.last r).val< x then (independentLeadingGapLookup C (Fin.last r)).1 else 0) :=
      Fin.sum_univ_castSucc _
    _=(∑i : Fin r,if i.val< x then (independentLeadingGapLookup C.2.2 i).1 else 0)+0 :=
      congrArg₂ (fun a b : ℕ => a+b) ht hl
    _=independentLeadingGapPrefix r (n-C.1.val) C.2.2 x := Nat.add_zero _

theorem independentLeadingGapSourceMap_eq_prefix (r n : ℕ) (C : IndependentLeadingGapArray r n)
    (x : ℕ) (hx : x ≤ r) :
    gramOrderedGapArraySourceMap r n (gramRestrictedGapArrayEmbed r n (fun _ => false) C) x=
      x+independentLeadingGapPrefix r n C x := by
  induction r generalizing n x with
  | zero =>
    cases n with
    | zero => simp [gramOrderedGapArraySourceMap,independentLeadingGapPrefix]
    | succ n => exact Empty.elim C
  | succ r ih =>
    by_cases hrx : x ≤ r
    · have hs : gramSourceAfterShift r C.1.val x=x := by
        simp only [gramSourceAfterShift,ite_eq_left hrx]
      have hstep :
          gramOrderedGapArraySourceMap (r+1) n
              (gramRestrictedGapArrayEmbed (r+1) n (fun _ => false) C) x=
            gramOrderedGapArraySourceMap r (n-C.1.val)
              (gramRestrictedGapArrayEmbed r (n-C.1.val) (fun _ => false) C.2.2) x := by
        change gramOrderedGapArraySourceMap r (n-C.1.val)
          (gramRestrictedGapArrayEmbed r (n-C.1.val) (fun _ => false) C.2.2)
          (gramSourceAfterShift r C.1.val x)=_
        exact congrArg (gramOrderedGapArraySourceMap r (n-C.1.val)
          (gramRestrictedGapArrayEmbed r (n-C.1.val) (fun _ => false) C.2.2)) hs
      exact hstep.trans ((ih (n-C.1.val) C.2.2 x hrx).trans
        (congrArg (fun a : ℕ => x+a) (independentLeadingGapPrefix_succ_of_le r n C x hrx).symm))
    · have hxr : r+1 ≤ x := by omega
      have hp : independentLeadingGapPrefix (r+1) n C x=n := by
        calc
          independentLeadingGapPrefix (r+1) n C x=
              ∑i : Fin (r+1),(independentLeadingGapLookup C i).1 := by
            apply Finset.sum_congr rfl
            intro i _
            exact ite_eq_left (by have hi:=i.isLt;omega)
          _=n := independentLeadingGapLookup_sum C
      exact (gramOrderedGapArraySourceMap_above (r+1) n
        (gramRestrictedGapArrayEmbed (r+1) n (fun _ => false) C) x hxr).trans
          (congrArg (fun a : ℕ => x+a) hp.symm)

end FreeInterval
variable {B : Type*} [Fintype B]

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `gap_inserted_mates` -/

section

/-! Every declared local word of an independent native array acts on its
literal original inserted Gram slots. The affine positions and the mate
transport are computed from the decoder and its true lookup. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar
variable {B : Type*} [Fintype B]
namespace FreeInterval

def rootedLeadingMate : (t : ℕ) → GramRootedLeadingWord t → GramWickSlot t → GramWickSlot t
  | 0,_,z => Fin.elim0 z.1.1
  | _+1,C,z => (gramMinimalConfigurationRaw C.val).val z

theorem independentLeadingGapPrefix_eq_gapPrefix (r n : ℕ) (C : IndependentLeadingGapArray r n) (x : ℕ) :
    independentLeadingGapPrefix r n C x=
      FiniteGapInterleaving.gapPrefix (fun j => (independentLeadingGapLookup C j).1) x := by
  simp only [independentLeadingGapPrefix,FiniteGapInterleaving.gapPrefix,Finset.sum_filter]

theorem independentLeadingGapPrefix_last (r n : ℕ) (C : IndependentLeadingGapArray (r+1) n) :
    independentLeadingGapPrefix (r+1) n C r=n-C.1.val := by
  have hp:=independentLeadingGapSourceMap_eq_prefix (r+1) n C r (Nat.le_succ r)
  have hl:=gramOrderedGapArraySourceMap_last r n
    (gramRestrictedGapArrayEmbed (r+1) n (fun _ => false) C)
  change gramOrderedGapArraySourceMap (r+1) n
    (gramRestrictedGapArrayEmbed (r+1) n (fun _ => false) C) r=r+(n-C.1.val) at hl
  exact Nat.add_left_cancel (hp.symm.trans hl)

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
