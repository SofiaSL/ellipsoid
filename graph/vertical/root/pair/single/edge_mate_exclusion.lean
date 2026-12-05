import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.vertical.root.pair.full_no_leading_domain
import graph.multi.walk.gap_no_leading
import graph.stationary.source_leading_interval_hereditary

/-!
# Edge mate exclusion

A genuine self-contained one-edge Gram matching is a closed literal length-one interval. Original structural properness makes that interval leading, so the actual complete no-leading residual excludes
-/

/-! ## `edge_mate_exclusion` -/

section

/-! A genuine self-contained one-edge Gram matching is a closed literal
length-one interval. Original structural properness makes that interval
leading, so the actual complete no-leading residual excludes it. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite CompressedLiftGram StationaryGramSource.LeadingInterval
variable {F I : Type} [Fintype I]

def singleEdgeLocalSlot {n : ℕ} (e : Fin n) (u t : Fin 2) :
    GramWickSlot (singleEdgeSite e).length :=
  ⟨(⟨0, by rw [singleEdgeSite_length]; omega⟩,
    ⟨u.val + 2 * t.val, by have hu := u.isLt; have ht := t.isLt; omega⟩), 0⟩

theorem singleEdgeLocalSlot_cover {n : ℕ} (e : Fin n)
    (z : GramWickSlot (singleEdgeSite e).length) :
    ∃ u t : Fin 2, z = singleEdgeLocalSlot e u t := by
  rcases z with ⟨⟨j, v⟩, q⟩
  have hj : j.val = 0 := by
    have h : j.val < 1 := lt_of_lt_of_eq j.isLt (singleEdgeSite_length e)
    omega
  let u : Fin 2 := ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩
  let t : Fin 2 := ⟨v.val / 2, by have h := v.isLt; omega⟩
  refine ⟨u, t, ?_⟩
  have hf : (j, v) = (singleEdgeLocalSlot e u t).1 := by
    apply Prod.ext
    · exact Fin.ext hj
    · apply Fin.ext
      change v.val = v.val % 2 + 2 * (v.val / 2)
      omega
  exact Sigma.ext hf (heq_of_eq (Subsingleton.elim _ _))

omit [Fintype I] in
theorem singleEdgeLocalSlot_eval (r : F → ℕ) (l : I → ℕ) (a : Edge l) (u t : Fin 2) :
    OpenClean.intervalSlot r l a.1 (singleEdgeSite a.2) (singleEdgeLocalSlot a.2 u t) =
      gramSlot r l a u t := by
  rfl

omit [Fintype I] in
theorem singleEdge_closed_of_selfmates (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l) (a : Edge l)
    (hm : ∀ u t : Fin 2, P.val (gramSlot r l a u t) = gramSlot r l a u t.rev) :
    Closed (OpenClean.retainedDegree r l a.1) (singleEdgeSite a.2) (OpenClean.selfRaw r l a.1 P) := by
  apply (OpenClean.self_closed_iff r l a.1 P (singleEdgeSite a.2)).mpr
  intro z
  obtain ⟨u, t, rfl⟩ := singleEdgeLocalSlot_cover a.2 z
  refine ⟨singleEdgeLocalSlot a.2 u t.rev, ?_⟩
  rw [singleEdgeLocalSlot_eval, singleEdgeLocalSlot_eval, hm]
end EllipsoidFitting.Graph.MultiWalkSource

end
