import graph.vertical.initial.row.deficit

/-! # Actual numerical sample-row deficit for mixed initial sectors

The row occurrences retain each original source square and a separate new
root. Every used sample occurs at least twice. Repeated-root copies supply
an additional charge, established using their actual external Wick mates.
No weighted circle deficit or norm estimate is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapSurvival
open InitialWrapHermite HorizontalSpaceSupport

variable {B : Type*} {d m : ℕ}

/-- Only sector0 copies carry the repeated-sample charge. -/
abbrev RepeatedCopy (k : B → Fin 5) := {b : B // k b=0}

/-- Every fresh marked sector has a positive root factor with an actual
mate in another copy. The original Hermite colors remain distinct. -/
theorem fresh_marked_external_root_factor (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : B) (hk : k b ≠ 0) (hij : i b ≠ j b)
    (hmarked : Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b)) :
    ∃ u : Fin 4,ExternalRootFactor τ k a s c i j W b u := by
  by_cases hfour : k b=4
  · obtain ⟨u,v,_,hu,_⟩ := otherFresh_two_external_root_factors
      τ k a s c i j W b hfour hij hmarked
    exact ⟨u,hu⟩
  · have hfresh : a b ∉ Set.range (s b) := by
      have hm : a b ∉ Set.range (s b) ∧
          FreshBoundaryPairContractions.boundaryPairMatch (τ b) (c b) (i b) (j b) := by
        simpa only [Marked,hk,ite_false,hfour] using hmarked
      exact hm.1
    have hhigher : k b=1 ∨ k b=2 ∨ k b=3 := by
      have hzero : (k b).val ≠ 0 := fun h => hk (Fin.ext h)
      have hfour' : (k b).val ≠ 4 := fun h => hfour (Fin.ext h)
      have hlt : (k b).val < 5 := (k b).isLt
      have hv : (k b).val=1 ∨ (k b).val=2 ∨ (k b).val=3 := by omega
      exact hv.elim (fun h => Or.inl (Fin.ext h))
        (fun h => h.elim (fun h => Or.inr (Or.inl (Fin.ext h)))
          (fun h => Or.inr (Or.inr (Fin.ext h))))
    obtain ⟨u,hu⟩ : ∃ u : Fin 4,0 < extraDegree (k b) u := by
      rcases hhigher with h | h | h
      · exact ⟨0,by simp [extraDegree,h]⟩
      · exact ⟨0,by simp [extraDegree,h]⟩
      · exact ⟨1,by simp [extraDegree,h]⟩
    exact ⟨u,⟨⟨0,hu⟩,higher_fresh_root_mates_external
      τ k a s c i j W b hhigher hfresh hij u hu ⟨0,hu⟩⟩⟩

end EllipsoidFitting.Graph.InitialWrapSurvival
