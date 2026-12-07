import graph.finite.strip
import graph.offdiag.gram.numeric.dirty_step_metadata

/-! # A genuine clean-or-dirty local strip equivalence

The actual original edge determines the branch. Restriction to the
preserved least-label predicate turns each real enabled/long primitive
into a scheduled unit step; complementary literal statuses are then
combined. Neither a branch symbol nor a cyclic chart is stored.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {N : ℕ} (r i : Fin N)

private theorem cleanStep_source_iff (X : GramNumericStripState N r) :
    (X.allowed i ∧ X.clean i) ↔
      (gramCleanStepKind.StepEnabled i X ∧ X.representative i = i) := by
  rw [X.cleanStepEnabled_iff]
  change ((X.representative i = i ∧ 2 < X.physicalLength i) ∧ X.clean i) ↔ _
  tauto

private theorem cleanStep_target_iff (X : GramNumericStripState N r) :
    (gramCleanStepKind.StepLong i X ∧ X.representative i = i) ↔
      (0 < X.unit i ∧ X.clean i) := by
  rw [X.cleanStepLong_iff,X.unit_pos_iff]
  tauto

private theorem dirtyStep_source_iff (X : GramNumericStripState N r) :
    (X.allowed i ∧ ¬ X.clean i) ↔
      (gramDirtyStepKind.StepEnabled i X ∧ X.representative i = i) := by
  rw [X.dirtyStepEnabled_iff]
  change ((X.representative i = i ∧ 2 < X.physicalLength i) ∧ ¬ X.clean i) ↔ _
  tauto

private theorem dirtyStep_target_iff (X : GramNumericStripState N r) :
    (gramDirtyStepKind.StepLong i X ∧ X.representative i = i) ↔
      (0 < X.unit i ∧ ¬ X.clean i) := by
  rw [X.dirtyStepLong_iff,X.unit_pos_iff]
  tauto

/-- A step kind restricted to a status `S` of the active label: its enabled states with a least
active label are the allowed states with status `S`, and its long ones the states with a positive
unit there. -/
noncomputable def gramNumericScheduledStepEquiv (K : GramNumericStepKind)
    (S : GramNumericStripState N r → Prop)
    (hsrc : ∀ X, (X.allowed i ∧ S X) ↔ (K.StepEnabled i X ∧ X.representative i = i))
    (htgt : ∀ X, (K.StepLong i X ∧ X.representative i = i) ↔ (0 < X.unit i ∧ S X)) :
    (Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i ∧ S X}) ≃
      {X : GramNumericStripState N r // 0 < X.unit i ∧ S X} :=
  FiniteStripLocal.refinementCongr (K.StepEnabled i) (K.StepLong i)
    (fun X => X.representative i = i) (fun X => X.allowed i ∧ S X) (fun X => 0 < X.unit i ∧ S X)
    (K.stripStepEquiv r i)
    (fun u => Iff.of_eq (congrArg (· = i) (K.stripStepRead_representative r i u i))) hsrc htgt

theorem gramNumericScheduledStepEquiv_val (K : GramNumericStepKind)
    (S : GramNumericStripState N r → Prop)
    (hsrc : ∀ X, (X.allowed i ∧ S X) ↔ (K.StepEnabled i X ∧ X.representative i = i))
    (htgt : ∀ X, (K.StepLong i X ∧ X.representative i = i) ↔ (0 < X.unit i ∧ S X))
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i ∧ S X}) :
    (gramNumericScheduledStepEquiv r i K S hsrc htgt u).val =
      (K.stripStepRead r i (u.1, ⟨u.2.val, ((hsrc u.2.val).mp u.2.property).1⟩)).val :=
  FiniteStripLocal.refinementCongr_val (K.StepEnabled i) (K.StepLong i)
    (fun X : GramNumericStripState N r => X.representative i = i)
    (fun X => X.allowed i ∧ S X) (fun X => 0 < X.unit i ∧ S X) (K.stripStepEquiv r i)
    (fun v => Iff.of_eq (congrArg (· = i) (K.stripStepRead_representative r i v i))) hsrc htgt u

noncomputable def gramNumericActualStripStepEquiv :
    (Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) ≃
      {X : GramNumericStripState N r // 0 < X.unit i} :=
  FiniteStripLocal.casesEquiv (fun X : GramNumericStripState N r => X.allowed i) (fun X => 0 < X.unit i)
    (fun X => X.clean i)
    (gramNumericScheduledStepEquiv r i gramCleanStepKind _ (cleanStep_source_iff r i) (cleanStep_target_iff r i))
    (gramNumericScheduledStepEquiv r i gramDirtyStepKind _ (dirtyStep_source_iff r i) (dirtyStep_target_iff r i))

theorem gramNumericActualStripStepEquiv_val_clean
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i})
    (hc : u.2.val.clean i) :
    (gramNumericActualStripStepEquiv r i u).val =
      (gramCleanStepKind.stripStepRead r i
        (u.1,⟨u.2.val,(u.2.val.cleanStepEnabled_iff i).mpr ⟨hc,u.2.property.2⟩⟩)).val :=
  (FiniteStripLocal.casesEquiv_val_pos
    (fun X : GramNumericStripState N r => X.allowed i) (fun X => 0 < X.unit i)
    (fun X => X.clean i) _ _ u hc).trans
      (gramNumericScheduledStepEquiv_val r i gramCleanStepKind _ (cleanStep_source_iff r i) (cleanStep_target_iff r i) (u.1,⟨u.2.val,u.2.property,hc⟩))

theorem gramNumericActualStripStepEquiv_val_dirty
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i})
    (hc : ¬ u.2.val.clean i) :
    (gramNumericActualStripStepEquiv r i u).val =
      (gramDirtyStepKind.stripStepRead r i
        (u.1,⟨u.2.val,(u.2.val.dirtyStepEnabled_iff i).mpr ⟨hc,u.2.property.2⟩⟩)).val :=
  (FiniteStripLocal.casesEquiv_val_neg
    (fun X : GramNumericStripState N r => X.allowed i) (fun X => 0 < X.unit i)
    (fun X => X.clean i) _ _ u hc).trans
      (gramNumericScheduledStepEquiv_val r i gramDirtyStepKind _ (dirtyStep_source_iff r i) (dirtyStep_target_iff r i) (u.1,⟨u.2.val,u.2.property,hc⟩))

/-- The combined step is a step of one of the two kinds, on the same state and orientation. -/
theorem gramNumericActualStripStepEquiv_val_cases
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) :
    ∃ (K : GramNumericStepKind) (v : K.StepInput r i), v.2.val = u.2.val ∧
      (gramNumericActualStripStepEquiv r i u).val = (K.stripStepRead r i v).val := by
  by_cases hc : u.2.val.clean i
  · exact ⟨_, _, rfl, gramNumericActualStripStepEquiv_val_clean r i u hc⟩
  · exact ⟨_, _, rfl, gramNumericActualStripStepEquiv_val_dirty r i u hc⟩

theorem gramNumericActualStripStepEquiv_unit
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) (j : Fin N) :
    (gramNumericActualStripStepEquiv r i u).val.unit j =
      u.2.val.unit j + if i=j then 1 else 0 := by
  obtain ⟨K, v, hv, he⟩ := gramNumericActualStripStepEquiv_val_cases r i u
  rw [he, K.stripStepRead_unit r i v j (hv ▸ u.2.property.1), hv]

theorem gramNumericActualStripStepEquiv_allowed_iff
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) (j : Fin N) :
    (gramNumericActualStripStepEquiv r i u).val.allowed j ↔ u.2.val.allowed j := by
  obtain ⟨K, v, hv, he⟩ := gramNumericActualStripStepEquiv_val_cases r i u
  rw [he, ← hv]
  exact K.stripStepRead_allowed_iff r i v j

theorem gramNumericActualStripStepEquiv_clean_iff
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) (j : Fin N) :
    (gramNumericActualStripStepEquiv r i u).val.clean j ↔ u.2.val.clean j := by
  obtain ⟨K, v, hv, he⟩ := gramNumericActualStripStepEquiv_val_cases r i u
  rw [he, ← hv]
  exact K.stripStepRead_clean_iff r i v j

theorem gramNumericActualStripStepEquiv_deficit
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) :
    (gramNumericActualStripStepEquiv r i u).val.deficit = u.2.val.deficit := by
  obtain ⟨K, v, hv, he⟩ := gramNumericActualStripStepEquiv_val_cases r i u
  rw [he, ← hv]
  exact K.stripStepRead_deficit r i v

end
end EllipsoidFitting.Graph.CompressedLiftGram
