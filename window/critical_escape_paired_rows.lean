import window.critical_escape_boundary_incidence

/-! # Trace-neighbor pins in profiles with triple exceptional classes

Two adjacent heads cannot both carry just one exceptional label when every
exceptional label belongs to three groups. Their trace join forces a pin
shared by both heads, and their respective head-tail joins force that same
pin to belong to both tails. Consequently the cubic head moments recover
at least six pin powers in a triple profile. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins

private noncomputable def incidentPins {r c : ℕ} (M : PinMembership r c) (u : ProfileGroup) :
    Finset (Fin r ⊕ Fin c) :=
  (Finset.univ.filter (fun a => u ∈ M.rows a)).disjSum (Finset.univ.filter (fun b => u ∈ M.cols b))

private theorem incidentPins_card {r c : ℕ} (M : PinMembership r c) (u : ProfileGroup) :
    (incidentPins M u).card = rowCount M u + colCount M u := by
  simp [incidentPins,rowCount,colCount,PinMembership.Rows,PinMembership.Cols,Fintype.card_subtype]

private theorem incidentPins_mem {r c : ℕ} (M : PinMembership r c) (u : ProfileGroup) (a : Fin r ⊕ Fin c) :
    a ∈ incidentPins M u ↔ u ∈ a.elim M.rows M.cols := by
  cases a <;> simp [incidentPins]

private theorem share_pin_iff {r c : ℕ} (M : PinMembership r c) (u v : ProfileGroup) :
    ShareNativePin M u v ↔ ∃ a, a ∈ incidentPins M u ∧ a ∈ incidentPins M v := by
  simp only [incidentPins_mem]
  constructor
  · rintro (⟨a,h⟩|⟨a,h⟩)
    · exact ⟨.inl a,h⟩
    · exact ⟨.inr a,h⟩
  · rintro ⟨a|a,h⟩
    · exact Or.inl ⟨a,h⟩
    · exact Or.inr ⟨a,h⟩

open private inner_traceJoin outer_traceJoin from window.critical_escape_boundary_incidence

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} {C : Fin 4 → Bool}
variable {p : TraceOverlapPattern (Shapes ts)}

private theorem head_savings {r c : ℕ} (M : PinMembership r c) :
    (∑i : Fin 4, min 3 (rowCount M (i,true) + colCount M (i,true))) +
      profileIncidencesWithHeads 3 M = profileIncidences M := by
  let count (u : ProfileGroup) := rowCount M u + colCount M u
  let saved (u : ProfileGroup) := if u.2 then min 3 (count u) else 0
  have heq (u : ProfileGroup) : saved u + groupIncidencePower 3 u (count u) = count u := by
    obtain ⟨i,b⟩ := u
    cases b <;> simp [saved,groupIncidencePower]; omega
  have hsum : (∑u,saved u) + profileIncidencesWithHeads 3 M = profileIncidences M :=
    Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl (fun u _ => heq u))
  rw [Fintype.sum_prod_type] at hsum
  simpa only [saved,count,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,add_zero] using hsum

/-- If two neighboring heads have just one pin each, the same pin must occur
in all four head and tail groups of the two copies. -/
private theorem single_head_quartet (h : recoveredPatternSector ts C (alternatingFlip 2) p)
    (W : OverlapWickWitness p) (i j : Fin 4) (hij : i ≠ j) (hn : nextIndex i=j)
    (hi : alternatingFlip 2 i=true) (hj : alternatingFlip 2 j=false)
    (hli : (incidentPins (nativePinMembership (p:=p) (alternatingFlip 2)) (i,true)).card ≤ 1)
    (hlj : (incidentPins (nativePinMembership (p:=p) (alternatingFlip 2)) (j,true)).card ≤ 1) :
    let M := nativePinMembership (p:=p) (alternatingFlip 2)
    ∃ a, ({(i,true),(j,true),(i,false),(j,false)} : Finset ProfileGroup) ⊆ Sum.elim M.rows M.cols a := by
  let flip := alternatingFlip 2
  let M := nativePinMembership (p:=p) flip
  have inner (j : Fin 4) : ShareNativePin M (j,true) (j,false) := by
    obtain ⟨x,hf,ht⟩ := inner_traceJoin p flip j
    exact shareNativePin_of_neighbor h W _ _ (by simp) ⟨.inr x,ht⟩ hf (native_group_has_pin h W _)
  obtain ⟨x,ha,hb⟩ := outer_traceJoin p flip i
  change (i,alternatingFlip 2 i) ∈ _ at ha
  change (nextIndex i,!(alternatingFlip 2 (nextIndex i))) ∈ _ at hb
  rw [hi] at ha
  rw [hn,hj] at hb
  have shared : ShareNativePin M (i,true) (j,true) := shareNativePin_of_neighbor h W (i,true) (j,true)
    (fun he => hij (congrArg Prod.fst he)) ⟨.inr x,ha⟩ hb (native_group_has_pin h W _)
  obtain ⟨a,hai,haj⟩ := (share_pin_iff ..).mp shared
  obtain ⟨b,hbi,hbt⟩ := (share_pin_iff ..).mp (inner i)
  obtain ⟨c,hcj,hct⟩ := (share_pin_iff ..).mp (inner j)
  have hab := (Finset.card_le_one_iff.mp hli) hai hbi
  have hac := (Finset.card_le_one_iff.mp hlj) haj hcj
  subst b; subst c
  have hsub : ({(i,true),(j,true),(i,false),(j,false)} : Finset ProfileGroup) ⊆ a.elim M.rows M.cols :=
    Finset.insert_subset ((incidentPins_mem ..).mp hai) (Finset.insert_subset ((incidentPins_mem ..).mp haj)
      (Finset.insert_subset ((incidentPins_mem ..).mp hbt) (Finset.singleton_subset_iff.mpr ((incidentPins_mem ..).mp hct))))
  exact ⟨a,hsub⟩

/-- The two adjacent pairs of heads each pay at least three pin powers in total
when all exceptional columns and rows are triples. -/
theorem triple_heads_recover_six (h : recoveredPatternSector ts C (alternatingFlip 2) p) (W : OverlapWickWitness p)
    (hrows : ∀a,((nativePinMembership (p:=p) (alternatingFlip 2)).rows a).card ≤ 3)
    (hcols : ∀a,((nativePinMembership (p:=p) (alternatingFlip 2)).cols a).card ≤ 3) :
    6 + profileIncidencesWithHeads 3 (nativePinMembership (p:=p) (alternatingFlip 2)) ≤
      profileIncidences (nativePinMembership (p:=p) (alternatingFlip 2)) := by
  let flip := alternatingFlip 2
  let M := nativePinMembership (p:=p) flip
  let count (u : ProfileGroup) := rowCount M u + colCount M u
  have hp (i : Fin 4) : 1 ≤ count (i,true) := native_group_has_pin h W _
  have outer (i j : Fin 4) (hn : nextIndex i = j) (hi : flip i = true) (hj : flip j = false) (hij : i ≠ j) :
      2 ≤ count (i,true) ∨ 2 ≤ count (j,true) := by
    by_contra! hnons
    have hli : (incidentPins M (i,true)).card ≤ 1 := by rw [incidentPins_card]; exact Nat.le_of_lt_succ hnons.1
    have hlj : (incidentPins M (j,true)).card ≤ 1 := by rw [incidentPins_card]; exact Nat.le_of_lt_succ hnons.2
    obtain ⟨a,hsub⟩ := single_head_quartet h W i j hij hn hi hj hli hlj
    have hle : (a.elim M.rows M.cols).card ≤ 3 := by
      cases a with
      | inl a => exact hrows a
      | inr a => exact hcols a
    have hk := Finset.card_le_card hsub
    simp only [show ({(i,true),(j,true),(i,false),(j,false)} : Finset ProfileGroup).card=4 by simp [hij]] at hk
    exact Nat.not_succ_le_self 3 (hk.trans hle)
  have hp12 := outer 1 2 (by decide) (by decide) (by decide) (by decide)
  have hp30 := outer 3 0 (by decide) (by decide) (by decide) (by decide)
  have hsum := head_savings M
  change (∑i, min 3 (count (i,true))) + profileIncidencesWithHeads 3 M = profileIncidences M at hsum
  rw [Fin.sum_univ_four] at hsum
  change _ + profileIncidencesWithHeads 3 M ≤ profileIncidences M
  have := hp 0; have := hp 1; have := hp 2; have := hp 3
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision
  OriginalEstimatesProof.CorePhysical HorizontalPins
open private incidence_sum from window.critical_profile_placement_mass

private theorem sum_card_triples {n : ℕ} (A : Fin n → Finset ProfileGroup) (hA : ∀i, 3 ≤ (A i).card)
    (he : (∑i,(A i).card) = 3*n) : ∀i,(A i).card ≤ 3 := by
  have hsum := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun j _ => Nat.sub_add_cancel (hA j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, he,
    Nat.mul_comm n 3] at hsum
  intro i
  have hi := Finset.single_le_sum (f:=fun j : Fin n => (A j).card-3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private theorem upper_inventory {r c z : ℕ} (M : PinMembership r c) (ht : TriplePins M)
    (hsur : 2*(∑u,rowCount M u)+(∑u,colCount M u)=4*r+2*c+2*z+6)
    (hbound : 2*(∑u,rowCount M u)+(∑u,colCount M u) ≤ 6*z+18)
    (h4 : 4 + profileIncidencesWithHeads 3 M ≤ profileIncidences M)
    (h6 : (∀i, (M.rows i).card ≤ 3) → (∀i, (M.cols i).card ≤ 3) →
      6 + profileIncidencesWithHeads 3 M ≤ profileIncidences M)
    (hi : 6*z+10 < profileIncidencesWithHeads 3 M) :
    r = 0 ∧ (c = 2*z+5 ∨ c = 2*z+6) ∧ profileIncidencesWithHeads 3 M ≤ 6*z+12 := by
  let t := ∑u,rowCount M u
  let s := ∑u,colCount M u
  change 2*t+s=_ at hsur
  change 2*t+s≤_ at hbound
  have hr : (∑i,(M.rows i).card) = t := by
    simpa only [t,rowCount,PinMembership.Rows,←Nat.card_eq_fintype_card] using incidence_sum M.rows
  have hc : (∑i,(M.cols i).card) = s := by
    simpa only [s,colCount,PinMembership.Cols,←Nat.card_eq_fintype_card] using incidence_sum M.cols
  have lower {k : ℕ} (A : Fin k → Finset ProfileGroup) (hA : ∀i, 3 ≤ (A i).card) :
      3*k ≤ ∑i,(A i).card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hA i)
  have htr := (lower M.rows ht.1).trans_eq hr
  have hsc := (lower M.cols ht.2).trans_eq hc
  have hI : profileIncidences M = t+s := by rw [profileIncidences,Finset.sum_add_distrib]
  have exact_three (htriple : t=3*r) (hstriple : s=3*c) :=
    h6 (sum_card_triples M.rows ht.1 (hr.trans htriple)) (sum_card_triples M.cols ht.2 (hc.trans hstriple))
  have hr0 : r=0 := by
    by_contra h
    have ht3 : t=3*r := by omega
    have hs3 : s=3*c := by omega
    have := exact_three ht3 hs3
    omega
  have ht0 : t=0 := by subst r; simpa using hr.symm
  refine ⟨hr0,by omega,?_⟩
  by_cases h : s=3*c
  · have := exact_three (by omega) h
    omega
  · omega

/-- At the upper end of the effective incidence range only two row-free
inventories survive. At deficit five they have fifteen or sixteen columns. -/
theorem live_upper_paired_inventory {d m n z : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern = z)
    (hi : 6*z+10 < profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2))) :
    (tripleGroupClasses (nativeRowGroups (p:=X.pattern) (alternatingFlip 2))).card = 0 ∧
    ((tripleGroupClasses (nativeColGroups (p:=X.pattern) (alternatingFlip 2))).card = 2*z+5 ∨
      (tripleGroupClasses (nativeColGroups (p:=X.pattern) (alternatingFlip 2))).card = 2*z+6) ∧
    profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) ≤ 6*z+12 := by
  let flip := alternatingFlip 2
  let M := nativePinMembership (p:=X.pattern) flip
  have hsect : recoveredPatternSector X.trees C flip X.pattern := by
    by_contra h
    exact hlive (by simp [collisionFourthTerm,show ¬ recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern from h])
  obtain ⟨hs,hb,_⟩ := native_inventory_bounds hsect X.witness z hz
  have ht : TriplePins M := ⟨fun i => (numberedClasses_range (nativeRowGroups (p:=X.pattern) flip) _).mp ⟨i,rfl⟩,
    fun i => (numberedClasses_range (nativeColGroups (p:=X.pattern) flip) _).mp ⟨i,rfl⟩⟩
  exact upper_inventory M ht hs hb (live_head_incidence_saving C X hlive) (triple_heads_recover_six hsect X.witness) hi

/-- The cubic head moment bounds the effective volume power uniformly at
every deficit by using the trace-neighbor constraints at the top inventory. -/
theorem live_paired_effective_incidences_le {d m n z : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern = z) :
    profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) ≤ 6*z+12 := by
  by_cases h : 6*z+10 < profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
  · exact (live_upper_paired_inventory C X hlive hz h).2.2
  · omega

end EllipsoidFitting.Window.ProfileEscape
