import graph.polynomial.horizontal.profile
import graph.polynomial.horizontal.native_support
import graph.polynomial.horizontal.fourier_contraction
import graph.polynomial.collision.critical_fourth
import graph.polynomial.random_collision_mean
import proof.endpoint

/-!
# Profile asymptotics

This module collects the following parts, each in its own section:

- `profile_budget`: Summing placements and sparse exceptional data at a fixed deficit
- `native_inventory`: The numbered exceptional classes of an actual horizontal overlap
-/

/-! ## `profile_budget` -/

section

/-! # Summing placements and sparse exceptional data at a fixed deficit -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof

private theorem univ_eq {A : Type} (i j : Fintype A) : @Finset.univ A i = @Finset.univ A j :=
  congrArg (@Finset.univ A) (Subsingleton.elim i j)

private theorem sum_bound {I : Type} [Fintype I] (a U : ℝ) (ha : 0 ≤ a) (hU : 0 ≤ U) (v : I→ℝ)
    (h : ∀ i, a*(Fintype.card I:ℝ)*v i ≤ U) : a*(∑ i,v i) ≤ U := by
  cases isEmpty_or_nonempty I with
  | inl he => simp [hU]
  | inr hn =>
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have hh := Finset.sum_le_card_nsmul Finset.univ v (v i) hi
    simpa only [Finset.card_univ,nsmul_eq_mul,mul_assoc] using
      (mul_le_mul_of_nonneg_left hh ha).trans (by simpa only [Finset.card_univ,nsmul_eq_mul,mul_assoc] using h i)

end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `native_inventory` -/

section

/-! # The numbered exceptional classes of an actual horizontal overlap -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins
variable {n m d : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
variable {p : TraceOverlapPattern (Shapes ts)} {flip centered : Fin 4 → Bool}

noncomputable abbrev nativeRowGroups (flip : Fin 4 → Bool) (s : Quotient p.square) :=
  chainVertexGroups flip (.inl s : ChainVertex p)
noncomputable abbrev nativeColGroups (flip : Fin 4 → Bool) (t : Quotient p.circle) :=
  chainVertexGroups flip (.inr t : ChainVertex p)

variable {Q : Type} [Fintype Q]

/-- All triple-occupied classes, before assigning physical labels. -/
noncomputable def tripleGroupClasses (G : Q → Finset HorizontalGroup) : Finset Q :=
  Finset.univ.filter (fun q => 3 ≤ (G q).card)

private noncomputable def classEnumeration (G : Q → Finset HorizontalGroup) :
    (tripleGroupClasses G) ≃ Fin (tripleGroupClasses G).card :=
  (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))

noncomputable def numberedClasses (G : Q → Finset HorizontalGroup) :
    Fin (tripleGroupClasses G).card ↪ Q :=
  (classEnumeration G).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem numberedClasses_mem (G : Q → Finset HorizontalGroup) (i) :
    numberedClasses G i ∈ tripleGroupClasses G :=
  ((classEnumeration G).symm i).property

theorem numberedClasses_range (G : Q → Finset HorizontalGroup) (x : Q) :
    (∃ i, numberedClasses G i=x) ↔ 3≤(G x).card := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (Finset.mem_filter.mp (numberedClasses_mem G i)).2
  · intro hx
    let q : tripleGroupClasses G := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    exact ⟨(classEnumeration G q),congrArg Subtype.val ((classEnumeration G).symm_apply_apply q)⟩

omit [Fintype Q] in
private theorem number_sum {a : ℕ} (G : Fin a → Finset HorizontalGroup) :
    (∑ u, Fintype.card {i // u∈G i}) = ∑ i, (G i).card := by
  simp only [Fintype.card_subtype,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem numbered_sum (G : Q → Finset HorizontalGroup) (f : Q → ℕ) :
    (∑ i, f (numberedClasses G i)) = ∑ x ∈ tripleGroupClasses G, f x := by
  rw [← Finset.sum_coe_sort (tripleGroupClasses G) f]
  exact (classEnumeration G).symm.sum_comp (fun x => f x.val)

private theorem all_card (G : Q → Finset HorizontalGroup) (hg : ∀ q, 2≤(G q).card) :
    (∑ x, (G x).card) + 2*(tripleGroupClasses G).card =
      (∑ x ∈ tripleGroupClasses G, (G x).card) + 2*Fintype.card Q := by
  have point (x : Q) : (G x).card + (if 3≤(G x).card then 2 else 0) =
      (if 3≤(G x).card then (G x).card else 0) + 2 := by
    split_ifs <;> have := hg x <;> omega
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => point x)
  simpa only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,
      Finset.card_univ,tripleGroupClasses,Nat.mul_comm 2] using hs

private theorem exceptional_total_ge (G : Q → Finset HorizontalGroup) :
    3*(tripleGroupClasses G).card ≤ ∑ x ∈ tripleGroupClasses G, (G x).card := by
  simpa [Nat.mul_comm 3] using Finset.sum_le_sum (s:=tripleGroupClasses G)
    (fun x hx => (Finset.mem_filter.mp hx).2 : ∀ x ∈ tripleGroupClasses G, 3 ≤ (G x).card)

/-- The membership code extracted from this overlap uses exactly its occupied
groups for each exceptional quotient label. -/
noncomputable def nativePinMembership (flip : Fin 4 → Bool) :
    PinMembership (tripleGroupClasses (nativeRowGroups (p:=p) flip)).card
      (tripleGroupClasses (nativeColGroups (p:=p) flip)).card where
  rows i := nativeRowGroups flip (numberedClasses (nativeRowGroups (p:=p) flip) i)
  cols j := nativeColGroups flip (numberedClasses (nativeColGroups (p:=p) flip) j)

private theorem local_card_sum (G : Q → Finset HorizontalGroup) :
    (∑ u, Fintype.card {i // u ∈ G (numberedClasses G i)}) = ∑ x ∈ tripleGroupClasses G,(G x).card :=
  (number_sum (fun i => G (numberedClasses G i))).trans (numbered_sum G (fun x => (G x).card))

/-- All equalities and caps needed for the scalar bound, with surplus in
integer dimensions until the specified nonnegative deficit is substituted. -/
theorem native_inventory_bounds (h : recoveredPatternSector ts centered flip p) (W : OverlapWickWitness p)
    (z : ℕ) (hz : dimensionDeficit ts p=z) :
    let M := nativePinMembership (p:=p) flip
    let r := (tripleGroupClasses (nativeRowGroups (p:=p) flip)).card
    let c := (tripleGroupClasses (nativeColGroups (p:=p) flip)).card
    let R := fun u => Fintype.card (M.Rows u)
    let C := fun u => Fintype.card (M.Cols u)
    (2*(∑ u,R u)+(∑ u,C u)=4*r+2*c+2*z+6) ∧
    (2*(∑ u,R u)+(∑ u,C u) ≤ 6*z+18) ∧ r+c ≤ 6*z+18 := by
  intro M r c R C
  let RG := nativeRowGroups (p:=p) flip
  let CG := nativeColGroups (p:=p) flip
  have hne := overlapMoment_ne_zero_of_witness ts (by decide : 0<1) p W
  obtain ⟨hr,hc⟩ := two_group_appearances (horizontalChainGroup flip) p 1 hne
    (fun x y hg he => recoveredPatternSector_chain_row h x y hg (Quotient.sound he))
  have hRI := all_card RG hr
  have hCI := all_card CG hc
  have hRg := exceptional_total_ge RG
  have hCg := exceptional_total_ge CG
  have hR : (∑ u, R u)=∑ q ∈ tripleGroupClasses RG, (RG q).card := local_card_sum RG
  have hC : (∑ u, C u)=∑ q ∈ tripleGroupClasses CG, (CG q).card := local_card_sum CG
  have hs := recoveredPatternSector_weighted_group_surplus h
  have change_inst {A : Type} (I J : Fintype A) (f : A → ℕ) :
      (∑ x ∈ @Finset.univ A I, f x) = ∑ x ∈ @Finset.univ A J, f x := by rw [Subsingleton.elim I J]
  rw [change_inst (A:=Quotient p.square) _ inferInstance,change_inst (A:=Quotient p.circle) _ inferInstance] at hs
  change 2*((∑ q, (RG q).card : ℕ) : ℤ) + ((∑ q, (CG q).card : ℕ) : ℤ) -
      4*(Nat.card (Quotient p.square) : ℤ) -2*(Nat.card (Quotient p.circle) : ℤ) = _ at hs
  rw [hz,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hs
  change (∑ q, (RG q).card) + 2*r = _ at hRI
  change (∑ q, (CG q).card) + 2*c = _ at hCI
  change 3*r ≤ _ at hRg
  change 3*c ≤ _ at hCg
  omega

noncomputable abbrev nativeRowPlacement (flip : Fin 4 → Bool) (rs : Quotient p.square ↪ Fin m) :=
  (numberedClasses (nativeRowGroups (p:=p) flip)).trans rs
noncomputable abbrev nativeColPlacement (flip : Fin 4 → Bool) (cs : Quotient p.circle ↪ Fin d) :=
  (numberedClasses (nativeColGroups (p:=p) flip)).trans cs

private theorem local_pin_map {l : ℕ} (G : Q → Finset HorizontalGroup) (u : HorizontalGroup)
    (e : Q ↪ Fin l) :
    let A := {i // u∈G (numberedClasses G i)}
    let f := ((Fintype.equivFin A).symm.toEmbedding.trans (Function.Embedding.subtype _)).trans
      ((numberedClasses G).trans e)
    let H := Function.extend e G (fun _ => ∅)
    Finset.univ.map f = Finset.univ.filter (fun a => u∈H a ∧ 3 ≤ (H a).card) := by
  intro A f H
  ext x
  simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    let j : A := (Fintype.equivFin A).symm i
    change u ∈ H (e (numberedClasses G j.val)) ∧ 3≤(H (e (numberedClasses G j.val))).card
    dsimp only [H]
    rw [e.injective.extend_apply]
    exact ⟨j.property,(numberedClasses_range G _).mp ⟨j.val,rfl⟩⟩
  · rintro ⟨hg,hc⟩
    have hx : x∈Set.range e := by
      by_contra hh
      have he : H x=∅ := Function.extend_apply' _ _ _ hh
      rw [he] at hg
      exact Finset.notMem_empty _ hg
    obtain ⟨s,rfl⟩ := hx
    have he : H (e s)=G s := e.injective.extend_apply ..
    rw [he] at hg hc
    obtain ⟨i,rfl⟩ := (numberedClasses_range G _).mpr hc
    let j : A := ⟨i,hg⟩
    refine ⟨Fintype.equivFin A j,?_⟩
    exact congrArg (fun w : A => e (numberedClasses G w.val)) ((Fintype.equivFin A).symm_apply_apply j)

theorem nativePinMembership_rows_map (flip : Fin 4 → Bool) (rs : Quotient p.square ↪ Fin m)
    (u : HorizontalGroup) :
    Finset.univ.map ((nativePinMembership (p:=p) flip).rowPin (nativeRowPlacement flip rs) u) =
      nativeRowPins flip rs u :=
  local_pin_map (nativeRowGroups (p:=p) flip) u rs

theorem nativePinMembership_cols_map (flip : Fin 4 → Bool) (cs : Quotient p.circle ↪ Fin d)
    (u : HorizontalGroup) :
    Finset.univ.map ((nativePinMembership (p:=p) flip).colPin (nativeColPlacement flip cs) u) =
      nativeColPins flip cs u :=
  local_pin_map (nativeColGroups (p:=p) flip) u cs

/-- The eight physically labeled native arrays enter a single network term
with the global inventory and the canonical unordered pair data. -/
theorem native_inventory_fits (h : recoveredPatternSector ts centered flip p) (W : OverlapWickWitness p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    let M := nativePinMembership (p:=p) flip
    let rows := nativeRowPlacement flip rs
    let cols := nativeColPlacement flip cs
    let B := fun u => 1+4*Fintype.card (M.Rows u)+2*Fintype.card (M.Cols u)
    ∃ X : HorizontalNetwork.Edge HorizontalGroup → FourierIndex d m,
      ∀ u, Fits (M.rowPin rows) (M.colPin cols) (nativeExceptionalTable h rs cs) B u
        (physicalTable h u rs cs) (HorizontalNetwork.row HorizontalGroup X u) := by
  intro M rows cols B
  let Z := nativePairTable h rs cs
  let X := fun e : HorizontalNetwork.Edge HorizontalGroup => Z e.val.1 e.val.2
  refine ⟨X,fun u => ?_⟩
  have hu : HorizontalNetwork.row HorizontalGroup X u = Z u := funext fun v =>
    HorizontalNetwork.row_restrict _ Z (nativePairTable_comm h rs cs) (nativePairTable_self h rs cs) u v
  have hr : Finset.univ.map (M.rowPin rows u) = nativeRowPins flip rs u := nativePinMembership_rows_map flip rs u
  have hc : Finset.univ.map (M.colPin cols u) = nativeColPins flip cs u := nativePinMembership_cols_map flip cs u
  have hr' := congrArg Finset.card hr
  have hc' := congrArg Finset.card hc
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hr' hc'
  unfold Fits
  rw [hr,hc,hu]
  refine ⟨physicalTable_usesPins h u rs cs _ _ ?_ ?_,?_,native_isSplit_full h W rs cs u⟩
  · intro i
    rw [←hr]
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · intro j
    rw [←hc]
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · change _ ≤ 1+4*Fintype.card (M.Rows u)+2*Fintype.card (M.Cols u)
    rw [hr',hc']
    exact native_component_bound h u rs cs

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
