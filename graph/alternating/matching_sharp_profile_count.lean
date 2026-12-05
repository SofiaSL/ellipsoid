import graph.alternating.matching_whole_component_recovery
import graph.alternating.matching

/-!
# Matching sharp profile count

This module collects the following parts, each in its own section:

- `matching_component_profile_budget`: The actual alternating queues spend each continuation class once
- `matching_sharp_profile_count`: Sharp original-slot profile count with one bit per whole row class
-/

/-! ## `matching_component_profile_budget` -/

section

/-! # The actual alternating queues spend each continuation class once

Missing classes are computed from the original known domain. Recovering
one whole class erases exactly that class from the corresponding missing
set; every other update only decreases missing sets. Thus the continuation
sums and row orientation count are consequences of the literal process,
not profile premises or an independently supplied decoder certificate.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical.WholeComponent
open MatchingFiber FiniteIncidence QuarticComponent
variable {X R A : Type*} [Fintype X] [Fintype R] [Fintype A]
noncomputable local instance (s : Setoid A) : Fintype (Quotient s):=Fintype.ofFinite _
noncomputable local instance (Q : Wick.Pairing (id : X→ X)) : Fintype (Edge Q):=Fintype.ofFinite _

noncomputable def missingClasses (s : Setoid A) (f : X→ A) (K : Finset X) : Finset (Quotient s):=
  Finset.univ.filter (fun C=>∃z,z∉K ∧ Quotient.mk s (f z)=C)

noncomputable def classSlots (s : Setoid A) (f : X→ A) (C : Quotient s) : Finset X:=
  Finset.univ.filter (fun z=>Quotient.mk s (f z)=C)

omit [Fintype X] in
noncomputable def missingCost (s : Setoid A) (f : X→ A) (w : Quotient s→ℕ) (K : Finset X) : ℕ:=
  ∑C∈missingClasses s f K,w C

theorem missingClasses_antitone (s : Setoid A) (f : X→ A) {K L : Finset X} (h : K⊆L) :
    missingClasses s f L⊆missingClasses s f K:=by
  intro C hC
  obtain ⟨z,hz,he⟩:=(Finset.mem_filter.mp hC).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨z,fun hzK=>hz (h hzK),he⟩⟩

theorem missingCost_antitone (s : Setoid A) (f : X→ A) (w : Quotient s→ℕ)
    {K L : Finset X} (h : K⊆L) : missingCost s f w L ≤ missingCost s f w K:=
  Finset.sum_le_sum_of_subset (missingClasses_antitone s f h)

theorem missingClasses_class_update (s : Setoid A) (f : X→ A) (K : Finset X) (C : Quotient s) :
    missingClasses s f (K∪classSlots s f C)=(missingClasses s f K).erase C:=by
  ext D
  constructor
  · intro hD
    obtain ⟨z,hz,hzD⟩:=(Finset.mem_filter.mp hD).2
    have hn : D≠C:=by
      intro he
      exact hz (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzD.trans he⟩))
    exact Finset.mem_erase.mpr ⟨hn,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨z,fun hzK=>hz (Finset.mem_union_left _ hzK),hzD⟩⟩⟩
  · intro hD
    obtain ⟨hne,hD⟩:=Finset.mem_erase.mp hD
    obtain ⟨z,hz,hzD⟩:=(Finset.mem_filter.mp hD).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,⟨z,?_,hzD⟩⟩
    intro hzU
    rcases Finset.mem_union.mp hzU with hzK|hzC
    · exact hz hzK
    · exact hne (hzD.symm.trans (Finset.mem_filter.mp hzC).2)

theorem missingCost_class_update (s : Setoid A) (f : X→ A) (w : Quotient s→ℕ)
    (K : Finset X) (C : Quotient s) (hC : C∈missingClasses s f K) :
    w C+missingCost s f w (K∪classSlots s f C)=missingCost s f w K:=by
  unfold missingCost
  rw [missingClasses_class_update]
  simpa only [Nat.add_comm] using Finset.sum_erase_add (missingClasses s f K) w hC

omit [Fintype X] in
theorem circle_pair_relation_iff (P Q : Wick.Pairing (id : X→ X)) (x y : X) :
    (pairSetoid P Q).r x y ↔ (imageSetoid P (edgeOf Q)).r (edgeOf Q x) (edgeOf Q y):=by
  have hf : ∀x y,edgeOf Q x=edgeOf Q y ↔ (matchingSetoid Q).r x y:=edgeOf_eq_iff Q
  constructor
  · intro h
    exact Quotient.exact (pairSetoid_le_image P Q (edgeOf Q) hf h)
  · intro h
    have hh:=imageSetoid_le_fiberLabel P Q (edgeOf Q) hf h
    change fiberLabel P Q (edgeOf Q) (edgeOf Q x)=fiberLabel P Q (edgeOf Q) (edgeOf Q y) at hh
    rw [fiberLabel_image P Q (edgeOf Q) hf,fiberLabel_image P Q (edgeOf Q) hf] at hh
    exact Quotient.exact (Sum.inl.inj hh)

theorem rowClassUpdate_eq_class (D : Data X R) (P : Wick.Pairing (id : X→ X)) (K : Finset X) (x : X) :
    rowClassUpdate D P K x=K∪classSlots (imageSetoid P D.row) D.row (Quotient.mk _ (D.row x)):=by
  apply congrArg (fun U=>K∪U)
  ext z
  simp only [QuarticComponent.originalRowClassSlots,classSlots,Finset.mem_filter,
    Finset.mem_univ,true_and,Quotient.eq]

theorem circleUpdate_eq_class (P Q : Wick.Pairing (id : X→ X)) (K : Finset X) (x : X) :
    circleUpdate P Q K x=K∪classSlots (imageSetoid P (edgeOf Q)) (edgeOf Q) (Quotient.mk _ (edgeOf Q x)):=by
  apply congrArg (fun U=>K∪U)
  ext z
  simp only [circleClassSlots,classSlots,Finset.mem_filter,Finset.mem_univ,true_and,Quotient.eq]
  exact circle_pair_relation_iff P Q z x

noncomputable def rowPotential (D : Data X R) (P : Wick.Pairing (id : X→ X))
    (g : ℕ→ℕ) (K : Finset X) : ℕ:=
  missingCost (imageSetoid P D.row) D.row (fun C=>g ((quotientPhysicalSupport _ C).card-2)) K

noncomputable def circlePotential (P Q : Wick.Pairing (id : X→ X))
    (g : ℕ→ℕ) (K : Finset X) : ℕ:=
  missingCost (imageSetoid P (edgeOf Q)) (edgeOf Q) (fun C=>g ((quotientPhysicalSupport _ C).card-2)) K

theorem rowPotential_drop (D : Data X R) (P : Wick.Pairing (id : X→ X)) (g : ℕ→ℕ)
    (K : Finset X) (x y : X) (hy : y∉K) (hr : D.row x=D.row y) :
    g (rowSize D P x-2)+rowPotential D P g (rowClassUpdate D P K x)=rowPotential D P g K:=by
  rw [rowClassUpdate_eq_class]
  unfold rowPotential rowSize
  apply missingCost_class_update (imageSetoid P D.row) D.row
    (fun C=>g ((quotientPhysicalSupport (imageSetoid P D.row) C).card-2)) K (Quotient.mk _ (D.row x))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨y,hy,congrArg (Quotient.mk _) hr.symm⟩⟩

theorem circlePotential_drop (P Q : Wick.Pairing (id : X→ X)) (g : ℕ→ℕ)
    (K : Finset X) (x : X) (hq : Q.val x∉K) :
    g (circleSize P Q x-2)+circlePotential P Q g (circleUpdate P Q K x)=circlePotential P Q g K:=by
  rw [circleUpdate_eq_class]
  unfold circlePotential circleSize
  apply missingCost_class_update (imageSetoid P (edgeOf Q)) (edgeOf Q)
    (fun C=>g ((quotientPhysicalSupport (imageSetoid P (edgeOf Q)) C).card-2)) K (Quotient.mk _ (edgeOf Q x))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨Q.val x,hq,congrArg (Quotient.mk _) (edgeOf_mate Q x)⟩⟩

theorem encode_row_measure_le (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P : Wick.Pairing (id : X→ X)) (K : Finset X) (hA : anchors D⊆K)
    (hAP : anchoredRowDomain D P⊆K) (hKP : MateClosed P K) (g : ℕ→ℕ) :
    ((rowControls (encode D hD fuel P K hA hAP hKP)).map (fun c=>g c.1)).sum≤ rowPotential D P g K:=by
  induction fuel generalizing K with
  | zero=>simp only [encode,rowControls,List.map_nil,List.sum_nil];exact Nat.zero_le _
  | succ fuel ih=>
    by_cases hK : K=Finset.univ
    · simp only [encode,dite_eq_left hK,rowControls,List.map_nil,List.sum_nil];exact Nat.zero_le _
    · by_cases hr : D.row (frontier D hD K hA hK).1=D.row (frontier D hD K hA hK).2
      · have hi:=ih (rowClassUpdate D P K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (rowClassUpdate_mateClosed D P K hKP _)
        have hp:=frontier_spec D hD K hA hK
        have hd:=rowPotential_drop D P g K _ _ hp.2.1 hr
        simp only [encode,dite_eq_right hK,dite_eq_left hr,rowControls,List.map_cons,List.sum_cons]
        exact (Nat.add_le_add_left hi _).trans hd.le
      · have hi:=ih (circleUpdate P D.circle K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (circleUpdate_mateClosed P D.circle K hKP _)
        simp only [encode,dite_eq_right hK,dite_eq_right hr,rowControls]
        exact hi.trans (missingCost_antitone _ _ _ Finset.subset_union_left)

theorem encode_circle_measure_le (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P : Wick.Pairing (id : X→ X)) (K : Finset X) (hA : anchors D⊆K)
    (hAP : anchoredRowDomain D P⊆K) (hKP : MateClosed P K) (g : ℕ→ℕ) :
    ((circleLengths (encode D hD fuel P K hA hAP hKP)).map g).sum≤ circlePotential P D.circle g K:=by
  induction fuel generalizing K with
  | zero=>simp only [encode,circleLengths,List.map_nil,List.sum_nil];exact Nat.zero_le _
  | succ fuel ih=>
    by_cases hK : K=Finset.univ
    · simp only [encode,dite_eq_left hK,circleLengths,List.map_nil,List.sum_nil];exact Nat.zero_le _
    · by_cases hr : D.row (frontier D hD K hA hK).1=D.row (frontier D hD K hA hK).2
      · have hi:=ih (rowClassUpdate D P K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (rowClassUpdate_mateClosed D P K hKP _)
        simp only [encode,dite_eq_right hK,dite_eq_left hr,circleLengths]
        exact hi.trans (missingCost_antitone _ _ _ Finset.subset_union_left)
      · have hi:=ih (circleUpdate P D.circle K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (circleUpdate_mateClosed P D.circle K hKP _)
        have hp:=frontier_spec D hD K hA hK
        have hq : D.circle.val (frontier D hD K hA hK).1∉K:=
          (hp.2.2.resolve_left hr) ▸ hp.2.1
        have hd:=circlePotential_drop P D.circle g K _ hq
        simp only [encode,dite_eq_right hK,dite_eq_right hr,circleLengths,List.map_cons,List.sum_cons]
        exact (Nat.add_le_add_left hi _).trans hd.le

theorem encode_address_statistics (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P : Wick.Pairing (id : X→ X)) (K : Finset X) (hA : anchors D⊆K)
    (hAP : anchoredRowDomain D P⊆K) (hKP : MateClosed P K) :
    (rowTargets (encode D hD fuel P K hA hAP hKP)).length=
      ((rowControls (encode D hD fuel P K hA hAP hKP)).map Prod.fst).sum ∧
    (circleTargets (encode D hD fuel P K hA hAP hKP)).length=
      (circleLengths (encode D hD fuel P K hA hAP hKP)).sum:=by
  induction fuel generalizing K with
  | zero=>exact ⟨rfl,rfl⟩
  | succ fuel ih=>
    by_cases hK : K=Finset.univ
    · simp only [encode,dite_eq_left hK,rowTargets,rowControls,circleTargets,circleLengths,
        List.length_nil,List.map_nil,List.sum_nil,and_self]
    · by_cases hr : D.row (frontier D hD K hA hK).1=D.row (frontier D hD K hA hK).2
      · have hi:=ih (rowClassUpdate D P K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (rowClassUpdate_mateClosed D P K hKP _)
        simp only [encode,dite_eq_right hK,dite_eq_left hr,rowTargets,rowControls,circleTargets,circleLengths,
          List.length_append,originalEnteredTargets_length,List.map_cons,List.sum_cons]
        exact ⟨congrArg (fun n=>_+n) hi.1,hi.2⟩
      · have hi:=ih (circleUpdate P D.circle K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (circleUpdate_mateClosed P D.circle K hKP _)
        simp only [encode,dite_eq_right hK,dite_eq_right hr,rowTargets,rowControls,circleTargets,circleLengths,
          List.length_append,originalCircleTargets_length,List.sum_cons]
        exact ⟨hi.1,congrArg (fun n=>_+n) hi.2⟩

theorem encode_circle_addresses_le_continuation (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P : Wick.Pairing (id : X→ X)) (K : Finset X) (hA : anchors D⊆K)
    (hAP : anchoredRowDomain D P⊆K) (hKP : MateClosed P K) :
    (circleTargets (encode D hD fuel P K hA hAP hKP)).length≤
      quotientContinuationCost (imageSetoid P (edgeOf D.circle)):=by
  rw [(encode_address_statistics D hD fuel P K hA hAP hKP).2]
  have h:=encode_circle_measure_le D hD fuel P K hA hAP hKP id
  simp only [List.map_id] at h
  apply h.trans
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end WholeComponent
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical

end

/-! ## `matching_sharp_profile_count` -/

section

/-! # Sharp original-slot profile count with one bit per whole row class

The actual initial row-closure word and the four canonical component queues
recover the original matching. Length queues are concatenated and counted
by ONE weak-composition factor; target queues are concatenated as well.
Their split is recovered from the computed row-packet count and row lengths.
The only orientation factor is two per genuine whole row packet. Neither
packet interleavings nor normal circle packets receive independent data.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical.WholeComponent
open MatchingFiber FiniteIncidence
variable {X R Z : Type*} [Fintype X] [Fintype R]

noncomputable def anchoredState (D : Data X R) (P : Wick.Pairing (id : X→ X)) : Finset X×List X:=
  closeRows D (Fintype.card X) P (initial P (anchors D)) (initial_contains P _) (initial_mateClosed P _)

theorem anchoredState_recovery (D : Data X R) (P G : Wick.Pairing (id : X→ X))
    (hP : Valid D P) (hG : Valid D G) (hanchor : ∀x∈anchors D,P.val x=G.val x)
    (hword : (anchoredState D P).2=(anchoredState D G).2) :
    (anchoredState D P).1=(anchoredState D G).1 ∧
      ∀x∈(anchoredState D P).1,P.val x=G.val x:=by
  have hinit:=initial_eq_of_known_mates P G (anchors D) hanchor
  have hKG : MateClosed G (initial P (anchors D)):=by
    rw [hinit]
    exact initial_mateClosed G _
  have hword' : (closeRows D (Fintype.card X) P (initial P (anchors D))
      (initial_contains P _) (initial_mateClosed P _)).2=
    (closeRows D (Fintype.card X) G (initial P (anchors D)) (initial_contains P _) hKG).2:=by
    simpa only [anchoredState,hinit] using hword
  have hc:=closeRows_recovery D (Fintype.card X) P G hP hG (initial P (anchors D))
    (initial_contains P _) (initial_mateClosed P _) hKG
    (initial_mates_eq P G (anchors D) hanchor) hword'
  simpa only [anchoredState,hinit] using hc

end WholeComponent
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical

end
