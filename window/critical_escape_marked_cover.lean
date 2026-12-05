import window.critical_escape_marked_words

/-! # From marked Wick words to physical profiles

Each of the four copies chooses a long source tree or a short source followed
by a long tree in its tail. The same word restrictions survive the injection
of the physical sector labels into the eight independent Fourier groups.
Thus the fixed-profile price can use the discarded coefficient mass in every
copy. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  OriginalEstimatesProof.CorePhysical OriginalEstimatesProof.ActualMixedCollision
  HorizontalJoin HorizontalChainMoments HorizontalPins BipartiteShape FramedShape

abbrev GroupMask (f : DerivationTree →₀ ℝ) (n : ℕ) :=
  (u : ProfileGroup) → (Fin (groupLength n u) → f.support) → Prop

/-- Nonnegative kernel amplitude for a chosen subset of each source and tail. -/
noncomputable def maskedGroupAmplitude (f : DerivationTree →₀ ℝ) (n : ℕ) (P : GroupMask f n)
    (u : ProfileGroup) (w : Fin (groupLength n u) → f.support) : ℝ :=
  if P u w then ∏i, |f (w i).val| else 0

noncomputable def maskedGroupKernel {d m : ℕ} (f : DerivationTree →₀ ℝ) (n : ℕ) (P : GroupMask f n)
    (u : ProfileGroup) (F : FourierIndex d m) : ℝ :=
  |groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry (groupLength_pos n u) w).1)
    (maskedGroupAmplitude f n P u) F|

private noncomputable def sectorGroup {d m n : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool}
    (z : HorizontalLabeledSector (n:=n) f C flip d m) :
    (u : ProfileGroup) → HorizontalLabeledWord f (groupLength n u) d m
  | (i,true) => (labeledSectorGroups z i).1
  | (i,false) => (labeledSectorGroups z i).2

private theorem sectorGroup_injective {d m n : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool} :
    Function.Injective (sectorGroup (n:=n) (d:=d) (m:=m) (f:=f) (C:=C) (flip:=flip)) := by
  intro x y h
  apply labeledSectorGroups_injective
  funext i
  exact Prod.ext (congrFun h (i,true)) (congrFun h (i,false))

private theorem sectorGroup_table {d m n : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool}
    (z : HorizontalLabeledSector (n:=n) f C flip d m) (u : ProfileGroup) :
    labeledWordTable (groupLength_pos n u) (sectorGroup z u) = recoveredSectorTables z u := by
  rcases u with ⟨i,b⟩
  cases b <;> rfl

private theorem sectorWeight_eq {d m n : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool}
    (z : HorizontalLabeledSector (n:=n) f C flip d m) :
    sectorWeight z = ∏u, labeledWordCoefficient (sectorGroup z u)*Real.sqrt (fourierWeight (recoveredSectorTables z u)) := by
  rw [sectorWeight,Finset.prod_mul_distrib,labeledSectorGroups_coefficient]
  congr 1
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_bool]
  rfl

private noncomputable def wordCell {d m j : ℕ} {f : DerivationTree →₀ ℝ} (hj : 0 < j)
    (v : (Fin j → f.support) → ℝ) (F : FourierIndex d m) (z : HorizontalLabeledWord f j d m) : ℝ :=
  if labeledWordTable hj z=F then v z.1 * Real.sqrt (fourierWeight F) else 0

private theorem wordCell_sum {d m j : ℕ} {f : DerivationTree →₀ ℝ} (hj : 0 < j)
    (v : (Fin j → f.support) → ℝ) (F : FourierIndex d m) :
    (∑ z : HorizontalLabeledWord f j d m, wordCell hj v F z) =
    groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1) v F := by
  let h (w : Fin j → f.support) : ∀ x y, (wordShape w).index x y ≤ 2 := (TerminalChain.word_fourier_geometry hj w).1
  let X := fun (w : Fin j → f.support) (L : (wordShape w).Labeling d m) =>
    (wordShape w).placedIndex (h w) L.1 L.2
  have hp (w : Fin j → f.support) :
      (∑ i : Fin d, ∑ k : Fin d, (wordShape w).matrixFourier (h w) i k F) =
        ∑ L : (wordShape w).Labeling d m, if X w L=F then (1:ℝ) else 0 := by
    simp only [matrixFourier_coeff,matchingLabelings,Finset.card_filter,Nat.cast_sum]
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro L _
    simp [ite_and,X]
  have hsum :
      (∑ i : Fin d, ∑ k : Fin d, ∑ w, v w * (wordShape w).matrixFourier (h w) i k F) =
      ∑ w, ∑ L : (wordShape w).Labeling d m, if X w L=F then v w else 0 := by
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    simp_rw [←Finset.mul_sum]
    rw [hp,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro L _
    split_ifs <;> simp
  change _ = (∑ i, ∑ k, ∑ w, v w * (wordShape w).matrixFourier (h w) i k F) * _
  rw [hsum,Fintype.sum_sigma,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro L _
  change (if X w L = F then v w * _ else 0) = _
  split_ifs <;> simp

def sectorAcceptsMask {d m n : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool} (P : GroupMask f n)
    (l : HorizontalLabeledSector (n:=n) f C flip d m) := ∀ u, P u (sectorGroup l u).1

/-- The injection into the independent eight word groups preserves arbitrary
word masks and every prescribed physical table. -/
theorem masked_exact_sector_kernel {n d m : ℕ} (f : DerivationTree →₀ ℝ) (C flip : Fin 4 → Bool)
    (P : GroupMask f n) (F : ProfileGroup → FourierIndex d m) :
    (∑ l : HorizontalLabeledSector (n:=n) f C flip d m,
      if recoveredSectorTables l=F ∧ sectorAcceptsMask P l then sectorWeight l else 0) ≤
      ∏ u, maskedGroupKernel f n P u (F u) := by
  let cell (u : ProfileGroup) := wordCell (groupLength_pos n u) (maskedGroupAmplitude f n P u) (F u)
  have hn u (w : HorizontalLabeledWord f (groupLength n u) d m) : 0 ≤ cell u w := by
    dsimp only [cell,wordCell,maskedGroupAmplitude]
    split_ifs <;> positivity
  calc
    _ ≤ ∑ v : (u : ProfileGroup) → HorizontalLabeledWord f (groupLength n u) d m, ∏u,cell u (v u) := by
      apply Finset.sum_le_sum_of_injOn sectorGroup sectorGroup_injective.injOn (Finset.subset_univ _)
      · intro l _
        split_ifs with h
        · rw [sectorWeight_eq]
          apply le_of_eq
          apply Finset.prod_congr rfl
          intro u _
          simp only [cell,wordCell,sectorGroup_table,congrFun h.1 u,ite_true,maskedGroupAmplitude,
            h.2 u,labeledWordCoefficient]
        · exact Finset.prod_nonneg fun u _ => hn u _
      · exact fun v _ _ => Finset.prod_nonneg fun u _ => hn u _
    _ = ∏ u, ∑ w,cell u w := (Fintype.prod_sum cell).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun u _ => Finset.sum_nonneg fun w _ => hn u w) (fun u _ =>
      (wordCell_sum (groupLength_pos n u) (maskedGroupAmplitude f n P u) (F u)).le.trans (le_abs_self _))

/-- Pay the marked sector mass once at its actual tuple of physical tables. -/
theorem masked_sector_mass_by_tables {n d m : ℕ} (f : DerivationTree →₀ ℝ) (C flip : Fin 4 → Bool)
    (P : GroupMask f n) (H : (ProfileGroup → FourierIndex d m) → Prop) :
    (∑ l : HorizontalLabeledSector (n:=n) f C flip d m,
      if H (recoveredSectorTables l) ∧ sectorAcceptsMask P l then sectorWeight l else 0) ≤
    ∑ F, if H F then ∏u, maskedGroupKernel f n P u (F u) else 0 := by
  let L := HorizontalLabeledSector (n:=n) f C flip d m
  let v := fun (F : ProfileGroup → FourierIndex d m) (l : L) =>
    if H F then (if recoveredSectorTables l=F ∧ sectorAcceptsMask P l then sectorWeight l else 0) else 0
  have hs (l : L) : (if H (recoveredSectorTables l) ∧ sectorAcceptsMask P l then sectorWeight l else 0) = ∑ F,v F l := by
    rw [Finset.sum_eq_single (recoveredSectorTables l)]
    · dsimp only [v]
      split_ifs <;> simp_all
    · intro F _ hF; simp [v,Ne.symm hF]
    · simp
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro F _
  by_cases h : H F
  · simpa only [v,h,ite_true] using masked_exact_sector_kernel f C flip P F
  · simp [v,h]

/-- Native profile mass with independent restrictions on the eight words. -/
noncomputable def sortedMaskedProfileMass {z m d : ℕ} (N : ℕ) (f : DerivationTree →₀ ℝ) (n : ℕ)
    (P : GroupMask f n) (Q : SortedSharedProfile z m d) : ℝ :=
  let M := Q.2.2.1
  let rows := Q.2.2.2.1.1.placement
  let cols := Q.2.2.2.1.2.placement
  let T := Q.2.2.2.2.val
  if Valid M N z ∧ TriplePins M then
    profileMass (M.rowPin rows) (M.colPin cols) (M.placeTables rows cols T)
      (fun u => 1+4*rowCount M u+2*colCount M u) (maskedGroupKernel f n P)
  else 0

open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

open private raw_fiber_sum rawPattern PatternLive NativePatternLive.sector labeled_raw_le from graph.polynomial.horizontal.native_moment

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private theorem word_deficit_le_native {n d m : ℕ} {f : DerivationTree →₀ ℝ} (hd : 0< d) (C : Fin 4 → Bool) (P : (Fin (4*(n+2)) → f.support) → ℕ → Prop) :
    (∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if P X.1 (dimensionDeficit X.trees X.pattern).toNat then |collisionFourthTerm d m C X| else 0) ≤
    ∑ z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if P z.1 (nativeSectorDeficit z) ∧ NativeSectorLive z then nativeSectorMass z else 0 := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro w _
  let ts := fun a => (w a).val
  let B (p : TraceOverlapPattern (Shapes ts)) :=
    if P w (dimensionDeficit ts p).toNat ∧ PatternLive d m C w p then rawPattern d w p else 0
  let S := fun l : TraceOccurrenceLabeling (Shapes ts) d m => recoveredPatternSector ts C (alternatingFlip 2) l.pattern
  calc
    _ ≤ ∑ p : TraceOverlapPattern (Shapes ts), (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * B p := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_le_sum (fun p _ => raw_fiber_sum w p (P w))
    _ = ∑ l : TraceOccurrenceLabeling (Shapes ts) d m, B l.pattern :=
      (sum_traceOccurrenceLabelings _ d m B).symm
    _ = ∑ l : {l // S l}, B l.val.pattern := by
      rw [←Finset.sum_subtype (Finset.univ.filter S) (by intro l; simp) (fun l => B l.pattern)]
      apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
      intro l _ hmiss
      have hs : ¬ S l := by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hmiss
      exact ite_eq_right (fun h => hs (NativePatternLive.sector h.2))
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l _
      let z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m := ⟨w,l⟩
      change (if P z.1 (nativeSectorDeficit z) ∧ NativeSectorLive z then rawPattern d w l.val.pattern else 0) ≤
        if P z.1 (nativeSectorDeficit z) ∧ NativeSectorLive z then nativeSectorMass z else 0
      split_ifs with h
      · exact labeled_raw_le hd z h.2
      · exact le_rfl

theorem maskedGroupAmplitude_sq_le {f : DerivationTree →₀ ℝ} {n : ℕ} (P : GroupMask f n)
    (u : ProfileGroup) (w : Fin (groupLength n u) → f.support) :
    (maskedGroupAmplitude f n P u w)^2 ≤ (∏i,f (w i).val)^2 := by
  unfold maskedGroupAmplitude
  split_ifs
  · rw [←Finset.abs_prod,sq_abs]
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (∏i,f (w i).val)

end EllipsoidFitting.Window.ProfileEscape
