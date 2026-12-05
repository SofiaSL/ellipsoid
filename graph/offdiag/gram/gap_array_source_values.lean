import graph.offdiag.gram.ordered.decoration_pure
import graph.offdiag.gram.independent.cycle_decoder
import graph.offdiag.gram.ordered.dirty_singleton_family

/-!
# Gap array source values

The actual ordered source map of an independent gap array
-/

/-! ## `gap_array_source_values` -/

section

/-! # The actual ordered source map of an independent gap array

Only the literal decoration lengths enter this map. It is strictly
increasing, fixes the old prefix before any decorated gap, and translates
the old suffix by the total inserted length. The last original source
recovers the final gap length even when that gap wraps past root zero.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

def gramOrderedGapArraySourceMap : (r n : ℕ) → GramIndependentGapArray r n → ℕ → ℕ
  | 0,_,_,x => x
  | r+1,n,C,x => gramOrderedGapArraySourceMap r (n-C.1.val) C.2.2
      (gramSourceAfterShift r C.1.val x)

theorem gramSourceAfterShift_strictMono (i n : ℕ) : StrictMono (gramSourceAfterShift i n) := by
  intro x y hxy
  dsimp [gramSourceAfterShift]
  split_ifs <;> omega

theorem gramOrderedGapArraySourceMap_strictMono (r n : ℕ) (C : GramIndependentGapArray r n) :
    StrictMono (gramOrderedGapArraySourceMap r n C) := by
  induction r generalizing n with
  | zero => exact strictMono_id
  | succ r ih => exact (ih (n-C.1.val) C.2.2).comp (gramSourceAfterShift_strictMono r C.1.val)

theorem gramOrderedGapArraySourceMap_above (r n : ℕ) (C : GramIndependentGapArray r n)
    (x : ℕ) (hx : r≤ x) : gramOrderedGapArraySourceMap r n C x=x+n := by
  induction r generalizing n x with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact Empty.elim C
  | succ r ih =>
    rw [gramOrderedGapArraySourceMap,gramSourceAfterShift,
      ite_eq_right (show ¬x≤ r by omega),ih (n-C.1.val) C.2.2 (x+C.1.val) (by omega)]
    have hc:=C.1.isLt
    omega

theorem gramOrderedGapArraySourceMap_last (r n : ℕ) (C : GramIndependentGapArray (r+1) n) :
    gramOrderedGapArraySourceMap (r+1) n C r=r+(n-C.1.val) := by
  rw [gramOrderedGapArraySourceMap,gramSourceAfterShift,ite_eq_left le_rfl,
    gramOrderedGapArraySourceMap_above r (n-C.1.val) C.2.2 r le_rfl]

theorem gramOrderedGapArrayInsert_sourceValues (r n : ℕ) {q : ℕ} (hq : 0< q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    gramIntrinsicCoreSourceValues (gramOrderedGapArrayInsert r n hq hr C Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramOrderedGapArraySourceMap r n C) := by
  induction r generalizing n q with
  | zero =>
    cases n with
    | zero => simp [gramOrderedGapArrayInsert,gramOrderedGapArraySourceMap]
    | succ n => exact Empty.elim C
  | succ r ih =>
    rw [gramOrderedGapArrayInsert,gramMinimalConfigurationLengthEquiv_sourceValues,
      ih _ _ _ _ _ (gramOrderedGapInsert_pure_root hq ⟨r,by omega⟩ _ _ Q ell hQ),
      gramOrderedGapInsert_sourceValues hq ⟨r,by omega⟩ _ _ Q ell hQ,
      Finset.image_image]
    rfl

theorem gramOrderedGapArraySourceMap_zero (r n : ℕ) (C : GramIndependentGapArray r n) :
    gramOrderedGapArraySourceMap r n C 0=0 := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [gramOrderedGapArraySourceMap,gramSourceAfterShift,ite_eq_left (Nat.zero_le r)]
    exact ih _ _

def gramOrderedGapArraySourceEmbedding {q : ℕ} (r n : ℕ) (hr : r≤ q)
    (C : GramIndependentGapArray r n) : Fin q ↪ Fin (q+n) where
  toFun j := ⟨gramOrderedGapArraySourceMap r n C j.val,by
    by_cases hj : r≤ j.val
    · rw [gramOrderedGapArraySourceMap_above r n C j.val hj]
      have hb:=j.isLt;omega
    · have hb := gramOrderedGapArraySourceMap_strictMono r n C (show j.val< r by omega)
      rw [gramOrderedGapArraySourceMap_above r n C r le_rfl] at hb
      omega⟩
  inj' := by
    intro x y h
    apply Fin.ext
    exact (gramOrderedGapArraySourceMap_strictMono r n C).injective (congrArg Fin.val h)

theorem gramOrderedGapArraySourceEmbedding_strictMono {q : ℕ} (r n : ℕ) (hr : r≤ q)
    (C : GramIndependentGapArray r n) : StrictMono (gramOrderedGapArraySourceEmbedding r n hr C) := by
  intro x y hxy
  exact gramOrderedGapArraySourceMap_strictMono r n C hxy

theorem gramOrderedGapArrayInsert_source_image (r n : ℕ) {q : ℕ} (hq : 0< q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    gramIntrinsicCoreSourcePorts (gramOrderedGapArrayInsert r n hq hr C Q).1 =
      (gramIntrinsicCoreSourcePorts Q.1).image (gramOrderedGapArraySourceEmbedding r n hr C) := by
  have hs:=gramOrderedGapArrayInsert_sourceValues r n hq hr C Q ell hQ
  ext y
  constructor
  · intro hy
    have hv : y.val∈gramIntrinsicCoreSourceValues
        (gramOrderedGapArrayInsert r n hq hr C Q).1 := Finset.mem_image.mpr ⟨y,hy,rfl⟩
    rw [hs] at hv
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hv
    obtain ⟨j,hj,hjv⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨j,hj,?_⟩
    apply Fin.ext
    change gramOrderedGapArraySourceMap r n C j.val=y.val
    rwa [hjv]
  · intro hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    have hv : (gramOrderedGapArraySourceEmbedding r n hr C j).val∈
        gramIntrinsicCoreSourceValues (gramOrderedGapArrayInsert r n hq hr C Q).1 := by
      rw [hs]
      exact Finset.mem_image.mpr ⟨j.val,Finset.mem_image.mpr ⟨j,hj,rfl⟩,rfl⟩
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hv
    exact (Fin.ext he) ▸ hx

end EllipsoidFitting.Graph.CompressedLiftGram

end
