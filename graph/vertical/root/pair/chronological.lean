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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Preorder.Finite

/-!
# Chronological

This module collects the following parts, each in its own section:

- `gaps`: Computed maximal chronological gaps of a retained original subword
- `gap_boundaries`: Exact two boundaries of a computed chronological gap
- `gap_enumeration`: The actual increasing gap enumeration is its literal interval order
- `gap_prefix_sum`: The computed chronological gap lengths recover the original increasing retained positions by their actual prefix sum. No placement or decoder map is supplied separately.
-/

/-! ## `gaps` -/

section

/-! # Computed maximal chronological gaps of a retained original subword

A gap is determined by how many retained edges precede it. Its actual
edge set is order convex and has a canonical increasing enumeration.
There is no independent selector or interval-address field.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.ProtectedFreeEar

noncomputable def chronologicalGap {n r : ℕ} (E : Fin n ↪ Fin r) (e : Fin r) : Fin (n+1) :=
  ⟨(Finset.univ.filter (fun a => E a< e)).card,by
    have h:=(Finset.card_filter_le (s:=Finset.univ) (p:=fun a : Fin n => E a< e))
    simpa using Nat.lt_succ_of_le h⟩

theorem chronologicalGap_eq_iff {n r : ℕ} (E : Fin n ↪ Fin r) (e f : Fin r) :
    chronologicalGap E e=chronologicalGap E f ↔ ∀ a,E a< e ↔ E a< f := by
  constructor
  · intro h
    have hc:=congrArg Fin.val h
    change (Finset.univ.filter (fun a => E a< e)).card=
      (Finset.univ.filter (fun a => E a< f)).card at hc
    have same : (Finset.univ.filter (fun a => E a< e))=(Finset.univ.filter (fun a => E a< f)) := by
      by_cases hef : e ≤ f
      · apply Finset.eq_of_subset_of_card_le
        · intro a ha
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
          exact ha.trans_le hef
        · exact hc.ge
      · apply Eq.symm
        apply Finset.eq_of_subset_of_card_le
        · intro a ha
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
          exact ha.trans (lt_of_not_ge hef)
        · exact hc.le
    intro a
    have hm:=congrArg (fun s : Finset (Fin n) => a ∈ s) same
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using iff_of_eq hm
  · intro h
    apply Fin.ext
    change (Finset.univ.filter (fun a => E a< e)).card=
      (Finset.univ.filter (fun a => E a< f)).card
    apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact h a

noncomputable def chronologicalGapEdges {n r : ℕ} (E : Fin n ↪ Fin r) (j : Fin (n+1)) : Finset (Fin r) :=
  Finset.univ.filter (fun e => e ∉ Set.range E ∧ chronologicalGap E e=j)

theorem mem_chronologicalGapEdges {n r : ℕ} (E : Fin n ↪ Fin r) (j : Fin (n+1)) (e : Fin r) :
    e ∈ chronologicalGapEdges E j ↔ e ∉ Set.range E ∧ chronologicalGap E e=j := by
  simp [chronologicalGapEdges]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.ProtectedFreeEar

end

/-! ## `gap_boundaries` -/

section

/-! # Exact two boundaries of a computed chronological gap

For an increasing retained subword, each gap consists exactly of the
original edges between the incoming retained position and the next
retained edge (or the original last position). The interval length and
its original-edge enumeration have no independently selected addresses.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.ProtectedFreeEar

noncomputable def chronologicalGapRight {n r : ℕ} (E : Fin n ↪o Fin r)
    (j : Fin (n+1)) : Fin (r+1):=
  if hj : j.val< n then (E ⟨j.val,hj⟩).castSucc else Fin.last r

theorem retained_lt_iff_lt_chronologicalGap {n r : ℕ} (E : Fin n ↪o Fin r)
    (e : Fin r) (a : Fin n) :
    E a< e ↔ a.val<(chronologicalGap E.toEmbedding e).val := by
  exact (Fin.lt_card_filter_univ_iff_apply_of_imp (fun z : Fin n => E z< e)
    (fun i j hji hi => (E.monotone hji).trans_lt hi)).symm

theorem chronologicalGap_boundaries_le {n r : ℕ} (E : Fin n ↪o Fin r)
    (j : Fin (n+1)) :
    retainedPositionMap E.toEmbedding j≤ chronologicalGapRight E j := by
  by_cases hj0 : j.val=0
  · simp only [retainedPositionMap,dite_eq_left hj0]
    exact Fin.zero_le _
  · let a : Fin n:=⟨j.val-1,by have h:=j.isLt;omega⟩
    have hl : (retainedPositionMap E.toEmbedding j).val=(E a).val+1:=by
      simp only [retainedPositionMap,dite_eq_right hj0,Fin.val_succ]
      rfl
    change (retainedPositionMap E.toEmbedding j).val≤(chronologicalGapRight E j).val
    rw [hl]
    by_cases hj : j.val< n
    · rw [chronologicalGapRight,dite_eq_left hj]
      have hh : a< (⟨j.val,hj⟩ : Fin n):=by change j.val-1< j.val;omega
      have he:=E.strictMono hh
      exact Nat.succ_le_of_lt he
    · rw [chronologicalGapRight,dite_eq_right hj]
      exact (E a).isLt

theorem mem_chronologicalGapEdges_iff_boundaries {n r : ℕ} (E : Fin n ↪o Fin r)
    (j : Fin (n+1)) (e : Fin r) :
    e∈chronologicalGapEdges E.toEmbedding j ↔
      (retainedPositionMap E.toEmbedding j).val≤ e.val ∧
        e.val<(chronologicalGapRight E j).val := by
  classical
  rw [mem_chronologicalGapEdges]
  constructor
  · rintro ⟨hne,hgap⟩
    have htest (a : Fin n) : E a< e ↔ a.val< j.val:=by
      rw [retained_lt_iff_lt_chronologicalGap,hgap]
    constructor
    · by_cases hj0 : j.val=0
      · simp only [retainedPositionMap,dite_eq_left hj0,Fin.val_zero]
        exact Nat.zero_le _
      · rw [retainedPositionMap,dite_eq_right hj0]
        change (E ⟨j.val-1,by have h:=j.isLt;omega⟩).val+1≤ e.val
        exact Nat.succ_le_of_lt ((htest _).mpr (by change j.val-1< j.val;omega))
    · by_cases hj : j.val< n
      · rw [chronologicalGapRight,dite_eq_left hj]
        have hn : ¬E ⟨j.val,hj⟩< e:=(htest _).not.mpr (by change ¬j.val< j.val;omega)
        have hneq : e≠E ⟨j.val,hj⟩:=by
          intro h
          exact hne ⟨⟨j.val,hj⟩,h.symm⟩
        change e< E ⟨j.val,hj⟩
        exact lt_of_le_of_ne (le_of_not_gt hn) hneq
      · rw [chronologicalGapRight,dite_eq_right hj]
        exact e.isLt
  · rintro ⟨hl,hr⟩
    have htest (a : Fin n) : E a< e ↔ a.val< j.val:=by
      constructor
      · intro ha
        by_contra hn
        have hj : j.val< n:=by have h:=a.isLt;omega
        rw [chronologicalGapRight,dite_eq_left hj] at hr
        have he : E ⟨j.val,hj⟩≤ E a:=E.monotone (by change j.val≤ a.val;omega)
        exact (not_lt_of_ge he) (ha.trans (show e< E ⟨j.val,hj⟩ from hr))
      · intro ha
        have hj0 : j.val≠0:=by omega
        rw [retainedPositionMap,dite_eq_right hj0] at hl
        change (E ⟨j.val-1,by have h:=j.isLt;omega⟩).val+1≤ e.val at hl
        have he : E a≤ E ⟨j.val-1,by have h:=j.isLt;omega⟩:=
          E.monotone (by change a.val≤ j.val-1;omega)
        exact lt_of_le_of_lt he (show E ⟨j.val-1,by have h:=j.isLt;omega⟩< e from by omega)
    refine ⟨?_,?_⟩
    · rintro ⟨a,ha⟩
      change E a=e at ha
      by_cases hj : a.val< j.val
      · have h:= (htest a).mpr hj
        rw [ha] at h
        exact (lt_irrefl e) h
      · have h:= (htest a).mp
        have he : ¬E a< e:=by intro hh;exact hj (h hh)
        have hjn : j.val< n:=by have hh:=a.isLt;omega
        rw [chronologicalGapRight,dite_eq_left hjn] at hr
        have ho : E ⟨j.val,hjn⟩≤ E a:=E.monotone (by change j.val≤ a.val;omega)
        rw [ha] at ho
        exact (not_lt_of_ge ho) hr
    · apply Fin.ext
      change (Finset.univ.filter (fun a : Fin n => E a< e)).card=j.val
      have hs : Finset.univ.filter (fun a : Fin n => E a< e)=
          Finset.univ.filter (fun a : Fin n => a.val< j.val):=by
        ext a
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact htest a
      rw [hs,Fin.card_filter_val_lt,Nat.min_eq_right (by have h:=j.isLt;omega)]

noncomputable def chronologicalGapIntervalEquiv {n r : ℕ} (E : Fin n ↪o Fin r)
    (j : Fin (n+1)) :
    ↥(chronologicalGapEdges E.toEmbedding j) ≃
      Fin ((chronologicalGapRight E j).val-(retainedPositionMap E.toEmbedding j).val) where
  toFun e:=⟨e.val.val-(retainedPositionMap E.toEmbedding j).val,by
    have h:=(mem_chronologicalGapEdges_iff_boundaries E j e.val).mp e.property
    omega⟩
  invFun a:=⟨⟨(retainedPositionMap E.toEmbedding j).val+a.val,by
    have h:=a.isLt
    have ht:=(chronologicalGapRight E j).isLt
    omega⟩,(mem_chronologicalGapEdges_iff_boundaries E j _).mpr (by
      change (retainedPositionMap E.toEmbedding j).val≤
        (retainedPositionMap E.toEmbedding j).val+a.val ∧
        (retainedPositionMap E.toEmbedding j).val+a.val<(chronologicalGapRight E j).val
      have h:=a.isLt
      have hl:=chronologicalGap_boundaries_le E j
      change (retainedPositionMap E.toEmbedding j).val≤(chronologicalGapRight E j).val at hl
      constructor <;> omega)⟩
  left_inv e:=by
    apply Subtype.ext
    apply Fin.ext
    have h:=(mem_chronologicalGapEdges_iff_boundaries E j e.val).mp e.property
    dsimp
    omega
  right_inv a:=by
    apply Fin.ext
    dsimp
    omega

theorem chronologicalGapEdges_card_eq_boundaries {n r : ℕ} (E : Fin n ↪o Fin r)
    (j : Fin (n+1)) :
    (chronologicalGapEdges E.toEmbedding j).card=
      (chronologicalGapRight E j).val-(retainedPositionMap E.toEmbedding j).val := by
  have h:=Nat.card_congr (chronologicalGapIntervalEquiv E j)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_fin] using h

end EllipsoidFitting.Graph.VerticalRootPairGramWick.ProtectedFreeEar

end

/-! ## `gap_enumeration` -/

section

/-! # The actual increasing gap enumeration is its literal interval order

The canonical original-edge enumeration is identified with left plus the
true local ordinal. Equality follows from the proved exact interval range
and uniqueness of increasing finite enumerations, without a permutation
field or an assumed ordering correspondence.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.ProtectedFreeEar

theorem chronologicalGap_left_add_card_eq_right {n r : ℕ} (E : Fin n ↪o Fin r)
    (j : Fin (n+1)) :
    (retainedPositionMap E.toEmbedding j).val+(chronologicalGapEdges E.toEmbedding j).card=
      (chronologicalGapRight E j).val := by
  have h:=chronologicalGap_boundaries_le E j
  change (retainedPositionMap E.toEmbedding j).val≤(chronologicalGapRight E j).val at h
  rw [chronologicalGapEdges_card_eq_boundaries]
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick.ProtectedFreeEar

end

/-! ## `gap_prefix_sum` -/

section

/-! The computed chronological gap lengths recover the original increasing
retained positions by their actual prefix sum. No placement or decoder
map is supplied separately. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.ProtectedFreeEar

private theorem gap_Iio_succ {n : ℕ} (e : Fin n) :
    Finset.Iio e.succ=insert e.castSucc (Finset.Iio e.castSucc):=by
  ext i
  simp only [Finset.mem_Iio,Finset.mem_insert]
  constructor
  · intro h
    by_cases he : i=e.castSucc
    · exact Or.inl he
    · right
      have hv : i.val≠e.val:=fun h=>he (Fin.ext h)
      change i.val< e.val
      change i.val< e.val+1 at h
      omega
  · rintro (h|h)
    · subst i
      change e.val< e.val+1
      omega
    · change i.val< e.val+1
      change i.val< e.val at h
      omega

theorem retainedPositionMap_succ_gap {n r : ℕ} (E : Fin n ↪o Fin r) (e : Fin n) :
    (retainedPositionMap E.toEmbedding e.succ).val=
      (retainedPositionMap E.toEmbedding e.castSucc).val+
        (chronologicalGapEdges E.toEmbedding e.castSucc).card+1:=by
  have h:=chronologicalGap_left_add_card_eq_right E e.castSucc
  have hr : (chronologicalGapRight E e.castSucc).val=(E e).val:=by
    simp only [chronologicalGapRight,Fin.val_castSucc,dite_eq_left e.isLt]
  rw [hr] at h
  rw [retainedPositionMap_succ]
  change (E e).val+1=_
  omega

theorem retainedPositionMap_eq_index_add_gap_prefix {n r : ℕ} (E : Fin n ↪o Fin r)
    (j : Fin (n+1)) :
    (retainedPositionMap E.toEmbedding j).val=j.val+
      ∑i∈Finset.Iio j,(chronologicalGapEdges E.toEmbedding i).card:=by
  induction j using Fin.induction with
  | zero=>
    have h0 : Finset.Iio (0 : Fin (n+1))=∅:=by
      ext i
      simp only [Finset.mem_Iio]
      constructor
      · intro hi
        exfalso
        change i.val<0 at hi
        omega
      · intro hi
        exact False.elim (Finset.notMem_empty _ hi)
    rw [retainedPositionMap_zero]
    simp [h0]
  | succ e ih=>
    rw [retainedPositionMap_succ_gap,ih,gap_Iio_succ,
      Finset.sum_insert (by simp)]
    simp only [Fin.val_succ,Fin.val_castSucc]
    omega

theorem retainedEmbedding_eq_index_add_gap_prefix {n r : ℕ} (E : Fin n ↪o Fin r)
    (e : Fin n) :
    (E e).val=e.val+
      ∑i∈Finset.Iio e.succ,(chronologicalGapEdges E.toEmbedding i).card:=by
  have h:=retainedPositionMap_eq_index_add_gap_prefix E e.succ
  rw [retainedPositionMap_succ] at h
  change (E e).val+1=e.val+1+_ at h
  omega

theorem chronologicalGap_total_add_retained {n r : ℕ} (E : Fin n ↪o Fin r) :
    n+(∑i : Fin (n+1),(chronologicalGapEdges E.toEmbedding i).card)=r:=by
  have hI : insert (Fin.last n) (Finset.Iio (Fin.last n))=Finset.univ:=by
    ext i
    simp only [Finset.mem_insert,Finset.mem_Iio,Finset.mem_univ,iff_true]
    by_cases hi : i=Fin.last n
    · exact Or.inl hi
    · right
      have hv : i.val≠n:=fun h=>hi (Fin.ext h)
      have hb:=i.isLt
      change i.val< n
      omega
  have hs : (∑i : Fin (n+1),(chronologicalGapEdges E.toEmbedding i).card)=
      (chronologicalGapEdges E.toEmbedding (Fin.last n)).card+
        ∑i∈Finset.Iio (Fin.last n),(chronologicalGapEdges E.toEmbedding i).card:=by
    rw [←hI,Finset.sum_insert (by simp)]
  have hl:=chronologicalGap_left_add_card_eq_right E (Fin.last n)
  have hp:=retainedPositionMap_eq_index_add_gap_prefix E (Fin.last n)
  have hr : (chronologicalGapRight E (Fin.last n)).val=r:=by
    simp [chronologicalGapRight]
  rw [hr] at hl
  rw [hs]
  simp only [Fin.val_last] at hp
  omega

theorem chronologicalGap_total_eq_sub {n r : ℕ} (E : Fin n ↪o Fin r) :
    (∑i : Fin (n+1),(chronologicalGapEdges E.toEmbedding i).card)=r-n:=by
  have h:=chronologicalGap_total_add_retained E
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick.ProtectedFreeEar

end
