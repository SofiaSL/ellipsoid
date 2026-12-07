import graph.offdiag.gram.pure.source_prefix
import graph.offdiag.gram.source.gap_successor

/-!
# Source prefix

This module collects the following part (the basic slice, embedding, prefix and
highest-gap lemmas live in `graph.offdiag.gram.pure.source_prefix`):

- `source_prefix`: Sorted original source prefixes with arbitrary enriched attachments
-/

/-! ## `source_prefix` -/

section

/-! # Sorted original source prefixes with arbitrary enriched attachments

The count is the cardinality of the actual original source set. No bare
cycle, even cardinality, empty attachment set or chosen normalization
history is required. Exact original gap erasure determines the child
source count, root and sorted prefix directly from its source image.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramCoreSourcePrefix_zero_all_core {q : ℕ}
    (A : GramMinimalConfiguration q) (hA : GramCoreSourcePrefix q 0 0 A) :
    ∀v : GramIntrinsicDamagedVertex A.1,GramIntrinsicBridgeCore A.1 v := by
  obtain ⟨hP,hs⟩:=hA
  have he : (fun j=>gramCoreSourceOrderEmbedding A hP j)=id := by
    funext j
    apply Fin.ext
    change (gramCoreSourceOrderEmbedding A hP j).val=j.val
    simpa only [Nat.add_zero] using hs j (Nat.zero_le _)
  apply gramIntrinsicCoreSourcePorts_full_of_eq_univ A.1 A.2.val
  rw [←gramCoreSourceOrderEmbedding_image A hP]
  change Finset.univ.image (fun j=>gramCoreSourceOrderEmbedding A hP j)=Finset.univ
  rw [he,Finset.image_id]

theorem gramRootedCoreSourceSlice_of_afterShift {q k l : ℕ}
    (A : GramMinimalConfiguration k) (hA : GramRootedCoreSourceSlice q A)
    (Q : GramMinimalConfiguration l) (a t : ℕ)
    (hs : gramIntrinsicCoreSourceValues A.1=(gramIntrinsicCoreSourceValues Q.1).image
      (gramSourceAfterShift a t)) : GramRootedCoreSourceSlice q Q := by
  have hcA : (gramIntrinsicCoreSourceValues A.1).card=q:=by
    rw [gramIntrinsicCoreSourceValues,Finset.card_image_of_injective _ Fin.val_injective,hA.1]
  have hcQ : (gramIntrinsicCoreSourceValues Q.1).card=q:=by
    rw [hs,Finset.card_image_of_injective _ (gramSourceAfterShift_strictMono a t).injective] at hcA
    exact hcA
  refine ⟨?_,?_⟩
  · rw [gramIntrinsicCoreSourceValues,Finset.card_image_of_injective _ Fin.val_injective] at hcQ
    exact hcQ
  · obtain ⟨r,hr0,hr⟩:=hA.2
    have hv : 0∈gramIntrinsicCoreSourceValues A.1:=Finset.mem_image.mpr ⟨r,hr,hr0⟩
    rw [hs] at hv
    obtain ⟨y,hy,he⟩:=Finset.mem_image.mp hv
    have hy0 : y=0:=by
      dsimp [gramSourceAfterShift] at he
      split_ifs at he <;> omega
    obtain ⟨j,hj,hjv⟩:=Finset.mem_image.mp hy
    exact ⟨j,hjv.trans hy0,hj⟩

theorem gramCoreSourceOrderEmbedding_afterShift {q k l : ℕ}
    (A : GramMinimalConfiguration k) (hA : GramRootedCoreSourceSlice q A)
    (Q : GramMinimalConfiguration l) (hQ : GramRootedCoreSourceSlice q Q)
    (a t : ℕ) (hs : gramIntrinsicCoreSourceValues A.1=
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift a t))
    (j : Fin (q)) :
    (gramCoreSourceOrderEmbedding A hA j).val=
      gramSourceAfterShift a t (gramCoreSourceOrderEmbedding Q hQ j).val := by
  have hc : (gramIntrinsicCoreSourceValues A.1).card=q := by
    rw [gramIntrinsicCoreSourceValues,Finset.card_image_of_injective _ Fin.val_injective,hA.1]
  have hleft : (fun x : Fin (q)=>(gramCoreSourceOrderEmbedding A hA x).val)=
      (gramIntrinsicCoreSourceValues A.1).orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique hc
    · intro x
      exact Finset.mem_image.mpr ⟨_,gramCoreSourceOrderEmbedding_mem A hA x,rfl⟩
    · exact Fin.val_strictMono.comp (gramCoreSourceOrderEmbedding A hA).strictMono
  have hright : (fun x : Fin (q)=>
      gramSourceAfterShift a t (gramCoreSourceOrderEmbedding Q hQ x).val)=
      (gramIntrinsicCoreSourceValues A.1).orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique hc
    · intro x
      rw [hs]
      exact Finset.mem_image.mpr ⟨_,
        Finset.mem_image.mpr ⟨_,gramCoreSourceOrderEmbedding_mem Q hQ x,rfl⟩,rfl⟩
    · exact (gramSourceAfterShift_strictMono a t).comp
        (Fin.val_strictMono.comp (gramCoreSourceOrderEmbedding Q hQ).strictMono)
  exact congrFun (hleft.trans hright.symm) j

theorem gramCoreSourcePrefix_of_gap_erasure {q r n t : ℕ}
    (A : GramMinimalConfiguration (q+n)) (hA : GramRootedCoreSourceSlice q A)
    (hsuffix : ∀j : Fin (q),r+1≤ j.val → (gramCoreSourceOrderEmbedding A hA j).val=j.val+n)
    (hr : r< q) (ht : t≤ n)
    (hhead : (gramCoreSourceOrderEmbedding A hA ⟨r,hr⟩).val+t=r+n)
    (Q : GramMinimalConfiguration (q+(n-t)))
    (hs : gramIntrinsicCoreSourceValues A.1=(gramIntrinsicCoreSourceValues Q.1).image
      (gramSourceAfterShift (gramCoreSourceOrderEmbedding A hA ⟨r,hr⟩).val t)) :
    GramCoreSourcePrefix q r (n-t) Q := by
  let a:=(gramCoreSourceOrderEmbedding A hA ⟨r,hr⟩).val
  have hP : GramRootedCoreSourceSlice q Q := gramRootedCoreSourceSlice_of_afterShift A hA Q a t hs
  have hmap (j : Fin (q)) := gramCoreSourceOrderEmbedding_afterShift A hA Q hP a t hs j
  refine ⟨hP,?_⟩
  intro j hj
  by_cases he : j.val=r
  · have hjr : j=⟨r,hr⟩:=Fin.ext he
    subst j
    have hm:=hmap ⟨r,hr⟩
    change a=gramSourceAfterShift a t (gramCoreSourceOrderEmbedding Q hP ⟨r,hr⟩).val at hm
    dsimp [gramSourceAfterShift] at hm
    split_ifs at hm <;> dsimp [a] at * <;> omega
  · have hlt : (⟨r,hr⟩ : Fin (q))< j := by change r< j.val;omega
    have hmono:=(gramCoreSourceOrderEmbedding A hA).strictMono hlt
    change a<(gramCoreSourceOrderEmbedding A hA j).val at hmono
    have hv:=hsuffix j (by omega)
    have hm:=hmap j
    rw [hv] at hm hmono
    dsimp [gramSourceAfterShift] at hm
    split_ifs at hm <;> omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
