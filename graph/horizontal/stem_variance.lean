import graph.rooted.open_stem_payload_mass
import graph.horizontal.stem_proper_expansion
import graph.horizontal.scaling
import graph.variance.seminorm
import graph.very_long_seed_tail

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RootedStemPayload
open BipartiteShape

noncomputable def glueWrapIso {τ σ : FramedShape} :
    Iso τ.toShape σ.toShape ⊕ Iso τ.toShape.transpose σ.toShape →
      Iso τ.wrap.toShape σ.wrap.toShape :=
  Sum.elim FramedShape.wrapCongrIso FramedShape.wrapReverseIso

theorem glueWrapIso_injective (τ σ : FramedShape) :
    Function.Injective (@glueWrapIso τ σ) := by
  intro e f hef
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      congr 1
      apply Iso.ext
      · apply Equiv.ext
        intro a
        have h:=congrArg (fun g : Iso τ.wrap.toShape σ.wrap.toShape =>
          g.square (τ.wrapEmbedding.square a)) hef
        exact Fin.succ_injective _ h
      · apply Equiv.ext
        intro a
        have h:=congrArg (fun g : Iso τ.wrap.toShape σ.wrap.toShape =>
          g.circle (τ.wrapEmbedding.circle a)) hef
        exact Fin.succ_injective _ (Fin.succ_injective _ h)
    | inr f =>
      have h:=congrArg (fun g : Iso τ.wrap.toShape σ.wrap.toShape =>
        g.circle (τ.wrapEmbedding.circle τ.toShape.left)) hef
      change (FramedShape.wrapCongrIso e).circle (τ.wrapEmbedding.circle τ.toShape.left)=
        (FramedShape.wrapReverseIso f).circle (τ.wrapEmbedding.circle τ.toShape.left) at h
      rw [FramedShape.wrapCongrIso_circle_old,FramedShape.wrapReverseIso_circle_old,e.left] at h
      have hf : f.circle τ.toShape.left=σ.toShape.right:=f.right
      rw [hf] at h
      have hv:=congrArg Fin.val h
      change 0+1+1=1+1+1 at hv
      omega
  | inr e =>
    cases f with
    | inl f =>
      have h:=congrArg (fun g : Iso τ.wrap.toShape σ.wrap.toShape =>
        g.circle (τ.wrapEmbedding.circle τ.toShape.left)) hef
      change (FramedShape.wrapReverseIso e).circle (τ.wrapEmbedding.circle τ.toShape.left)=
        (FramedShape.wrapCongrIso f).circle (τ.wrapEmbedding.circle τ.toShape.left) at h
      rw [FramedShape.wrapReverseIso_circle_old,FramedShape.wrapCongrIso_circle_old,f.left] at h
      have he : e.circle τ.toShape.left=σ.toShape.right:=e.right
      rw [he] at h
      have hv:=congrArg Fin.val h
      change 1+1+1=0+1+1 at hv
      omega
    | inr f =>
      congr 1
      apply Iso.ext
      · apply Equiv.ext
        intro a
        have h:=congrArg (fun g : Iso τ.wrap.toShape σ.wrap.toShape =>
          g.square (τ.wrapEmbedding.square a)) hef
        exact Fin.succ_injective _ h
      · apply Equiv.ext
        intro a
        have h:=congrArg (fun g : Iso τ.wrap.toShape σ.wrap.toShape =>
          g.circle (τ.wrapEmbedding.circle a)) hef
        exact Fin.succ_injective _ (Fin.succ_injective _ h)

theorem wrapIso_card_eq (τ σ : FramedShape) :
    Fintype.card (Iso τ.wrap.toShape σ.wrap.toShape)=
      Fintype.card (Iso τ.toShape σ.toShape)+Fintype.card (Iso τ.toShape.transpose σ.toShape) := by
  apply Nat.le_antisymm (wrapIso_card_le τ σ)
  simpa only [Fintype.card_sum] using
    Fintype.card_le_of_injective (@glueWrapIso τ σ) (glueWrapIso_injective τ σ)

end EllipsoidFitting.Graph.RootedStemPayload

open Matrix
open scoped BigOperators Classical

open Matrix
open scoped BigOperators Classical
