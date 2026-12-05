import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Set
import graph.horizontal.varying_chain_moment_domination

/-!
# Exact horizontal chain labels

This module collects the following parts, each in its own section:

- `embedding_kernel_descent`: Exact descent of injective labels through a surjective placement
- `embedding_restriction_sum`: Exact finite extension counts for injective labels
- `exact_horizontal_chain_labels`: Exact original-factor labeling range of an injective chain
-/

/-! ## `embedding_kernel_descent` -/

section

/-!
# Exact descent of injective labels through a surjective placement

A labeling of occurrences descends to an injective labeling of placed
vertices precisely when its equality kernel is the placement kernel.
This keeps both the required glues and the forbidden extra collisions.
-/

namespace EllipsoidFitting.Graph.KernelDescent

noncomputable def descendEmbedding {A B C : Type*} (place : A → B)
    (hplace : Function.Surjective place) (label : A → C)
    (hkernel : ∀ a b, label a=label b ↔ place a=place b) : B ↪ C where
  toFun b := label (Classical.choose (hplace b))
  inj' := by
    intro b c hbc
    have he := (hkernel _ _).mp hbc
    simpa only [Classical.choose_spec (hplace b),Classical.choose_spec (hplace c)] using he

@[simp] theorem descendEmbedding_place {A B C : Type*} (place : A → B)
    (hplace : Function.Surjective place) (label : A → C)
    (hkernel : ∀ a b, label a=label b ↔ place a=place b) (a : A) :
    descendEmbedding place hplace label hkernel (place a)=label a :=
  (hkernel _ a).mpr (Classical.choose_spec (hplace (place a)))

end EllipsoidFitting.Graph.KernelDescent

end

/-! ## `embedding_restriction_sum` -/

section

/-!
# Exact finite extension counts for injective labels

A function depending only on a prescribed restriction of an injective label
sums with the exact falling-factorial count of labels on the complement.
This includes empty labeling spaces and requires no dimension inequality.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

noncomputable def embeddingDomainSplit {B V : Type*} (ι : B ↪ V) :
    B ⊕ ↥(Set.range ι)ᶜ ≃ V :=
  (Equiv.sumCongr (Equiv.ofInjective ι ι.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range ι))

@[simp] theorem embeddingDomainSplit_inl {B V : Type*} (ι : B ↪ V) (b : B) :
    embeddingDomainSplit ι (Sum.inl b) = ι b := rfl

theorem sum_embeddings_sum_restrict {B A C : Type*}
    [Fintype B] [Fintype A] [Fintype C] (F : (B ↪ C) → ℝ) :
    (∑ L : B ⊕ A ↪ C, F (Function.Embedding.inl.trans L)) =
      ((Fintype.card C-Fintype.card B).descFactorial (Fintype.card A) : ℝ) *
        ∑ e : B ↪ C, F e := by
  classical
  let E := (Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted :
    (B ⊕ A ↪ C) ≃ Σ e : B ↪ C, A ↪ ↥(Set.range e)ᶜ)
  calc
    _ = ∑ z : Σ e : B ↪ C, A ↪ ↥(Set.range e)ᶜ, F z.1 := by
      apply Fintype.sum_equiv E
      intro L
      rfl
    _ = _ := by
      simp only [Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,Fintype.card_embedding_eq,Fintype.card_compl_set,
        Fintype.card_range,← Finset.mul_sum]

theorem sum_embeddings_restrict {B V C : Type*}
    [Fintype B] [Fintype V] [Fintype C]
    (ι : B ↪ V) (F : (B ↪ C) → ℝ) :
    (∑ L : V ↪ C, F (ι.trans L)) =
      ((Fintype.card C-Fintype.card B).descFactorial
        (Fintype.card V-Fintype.card B) : ℝ) * ∑ e : B ↪ C, F e := by
  classical
  let E := Equiv.embeddingCongr (embeddingDomainSplit ι) (Equiv.refl C)
  calc
    _ = ∑ L : B ⊕ ↥(Set.range ι)ᶜ ↪ C,
        F (Function.Embedding.inl.trans L) := by
      apply Fintype.sum_equiv E.symm
      intro L
      rfl
    _ = _ := by
      rw [sum_embeddings_sum_restrict]
      simp only [Fintype.card_compl_set,Fintype.card_range]

theorem sum_two_embeddings_restrict {B V C B' V' C' : Type*}
    [Fintype B] [Fintype V] [Fintype C]
    [Fintype B'] [Fintype V'] [Fintype C']
    (ι : B ↪ V) (κ : B' ↪ V') (F : (B ↪ C) → (B' ↪ C') → ℝ) :
    (∑ L : V ↪ C, ∑ R : V' ↪ C', F (ι.trans L) (κ.trans R)) =
      ((Fintype.card C-Fintype.card B).descFactorial
        (Fintype.card V-Fintype.card B) : ℝ) *
      ((Fintype.card C'-Fintype.card B').descFactorial
        (Fintype.card V'-Fintype.card B') : ℝ) * ∑ e, ∑ f, F e f := by
  classical
  rw [sum_embeddings_restrict ι (fun e => ∑ R : V' ↪ C', F e (κ.trans R))]
  simp_rw [sum_embeddings_restrict κ]
  rw [← Finset.mul_sum,mul_assoc]

end EllipsoidFitting.Graph

end

/-! ## `exact_horizontal_chain_labels` -/

section

/-!
# Exact original-factor labeling range of an injective chain

All required consecutive glues and all forbidden extra collisions are encoded
by equality of the original-label kernel and the concrete chain-placement
kernel. This characterizes the range in both directions and yields an exact
finite matrix sum over original-factor atoms, not merely a domination.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalChainLabelsExact

open BipartiteShape FramedShape HorizontalChainGeometry HorizontalChainMoments
  OriginalEstimatesProof KernelDescent

def squarePlacement (n : ℕ) (τ : Fin (n+1) → FramedShape)
    (a : SquareOccurrence (fun i => (τ i).toShape)) :
    Fin (chain (List.ofFn τ)).toShape.squares := (actualEmbedding (n+1) τ a.1).square a.2

def circlePlacement (n : ℕ) (τ : Fin (n+1) → FramedShape)
    (a : CircleOccurrence (fun i => (τ i).toShape)) :
    Fin (chain (List.ofFn τ)).toShape.circles := (actualEmbedding (n+1) τ a.1).circle a.2

theorem squarePlacement_surjective (n : ℕ) (τ : Fin (n+1) → FramedShape) :
    Function.Surjective (squarePlacement n τ) := by
  intro b
  obtain ⟨i,a,ha⟩ := actual_square_cover (n+1) τ b
  exact ⟨⟨i,a⟩,ha⟩

theorem circlePlacement_surjective (n : ℕ) (τ : Fin (n+1) → FramedShape) :
    Function.Surjective (circlePlacement n τ) := by
  intro b
  obtain ⟨i,a,ha⟩ := actual_circle_cover (n+1) τ (by omega) b
  exact ⟨⟨i,a⟩,ha⟩

abbrev FactorLabels {d m n : ℕ} (τ : Fin (n+1) → FramedShape) :=
  ∀ i, EllipsoidFitting.Graph.BipartiteShape.Labeling (τ i).toShape d m

def HasChainKernel {d m n : ℕ} (τ : Fin (n+1) → FramedShape)
    (L : FactorLabels (d := d) (m := m) τ) : Prop :=
  (∀ a b : SquareOccurrence (fun i => (τ i).toShape),
    (L a.1).1 a.2=(L b.1).1 b.2 ↔ squarePlacement n τ a=squarePlacement n τ b) ∧
  (∀ a b : CircleOccurrence (fun i => (τ i).toShape),
    (L a.1).2 a.2=(L b.1).2 b.2 ↔ circlePlacement n τ a=circlePlacement n τ b)

theorem restrict_hasChainKernel {d m n : ℕ} (τ : Fin (n+1) → FramedShape)
    (L : EllipsoidFitting.Graph.BipartiteShape.Labeling (chain (List.ofFn τ)).toShape d m) :
    HasChainKernel τ (restrictChainLabels τ L) := by
  constructor
  · intro a b
    exact L.1.injective.eq_iff
  · intro a b
    exact L.2.injective.eq_iff

noncomputable def descendFactorLabels {d m n : ℕ} (τ : Fin (n+1) → FramedShape)
    (L : FactorLabels (d := d) (m := m) τ) (hL : HasChainKernel τ L) :
    EllipsoidFitting.Graph.BipartiteShape.Labeling (chain (List.ofFn τ)).toShape d m :=
  (descendEmbedding (squarePlacement n τ) (squarePlacement_surjective n τ)
    (fun a => (L a.1).1 a.2) hL.1,
   descendEmbedding (circlePlacement n τ) (circlePlacement_surjective n τ)
    (fun a => (L a.1).2 a.2) hL.2)

theorem restrict_descendFactorLabels {d m n : ℕ} (τ : Fin (n+1) → FramedShape)
    (L : FactorLabels (d := d) (m := m) τ) (hL : HasChainKernel τ L) :
    restrictChainLabels τ (descendFactorLabels τ L hL)=L := by
  funext i
  apply Prod.ext
  · apply Function.Embedding.ext
    intro a
    exact descendEmbedding_place (squarePlacement n τ) (squarePlacement_surjective n τ)
      (fun a => (L a.1).1 a.2) hL.1 ⟨i,a⟩
  · apply Function.Embedding.ext
    intro a
    exact descendEmbedding_place (circlePlacement n τ) (circlePlacement_surjective n τ)
      (fun a => (L a.1).2 a.2) hL.2 ⟨i,a⟩

/-- Every compatible original labeling comes from exactly one actual chain
labeling. Its compatibility condition depends only on literal label equalities. -/
noncomputable def chainFactorLabelingEquiv {d m n : ℕ} (τ : Fin (n+1) → FramedShape) :
    EllipsoidFitting.Graph.BipartiteShape.Labeling (chain (List.ofFn τ)).toShape d m ≃
      {L : FactorLabels (d := d) (m := m) τ // HasChainKernel τ L} where
  toFun L := ⟨restrictChainLabels τ L,restrict_hasChainKernel τ L⟩
  invFun L := descendFactorLabels τ L.val L.property
  left_inv L := restrictChainLabels_injective τ
    (restrict_descendFactorLabels τ (restrictChainLabels τ L) (restrict_hasChainKernel τ L))
  right_inv L := Subtype.ext (restrict_descendFactorLabels τ L.val L.property)

end EllipsoidFitting.Graph.HorizontalChainLabelsExact

end
