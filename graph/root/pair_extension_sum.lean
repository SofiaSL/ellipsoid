import graph.two.slot_circle_cycle_recovery
import graph.exact_horizontal_chain_labels

/-! # Exact summation of the two literal new root coordinates

The equivalence retains the entire original source embedding. The two new
coordinates form their actual ordered injection into its complement.
Summing the original higher-Hermite factor therefore gives a signed norm
polynomial without taking absolute values of source coefficients.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.PairLinearization

noncomputable def rootTwoDomain (n : ℕ) : Fin n ⊕ Fin 2 ≃ Fin (n+2) :=
  (Equiv.sumComm _ _).trans
    ((finSumFinEquiv : Fin 2 ⊕ Fin n ≃ Fin (2+n)).trans (finCongr (Nat.add_comm 2 n)))

noncomputable def rootTwoExtensionEquiv (n d : ℕ) :
    (Fin (n+2) ↪ Fin d) ≃ Σ c : Fin n ↪ Fin d, Fin 2 ↪ ↥(Set.range c)ᶜ :=
  (Equiv.embeddingCongr (rootTwoDomain n) (Equiv.refl (Fin d))).symm.trans
    Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted

theorem rootTwoExtensionEquiv_source {n d : ℕ} (C : Fin (n+2) ↪ Fin d) :
    (rootTwoExtensionEquiv n d C).1=Fin.Embedding.tail (Fin.Embedding.tail C) := by
  apply Function.Embedding.ext
  intro a
  change C (rootTwoDomain n (Sum.inl a))=C a.succ.succ
  apply congrArg C
  apply Fin.ext
  change 2+a.val=a.val+1+1
  omega

theorem rootTwoExtensionEquiv_zero {n d : ℕ} (C : Fin (n+2) ↪ Fin d) :
    ((rootTwoExtensionEquiv n d C).2 0).val=C 0 := rfl

theorem rootTwoExtensionEquiv_one {n d : ℕ} (C : Fin (n+2) ↪ Fin d) :
    ((rootTwoExtensionEquiv n d C).2 1).val=C 1 := rfl

end EllipsoidFitting.Graph.PairLinearization
