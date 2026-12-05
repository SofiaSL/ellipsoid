import graph.local_group_support_code
import Mathlib.Data.List.ReduceOption
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Setoid.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import graph.exact_horizontal_chain_labels
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Prod

/-!
# Pointed label gluing

This module collects the following parts, each in its own section:

- `matrix_open_walk_sum`: The literal open-walk sum is the actual matrix-power response
- `partition_refinement_fiber_excess`: Exact excess ledger under a genuine coarsening of a finite partition. The restricted fine classes are reconstructed by the canonical quotient sigma equivalence. No number of components or local excess
- `pointed_embedding_count`: Injective labels with one prescribed coordinate
- `pointed_label_gluing`: Exact labels on two finite domains sharing one root
-/

/-! ## `matrix_open_walk_sum` -/

section

/-! # The literal open-walk sum is the actual matrix-power response

Both endpoint weights and every intermediate vertex are summed exactly.
The zero-length walk is included. This finite algebraic identity contains
no independence, path injection, kernel or response estimate premise.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph

private def openWalkConsEquiv (α : Type*) (n : ℕ) :
    (Fin (n+1)→α) ≃ α×(Fin n→α) where
  toFun A:=(A 0,fun i=>A i.succ)
  invFun x:=Fin.cons x.1 x.2
  left_inv A:=by funext i;exact Fin.cases rfl (fun _=>rfl) i
  right_inv x:=by cases x;rfl

theorem fin_function_sum_cons {α : Type*} [Fintype α] (n : ℕ)
    (F : (Fin (n+1)→α)→ℝ) :
    (∑A : Fin (n+1)→α,F A)=∑a : α,∑t : Fin n→α,F (Fin.cons a t):=by
  rw [←(openWalkConsEquiv α n).symm.sum_comp F,Fintype.sum_prod_type]
  rfl

def matrixOpenWalkWeight {α : Type*} (M : Matrix α α ℝ) {n : ℕ} (A : Fin (n+1)→α) : ℝ:=
  ∏e : Fin n,M (A e.castSucc) (A e.succ)

theorem matrixOpenWalkWeight_cons {α : Type*} (M : Matrix α α ℝ) {n : ℕ}
    (a : α) (A : Fin (n+1)→α) :
    matrixOpenWalkWeight M (Fin.cons a A)=M a (A 0)*matrixOpenWalkWeight M A:=by
  unfold matrixOpenWalkWeight
  rw [Fin.prod_univ_succ]
  rfl

theorem matrix_open_walk_fixed_start {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (g : α→ℝ) (n : ℕ) (a : α) :
    (∑t : Fin n→α,matrixOpenWalkWeight M (Fin.cons a t)*
      g ((Fin.cons a t : Fin (n+1)→α) (Fin.last n)))=((M^n)*ᵥg) a:=by
  induction n generalizing a with
  | zero=>simp [matrixOpenWalkWeight]
  | succ n ih=>
    rw [fin_function_sum_cons]
    simp only [matrixOpenWalkWeight_cons]
    have hl:(Fin.last (n+1) : Fin (n+2))=(Fin.last n).succ:=rfl
    simp only [hl,Fin.cons_succ]
    calc
      _=∑b : α,M a b*(∑t : Fin n→α,matrixOpenWalkWeight M (Fin.cons b t)*
          g ((Fin.cons b t : Fin (n+1)→α) (Fin.last n))):=by
        simp only [Fin.cons_zero,Finset.mul_sum,mul_assoc]
      _=∑b : α,M a b*(((M^n)*ᵥg) b):=by simp_rw [ih]
      _=((M^(n+1))*ᵥg) a:=by
        change (M*ᵥ((M^n)*ᵥg)) a=_
        rw [Matrix.mulVec_mulVec,pow_succ']

theorem matrix_open_walk_sum {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (f g : α→ℝ) (n : ℕ) :
    (∑A : Fin (n+1)→α,f (A 0)*
      (∏e : Fin n,M (A e.castSucc) (A e.succ))*g (A (Fin.last n)))=
      ∑a : α,f a*(((M^n)*ᵥg) a):=by
  change (∑A : Fin (n+1)→α,f (A 0)*matrixOpenWalkWeight M A*g (A (Fin.last n)))=_
  rw [fin_function_sum_cons]
  simp only [Fin.cons_zero]
  calc
    _=∑a : α,f a*(∑t : Fin n→α,matrixOpenWalkWeight M (Fin.cons a t)*
        g ((Fin.cons a t : Fin (n+1)→α) (Fin.last n))):=by simp only [Finset.mul_sum,mul_assoc]
    _=_:=by simp_rw [matrix_open_walk_fixed_start]

end EllipsoidFitting.Graph

end

/-! ## `partition_refinement_fiber_excess` -/

section

/-! Exact excess ledger under a genuine coarsening of a finite partition.
The restricted fine classes are reconstructed by the canonical quotient
sigma equivalence. No number of components or local excess is supplied. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FinitePartitionLoss
variable {V : Type*} [Fintype V]
noncomputable local instance refinementQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

end EllipsoidFitting.Graph.FinitePartitionLoss

end

/-! ## `pointed_embedding_count` -/

section

/-!
# Injective labels with one prescribed coordinate
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

theorem sum_embeddings_fixed_value {V C : Type*} [Fintype V] [Fintype C]
    (v : V) (c : C) :
    (∑ L : V ↪ C, if L v=c then (1:ℝ) else 0) =
      ((Fintype.card C-1).descFactorial (Fintype.card V-1) : ℝ) := by
  classical
  let ι : Unit ↪ V := ⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _⟩
  have hs : (∑ e : Unit ↪ C, if e ()=c then (1:ℝ) else 0) = 1 := by
    calc
      _ = ∑ x : C, if x=c then (1:ℝ) else 0 := by
        apply Fintype.sum_equiv Equiv.embeddingUnique
        intro e
        rfl
      _ = 1 := by simp
  have h := sum_embeddings_restrict ι
    (fun e : Unit ↪ C => if e ()=c then (1:ℝ) else 0)
  change (∑ L : V ↪ C, if L v=c then (1:ℝ) else 0) =
    ((Fintype.card C-1).descFactorial (Fintype.card V-1) : ℝ) *
      (∑ e : Unit ↪ C, if e ()=c then (1:ℝ) else 0) at h
  rw [hs,mul_one] at h
  exact h

end EllipsoidFitting.Graph

end

/-! ## `pointed_label_gluing` -/

section

/-! # Exact labels on two finite domains sharing one root

Numerical labels may coincide arbitrarily away from the common root.
The common root is counted once, including empty numerical alphabets.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev SharedRootLabels {A B : Type*} (a : A) (b : B) (X : Type*) :=
  {l : (A → X) × (B → X) // l.1 a = l.2 b}

noncomputable def sharedRootLabelsEquiv {A B X : Type*} (a : A) (b : B) :
    SharedRootLabels a b X ≃ ({x : A // x ≠ a} → X) × (B → X) where
  toFun l := (fun x => l.val.1 x, l.val.2)
  invFun l := ⟨(fun x => if h : x = a then l.2 b else l.1 ⟨x,h⟩,l.2),by simp⟩
  left_inv l := by
    apply Subtype.ext
    apply Prod.ext
    · funext x
      by_cases h : x = a
      · subst x
        simpa using l.property.symm
      · simp [h]
    · rfl
  right_inv l := by
    apply Prod.ext
    · funext x
      simp [x.property]
    · rfl

theorem natCard_ne_point {A : Type*} [Finite A] (a : A) :
    Nat.card {x : A // x ≠ a} = Nat.card A - 1 := by
  classical
  let : Fintype A := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  simp

/-- A concrete quotient domain for joining two roots. The second root is
represented by the first root, and every other class remains separate. -/
abbrev SharedRootDomain {A B : Type*} (_a : A) (b : B) := A ⊕ {y : B // y ≠ b}

noncomputable def sharedRootRight {A B : Type*} (a : A) (b : B) (y : B) :
    SharedRootDomain a b :=
  if h : y = b then .inl a else .inr ⟨y,h⟩

@[simp] theorem sharedRootRight_root {A B : Type*} (a : A) (b : B) :
    sharedRootRight a b b = .inl a := by simp [sharedRootRight]

theorem sharedRootRight_injective {A B : Type*} (a : A) (b : B) :
    Function.Injective (sharedRootRight a b) := by
  intro x y h
  by_cases hx : x = b <;> by_cases hy : y = b
  · exact hx.trans hy.symm
  · simp [sharedRootRight,hx,hy] at h
  · simp [sharedRootRight,hx,hy] at h
  · have hh : (⟨x,hx⟩ : {y : B // y ≠ b}) = ⟨y,hy⟩ := by
      simpa only [sharedRootRight,dite_eq_right hx,dite_eq_right hy,Sum.inr.injEq] using h
    exact congrArg Subtype.val hh

theorem sharedRoot_inl_eq_right {A B : Type*} (a : A) (b : B) (x : A) (y : B) :
    Sum.inl x = sharedRootRight a b y ↔ x = a ∧ y = b := by
  by_cases hy : y = b
  · subst y
    simp
  · simp [sharedRootRight,hy]

theorem sharedRootDomain_card {A B : Type*} [Finite A] [Finite B]
    (a : A) (b : B) :
    Nat.card (SharedRootDomain a b) = Nat.card A + Nat.card B - 1 := by
  have hB : 1 ≤ Nat.card B := by
    let : Nonempty B := ⟨b⟩
    exact Nat.card_pos
  rw [Nat.card_sum,natCard_ne_point]
  omega

/-- Functions on the joined domain are exactly two arbitrary functions
agreeing at the common root. Values elsewhere need not be distinct. -/
noncomputable def sharedRootDomainLabelEquiv {A B X : Type*} (a : A) (b : B) :
    (SharedRootDomain a b → X) ≃ SharedRootLabels a b X where
  toFun f := ⟨(fun x => f (.inl x),fun y => f (sharedRootRight a b y)),by simp⟩
  invFun l := Sum.elim l.val.1 (fun y => l.val.2 y.val)
  left_inv f := by
    funext x
    cases x with
    | inl x => rfl
    | inr y =>
      change f (sharedRootRight a b y.val)=f (.inr y)
      simp only [sharedRootRight,dite_eq_right y.property]
  right_inv l := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext y
      by_cases hy : y=b
      · subst y
        simpa only [sharedRootRight_root,Sum.elim_inl] using l.property
      · simp only [sharedRootRight,dite_eq_right hy,Sum.elim_inr]

end EllipsoidFitting.Graph.CompressedLiftGram

end
