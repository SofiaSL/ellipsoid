import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Incidence

This module collects the following parts, each in its own section:

- `gradient_rank`: The exact rank of a finite incidence gradient
- `dual_euler`: Euler's cardinal bound for two actual orthogonal incidence gradients
-/

/-! ## `gradient_rank` -/

section

/-! # The exact rank of a finite incidence gradient

The kernel consists exactly of functions on the actual generated vertex
components. This is the linear algebra ingredient for the three-matching
Euler inequality, over arbitrary fields including characteristic two.
-/

open Matrix Module
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteIncidence
variable {V E K : Type*} [Fintype V] [Fintype E] [Field K]

inductive EdgeStep (left right : E→ V) : V→ V→ Prop
  | edge (e : E) : EdgeStep left right (left e) (right e)

def componentSetoid (left right : E→ V) : Setoid V :=
  Relation.EqvGen.setoid (EdgeStep left right)

noncomputable instance componentFintype (left right : E→ V) :
    Fintype (Quotient (componentSetoid left right)) := Fintype.ofFinite _

omit [Fintype V] [Fintype E] in
noncomputable def gradient (left right : E→ V) : (V→ K) →ₗ[K] (E→ K) where
  toFun f e := f (left e)-f (right e)
  map_add' f g := by funext e;simp;ring
  map_smul' a f := by funext e;simp;ring

omit [Fintype V] [Fintype E] in
theorem mem_gradient_ker_iff (left right : E→ V) (f : V→ K) :
    f∈LinearMap.ker (gradient left right) ↔ ∀e,f (left e)=f (right e) := by
  simp only [LinearMap.mem_ker,gradient,LinearMap.coe_mk,AddHom.coe_mk,
    funext_iff,Pi.zero_apply,sub_eq_zero]

omit [Fintype V] [Fintype E] in
theorem gradient_ker_preserves_components (left right : E→ V) (f : V→ K)
    (hf : f∈LinearMap.ker (gradient left right)) :
    componentSetoid left right ≤ Setoid.ker f := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge e => exact (mem_gradient_ker_iff left right f).mp hf e

noncomputable def kernelComponentEquiv (left right : E→ V) :
    (Quotient (componentSetoid left right)→ K) ≃ₗ[K] LinearMap.ker (gradient (K := K) left right) where
  toFun g := ⟨fun v=>g (Quotient.mk _ v),by
    apply (mem_gradient_ker_iff left right _).mpr
    intro e
    exact congrArg g (Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge e)))⟩
  invFun f := Quotient.lift f.val (fun _ _ h=>gradient_ker_preserves_components left right f.val f.property h)
  left_inv g := by
    funext q
    induction q using Quotient.inductionOn with
    | h v => rfl
  right_inv f := by apply Subtype.ext;funext v;rfl
  map_add' f g := by apply Subtype.ext;funext v;rfl
  map_smul' a f := by apply Subtype.ext;funext v;rfl

omit [Fintype E] in
theorem finrank_gradient_ker (left right : E→ V) :
    finrank K (LinearMap.ker (gradient (K := K) left right))=
      Fintype.card (Quotient (componentSetoid left right)) := by
  rw [←(kernelComponentEquiv (K := K) left right).finrank_eq]
  exact finrank_fintype_fun_eq_card K

omit [Fintype E] in
theorem finrank_gradient_range_add_components (left right : E→ V) :
    finrank K (LinearMap.range (gradient (K := K) left right))+
      Fintype.card (Quotient (componentSetoid left right))=Fintype.card V := by
  rw [←finrank_gradient_ker (K := K) left right,
    LinearMap.finrank_range_add_finrank_ker,finrank_fintype_fun_eq_card]

noncomputable def gradientMatrix (left right : E→ V) : Matrix E V K :=
  LinearMap.toMatrix' (gradient left right)

omit [Fintype E] in
theorem gradientMatrix_rank_add_components (left right : E→ V) :
    (gradientMatrix (K := K) left right).rank+
      Fintype.card (Quotient (componentSetoid left right))=Fintype.card V := by
  have hmap : (gradientMatrix (K := K) left right).mulVecLin=gradient left right := by
    rw [←Matrix.toLin'_apply',gradientMatrix,Matrix.toLin'_toMatrix']
  rw [Matrix.rank,hmap]
  exact finrank_gradient_range_add_components left right

end EllipsoidFitting.Graph.FiniteIncidence

end

/-! ## `dual_euler` -/

section

/-! # Euler's cardinal bound for two actual orthogonal incidence gradients

The proof uses exact ranks of the two generated component relations and
rank-nullity on their common literal edge space.
-/

open Matrix
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteIncidence
variable {V F E K : Type*} [Fintype V] [Fintype F] [Fintype E] [Field K]

theorem dual_euler_bound (left right : E→ V) (front back : E→ F)
    (hboundary : (gradientMatrix (K := K) left right).transpose*
      gradientMatrix (K := K) front back=0) :
    Fintype.card V+Fintype.card F ≤ Fintype.card E+
      Fintype.card (Quotient (componentSetoid left right))+
      Fintype.card (Quotient (componentSetoid front back)) := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hboundary
  rw [Matrix.rank_transpose] at h
  have hp := gradientMatrix_rank_add_components (K := K) left right
  have hd := gradientMatrix_rank_add_components (K := K) front back
  omega

end EllipsoidFitting.Graph.FiniteIncidence

end
