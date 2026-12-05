import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Setoid.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Finset.Basic

/-!
# Uniform coordinate restriction

This module collects the following parts, each in its own section:

- `uniform_average`: Finite uniform averages for paired-index tensor contraction. They allow successive Cauchy--Schwarz along the genuine shared coordinates without counting unused coordinates as additional dimension loss
- `uniform_coordinate_restriction`: A factor depending on its literal incident coordinates has exactly the corresponding local square average. Unused coordinates contribute no artificial tensor dimension.
-/

/-! ## `uniform_average` -/

section

/-! Finite uniform averages for paired-index tensor contraction. They
allow successive Cauchy--Schwarz along the genuine shared coordinates
without counting unused coordinates as additional dimension losses. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteUniformAverage
variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def uniformAverage (f : A → ℝ) : ℝ:=
  (Fintype.card A : ℝ)⁻¹*∑a : A,f a

theorem uniformAverage_nonneg {f : A → ℝ} (hf : ∀a,0≤ f a) :
    0≤ uniformAverage f:=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun a _=>hf a))

theorem uniformAverage_mono {f g : A → ℝ} (h : ∀a,f a≤ g a) :
    uniformAverage f≤ uniformAverage g:=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _=>h a)) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem uniformAverage_const [Nonempty A] (c : ℝ) : uniformAverage (fun _ : A=>c)=c:=by
  have hcard : (Fintype.card A : ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  simp only [uniformAverage,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ hcard,one_mul]

theorem uniformAverage_mul_const (f : A → ℝ) (c : ℝ) :
    uniformAverage (fun a=>f a*c)=uniformAverage f*c:=by
  unfold uniformAverage
  rw [←Finset.sum_mul]
  ring

theorem abs_uniformAverage_le (f : A → ℝ) :
    |uniformAverage f|≤ uniformAverage (fun a=>|f a|):=by
  unfold uniformAverage
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem uniformAverage_equiv (e : A≃B) (f : B → ℝ) :
    uniformAverage (fun a=>f (e a))=uniformAverage f:=by
  unfold uniformAverage
  rw [Fintype.card_congr e,e.sum_comp]

theorem uniformAverage_prod (f : A×B → ℝ) :
    uniformAverage f=uniformAverage (fun a : A=>uniformAverage (fun b : B=>f (a,b))):=by
  unfold uniformAverage
  rw [Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type,←Finset.mul_sum]
  ring

theorem uniformAverage_cauchy_schwarz_sq (f g : A → ℝ) :
    (uniformAverage (fun a=>f a*g a))^2≤
      uniformAverage (fun a=>(f a)^2)*uniformAverage (fun a=>(g a)^2):=by
  have hh:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A) f g
  have hm:=mul_le_mul_of_nonneg_left hh (sq_nonneg (Fintype.card A : ℝ)⁻¹)
  unfold uniformAverage
  convert hm using 1 <;> ring

theorem abs_uniformAverage_mul_le (f g : A → ℝ) :
    |uniformAverage (fun a=>f a*g a)|≤
      Real.sqrt (uniformAverage (fun a=>(f a)^2))*
        Real.sqrt (uniformAverage (fun a=>(g a)^2)):=by
  have hf:=uniformAverage_nonneg (fun a=>sq_nonneg (f a))
  have hg:=uniformAverage_nonneg (fun a=>sq_nonneg (g a))
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt hf,Real.sq_sqrt hg]
  exact uniformAverage_cauchy_schwarz_sq f g

theorem abs_uniformAverage_le_sqrt_square [Nonempty A] (f : A → ℝ) :
    |uniformAverage f|≤ Real.sqrt (uniformAverage (fun a=>(f a)^2)):=by
  have hh:=abs_uniformAverage_mul_le f (fun _=>1)
  simpa only [mul_one,one_pow,uniformAverage_const,Real.sqrt_one] using hh

end EllipsoidFitting.Graph.FiniteUniformAverage

end

/-! ## `uniform_coordinate_restriction` -/

section

/-! A factor depending on its literal incident coordinates has exactly
the corresponding local square average. Unused coordinates contribute
no artificial tensor dimension. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteUniformAverage
variable {E A : Type*} [Fintype E] [Fintype A] [Nonempty A]

theorem uniformAverage_coordinate_restriction (S : Finset E) (f : (S → A) → ℝ) :
    uniformAverage (fun x : E → A=>f (fun e : S=>x e))=uniformAverage f:=by
  classical
  let e : (E → A)≃((S → A)×({i : E // i∉S} → A)):=
    Equiv.piEquivPiSubtypeProd (fun i=>i∈S) (fun _=>A)
  calc
    _=uniformAverage (fun z : ((S → A)×({i : E // i∉S} → A))=>f z.1):=
      uniformAverage_equiv e (fun z=>f z.1)
    _=uniformAverage (fun x : S → A=>uniformAverage
        (fun _ : {i : E // i∉S} → A=>f x)):=uniformAverage_prod _
    _=_:=by simp_rw [uniformAverage_const]

end EllipsoidFitting.Graph.FiniteUniformAverage

end
