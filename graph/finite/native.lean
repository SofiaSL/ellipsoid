import graph.offdiag.schur.stationary.source
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.PowerSeries.Basic
import graph.finite.gap_interleaving
import graph.mp.series_coefficient_support

/-!
# Native

This module collects the following parts, each in its own section:

- `forest_transform`: Finite coordinate forest transforms commute. This is a finite signed sum identity, with no absolute values or auxiliary-length envelope.
- `forest_box`: The genuine coordinate forest operator is the restriction of its lower triangular coefficient matrix to any finite length box. Terms above the selected length vanish by their actual power-series order
-/

/-! ## `forest_transform` -/

section

/-! Finite coordinate forest transforms commute. This is a finite signed
sum identity, with no absolute values or auxiliary-length envelope. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
variable {I : Type}

noncomputable def nativeForestTransform (T : PowerSeries ℝ) (b : I)
    (F : (I → ℕ) → ℝ) (l : I → ℕ) : ℝ:=
  ∑q ∈ Finset.range (l b+1),F (setLength l b q)*PowerSeries.coeff (l b-q) (T^(q+1))

noncomputable def nativeForestIterate (T : PowerSeries ℝ) : List I → ((I → ℕ) → ℝ) → ((I → ℕ) → ℝ)
  | [],F=>F
  | b::bs,F=>nativeForestTransform T b (nativeForestIterate T bs F)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `forest_box` -/

section

/-! The genuine coordinate forest operator is the restriction of its
lower triangular coefficient matrix to any finite length box. Terms
above the selected length vanish by their actual power-series order. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open FiniteCoordinateAdjoint
variable {I : Type} [Fintype I]

omit [Fintype I] in
noncomputable def nativeBoxKernel (T : PowerSeries ℝ) (D : I → ℕ) (b : I)
    (n q : Fin (D b+1)) : ℝ:=
  PowerSeries.coeff n.val (PowerSeries.X^q.val*T^(q.val+1))

omit [Fintype I] in
theorem nativeBox_update_values (D : I → ℕ) (x : (i : I) → Fin (D i+1))
    (b : I) (q : Fin (D b+1)) :
    (fun i=>(Function.update x b q i).val)=setLength (fun i=>(x i).val) b q.val:=by
  classical
  funext i
  by_cases hi : i=b
  · subst i;simp [setLength]
  · simp [setLength,hi]

omit [Fintype I] in
theorem coordinateTransform_eq_nativeForestTransform (T : PowerSeries ℝ) (D : I → ℕ)
    (b : I) (F : (I → ℕ) → ℝ) (x : (i : I) → Fin (D i+1)) :
    coordinateTransform b (nativeBoxKernel T D b) (fun y=>F (fun i=>(y i).val)) x=
      nativeForestTransform T b F (fun i=>(x i).val):=by
  classical
  calc
    _=∑q : Fin (D b+1),F (setLength (fun i=>(x i).val) b q.val)*
        PowerSeries.coeff (x b).val (PowerSeries.X^q.val*T^(q.val+1)):=by
      unfold coordinateTransform nativeBoxKernel
      apply Finset.sum_congr rfl
      intro q _
      change F (fun i=>(Function.update x b q i).val)*_= _
      rw [nativeBox_update_values]
    _=∑q∈Finset.range (D b+1),F (setLength (fun i=>(x i).val) b q)*
        PowerSeries.coeff (x b).val (PowerSeries.X^q*T^(q+1)):=
      Fin.sum_univ_eq_sum_range (fun q : ℕ=>F (setLength (fun i=>(x i).val) b q)*
        PowerSeries.coeff (x b).val (PowerSeries.X^q*T^(q+1))) (D b+1)
    _=∑q∈Finset.range ((x b).val+1),F (setLength (fun i=>(x i).val) b q)*
        PowerSeries.coeff (x b).val (PowerSeries.X^q*T^(q+1)):=by
      symm
      apply Finset.sum_subset (Finset.range_mono (by have hx:=(x b).isLt;omega))
      intro q _ hq
      have hq' : ¬q≤(x b).val:=by
        have hh : ¬q<(x b).val+1:=fun hh=>hq (Finset.mem_range.mpr hh)
        omega
      rw [PowerSeries.coeff_X_pow_mul',ite_eq_right hq',mul_zero]
    _=nativeForestTransform T b F (fun i=>(x i).val):=by
      unfold nativeForestTransform
      apply Finset.sum_congr rfl
      intro q hq
      have hq' : q≤(x b).val:=by have hh:=Finset.mem_range.mp hq;omega
      rw [PowerSeries.coeff_X_pow_mul',ite_eq_left hq']

omit [Fintype I] in
theorem coordinateIterate_eq_nativeForestIterate (T : PowerSeries ℝ) (D : I → ℕ)
    (bs : List I) (F : (I → ℕ) → ℝ) (x : (i : I) → Fin (D i+1)) :
    coordinateIterate (nativeBoxKernel T D) bs (fun y=>F (fun i=>(y i).val)) x=
      nativeForestIterate T bs F (fun i=>(x i).val):=by
  classical
  induction bs generalizing x with
  | nil=>rfl
  | cons b bs ih=>
    change coordinateTransform b (nativeBoxKernel T D b)
      (coordinateIterate (nativeBoxKernel T D) bs (fun y=>F (fun i=>(y i).val))) x=_
    have he : coordinateIterate (nativeBoxKernel T D) bs (fun y=>F (fun i=>(y i).val))=
        fun y=>nativeForestIterate T bs F (fun i=>(y i).val):=funext ih
    rw [he,coordinateTransform_eq_nativeForestTransform]
    rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
