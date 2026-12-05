import graph.finite.paired
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.diagonal_mixed_root_wick
import graph.multi.walk.source_model
import graph.wick.copy_partition
import graph.vertical.initial.local.source
import graph.vertical.initial.source.row_pruning
import Mathlib.Data.ZMod.Basic
import graph.matching.fiber_uncut_row_label
import graph.finite.quotient.boundary_merge
import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.schur.projected_deficit_decomposition
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.cycle_ownership
import graph.three
import graph.two.slot_row_mate_recovery

/-!
# H2 angular receiver

Unary protected-root response contraction from genuine geometric mode decay. This deterministic descendant includes loops in the exact incidence identity and incurs no coordinate-cutoff multiplicity l
-/

/-! ## `geometric_contraction` -/

section

/-! Unary protected-root response contraction from genuine geometric
mode decay. This deterministic descendant includes loops in the exact
incidence identity and incurs no coordinate-cutoff multiplicity loss. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteUniformAverage

theorem root_geometric_contraction
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V) (base : V→ℕ) (W t : ℝ)
    (hW : 0≤ W) (ht : 0≤ t) (ht1 : t^2<1)
    (B : V→ℝ) (hB : ∀v,0≤ B v) (f : V→ℕ→ℝ)
    (hf : ∀v k,|(Real.sqrt W)^k*f v k|≤ B v*t^k) (L : ℕ) :
    |(Real.sqrt W)^(∑v : V,base v)*
      (∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*
        ∏v : V,f v (incidentMode src tgt base v (fun a=>(x a).val)))| ≤
      (∏v : V,B v)*t^(∑v : V,base v)*((1-t^2)⁻¹)^Fintype.card E := by
  let k : V→(E→ Fin (L+1))→ℝ :=fun v x=>
    (Real.sqrt W)^(incidentMode src tgt base v (fun a=>(x a).val))*
      f v (incidentMode src tgt base v (fun a=>(x a).val))
  have hweight (a : ℝ) (x : E→ Fin (L+1)) :
      (∏v : V,a^(incidentMode src tgt base v (fun e=>(x e).val)))=
        a^(∑v : V,base v)*(a^2)^(∑e : E,(x e).val) :=by
    rw [Finset.prod_pow_eq_pow_sum,
      sum_incident_modes src tgt base (fun e : E=>(x e).val),pow_add,pow_mul]
  have heq : (Real.sqrt W)^(∑v : V,base v)*
      (∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*
        ∏v : V,f v (incidentMode src tgt base v (fun a=>(x a).val)))=
      ∑x : E→ Fin (L+1),∏v : V,k v x :=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [k]
    rw [Finset.prod_mul_distrib,hweight,Real.sq_sqrt hW]
    ring
  have hprod (x : E→ Fin (L+1)) :
      |∏v : V,k v x|≤(∏v : V,B v)*t^(∑v : V,base v)*(t^2)^(∑a : E,(x a).val) :=by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏v : V,B v*t^(incidentMode src tgt base v (fun a=>(x a).val)) :=by
        apply Finset.prod_le_prod₀
        · intro v _; exact abs_nonneg _
        · intro v _; exact hf v _
      _ = _ :=by rw [Finset.prod_mul_distrib,hweight];ring
  rw [heq]
  calc
    _ ≤ ∑x : E→ Fin (L+1),|∏v : V,k v x| :=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑x : E→ Fin (L+1),
        (∏v : V,B v)*t^(∑v : V,base v)*(t^2)^(∑a : E,(x a).val) :=
      Finset.sum_le_sum (fun x _=>hprod x)
    _ = (∏v : V,B v)*t^(∑v : V,base v)*
        (∑x : E→ Fin (L+1),(t^2)^(∑a : E,(x a).val)) :=by rw [Finset.mul_sum]
    _ ≤ _ :=mul_le_mul_of_nonneg_left (independent_geometric_box_le (E:=E) t ht1 L)
      (mul_nonneg (Finset.prod_nonneg (fun v _=>hB v)) (pow_nonneg ht _))

theorem root_geometric_contraction_thirty_one_thirty_two
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V) (base : V→ℕ) (W : ℝ) (hW : 0≤ W)
    (f : V→ℕ→ℝ)
    (hf : ∀v k,|(Real.sqrt W)^k*f v k|≤961*(31/32 : ℝ)^k) (L : ℕ) :
    |(Real.sqrt W)^(∑v : V,base v)*
      (∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*
        ∏v : V,f v (incidentMode src tgt base v (fun a=>(x a).val)))| ≤
      (961 : ℝ)^Fintype.card V*17^Fintype.card E :=by
  have h :=root_geometric_contraction src tgt base W (31/32) hW
    (by norm_num) (by norm_num) (fun _=>961) (fun _=>by norm_num) f hf L
  simp only [Finset.prod_const,Finset.card_univ] at h
  have ht : (31/32 : ℝ)^(∑v : V,base v)≤1 :=pow_le_one₀ (by norm_num) (by norm_num)
  have hg : (((1-(31/32 : ℝ)^2)⁻¹))^Fintype.card E≤(17 : ℝ)^Fintype.card E :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ (961 : ℝ)^Fintype.card V*(31/32 : ℝ)^(∑v : V,base v)*
        ((1-(31/32 : ℝ)^2)⁻¹)^Fintype.card E :=h
    _ ≤ (961 : ℝ)^Fintype.card V*1*17^Fintype.card E :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hg (by positivity) (by positivity)
    _ = _ :=by ring

/-- The exact base prefactor is charged to the SAME finite terminal
size. No auxiliary coordinate cutoff appears in this unweighted bound. -/
theorem root_geometric_contraction_unweighted_terminal_bound
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V) (base : V→ℕ) (W : ℝ) (hWlo : 1/8≤ W)
    (f : V→ℕ→ℝ)
    (hf : ∀v k,|(Real.sqrt W)^k*f v k|≤961*(31/32 : ℝ)^k) (L B : ℕ)
    (hbase : (∑v : V,base v)≤ B) (hV : Fintype.card V≤ B) (hE : Fintype.card E≤ B) :
    |∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*
      ∏v : V,f v (incidentMode src tgt base v (fun a=>(x a).val))|≤(2 : ℝ)^(17*B) :=by
  let z : ℝ :=∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*
    ∏v : V,f v (incidentMode src tgt base v (fun a=>(x a).val))
  let b :=∑v : V,base v
  have hb : b≤ B :=hbase
  have hW : 0≤ W :=by linarith
  have hh :=root_geometric_contraction_thirty_one_thirty_two src tgt base W hW f hf L
  change |(Real.sqrt W)^b*z|≤(961 : ℝ)^Fintype.card V*17^Fintype.card E at hh
  have hflat : (Real.sqrt W)^b*|z|≤(961 : ℝ)^Fintype.card V*17^Fintype.card E :=by
    simpa only [abs_mul,abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg W) b)] using hh
  have hs : (1/4 : ℝ)≤ Real.sqrt W :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hWlo])
  have hprod : 1≤(4 : ℝ)^b*(Real.sqrt W)^b :=by
    rw [←mul_pow]
    exact one_le_pow₀ (by linarith : (1 : ℝ)≤4*Real.sqrt W)
  have hu : |z|≤(4 : ℝ)^b*((961 : ℝ)^Fintype.card V*17^Fintype.card E) :=by
    calc
      _ = 1*|z| :=by ring
      _ ≤ ((4 : ℝ)^b*(Real.sqrt W)^b)*|z| :=
        mul_le_mul_of_nonneg_right hprod (abs_nonneg z)
      _ = (4 : ℝ)^b*((Real.sqrt W)^b*|z|) :=by ring
      _ ≤ _ :=mul_le_mul_of_nonneg_left hflat (by positivity)
  have h4 : (4 : ℝ)^b≤(2 : ℝ)^(2*B) :=by
    rw [show (4 : ℝ)=2^2 by norm_num,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h961 : (961 : ℝ)^Fintype.card V≤(2 : ℝ)^(10*B) :=by
    calc
      _ ≤ ((2 : ℝ)^10)^Fintype.card V :=pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2 : ℝ)^(10*Fintype.card V) :=(pow_mul _ _ _).symm
      _ ≤ _ :=pow_le_pow_right₀ (by norm_num) (by omega)
  have h17 : (17 : ℝ)^Fintype.card E≤(2 : ℝ)^(5*B) :=by
    calc
      _ ≤ ((2 : ℝ)^5)^Fintype.card E :=pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2 : ℝ)^(5*Fintype.card E) :=(pow_mul _ _ _).symm
      _ ≤ _ :=pow_le_pow_right₀ (by norm_num) (by omega)
  change |z|≤_
  calc
    _ ≤ (4 : ℝ)^b*((961 : ℝ)^Fintype.card V*17^Fintype.card E) :=hu
    _ ≤ (2 : ℝ)^(2*B)*((2 : ℝ)^(10*B)*(2 : ℝ)^(5*B)) :=
      mul_le_mul h4 (mul_le_mul h961 h17 (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = _ :=by rw [←pow_add,←pow_add];congr 1;omega

end EllipsoidFitting.Graph.FiniteUniformAverage

end
