import graph.stationary.source_terminal_singleton_labels
import graph.stationary.source_singleton_circle_kernel
import graph.offdiag.schur.stationary.source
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
import graph.offdiag.schur.root.h2_angular_receiver
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import graph.coefficient_contraction
import Mathlib.Data.Fintype.Pi
import graph.two.slot_row_mate_recovery
import graph.finite.incidence
import graph.vertical.stem.row_depth_split
import graph.polynomial.matrix_norm_moments
import graph.projected.identity
import graph.middle.tail_envelope
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.linear_interval_one_gap
import graph.finite.exceptional_count
import graph.vertical.root.pair.generated.continuation_ledger
import graph.wick.matching_edge_chart
import graph.horizontal.source
import Mathlib.Algebra.Order.Ring.Pow
import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.finite.uniform_coordinate_restriction
import graph.vertical.initial.mp_defect
import graph.finite.partition.opened_kernel
import graph.two.matching
import graph.vertical.root.pair.free.interval_local_pattern
import graph.seeded_quartic_row_map_count
import graph.stationary.source_singleton
import graph.stationary.one_walk_clean_raw
import graph.stationary.source_singleton_no_leading
import graph.finite.row_slot_substitution_no_return
import Mathlib.Algebra.Polynomial.Eval.Defs
import graph.stationary.source_native_forest_family
import graph.stationary.source_maximal_forest_gap_arrays
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.native.leading_label_weights
import graph.offdiag.schur.singleton.row_exclusion

/-!
# Forest signed sum

Exact same-original-word signed summation after BOTH genuine leading forests and singleton strips have been parsed. Their complete finite convolution is the MP gap kernel of the same true reduced base
-/

/-! ## `forest_signed_sum` -/

section

/-! Exact same-original-word signed summation after BOTH genuine
leading forests and singleton strips have been parsed. Their complete
finite convolution is the MP gap kernel of the same true reduced base. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram

private def singletonForestTriangleEquiv (N : ℕ) :
    (Σq : Fin (N+1),Fin (q.val+1)) ≃ (Σn : Fin (N+1),Fin (N-n.val+1)) where
  toFun Z:=by
    let n : Fin (N+1):=⟨Z.2.val,by have hq:=Z.1.isLt;have hn:=Z.2.isLt;omega⟩
    refine ⟨n,⟨Z.1.val-Z.2.val,?_⟩⟩
    change Z.1.val-Z.2.val < N-Z.2.val+1
    have hq:=Z.1.isLt
    omega
  invFun Z:=by
    let q : Fin (N+1):=⟨Z.1.val+Z.2.val,by have hn:=Z.1.isLt;have hr:=Z.2.isLt;omega⟩
    refine ⟨q,⟨Z.1.val,?_⟩⟩
    change Z.1.val < Z.1.val+Z.2.val+1
    omega
  left_inv Z:=by
    rcases Z with ⟨q,n⟩
    have he : (⟨n.val+(q.val-n.val),by have hq:=q.isLt;have hn:=n.isLt;omega⟩ : Fin (N+1))=q := by
      apply Fin.ext
      change n.val+(q.val-n.val)=q.val
      have hn:=n.isLt
      omega
    apply Sigma.ext he
    apply (Fin.heq_ext_iff (congrArg (fun q : Fin (N+1)=>q.val+1) he)).mpr
    rfl
  right_inv Z:=by
    rcases Z with ⟨n,r⟩
    have he : (⟨n.val,by have hn:=n.isLt;omega⟩ : Fin (N+1))=n := Fin.ext rfl
    apply Sigma.ext he
    apply (Fin.heq_ext_iff (congrArg (fun n : Fin (N+1)=>N-n.val+1) he)).mpr
    dsimp only
    omega

private theorem singletonForest_triangle_sum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑q : Fin (N+1),∑n : Fin (q.val+1),f q.val n.val)=
      ∑n : Fin (N+1),∑r : Fin (N-n.val+1),f (n.val+r.val) n.val := by
  rw [←Fintype.sum_sigma' (fun (q : Fin (N+1)) (n : Fin (q.val+1))=>f q.val n.val),
    ←Fintype.sum_sigma' (fun (n : Fin (N+1)) (r : Fin (N-n.val+1))=>f (n.val+r.val) n.val)]
  exact ((singletonForestTriangleEquiv N).symm.sum_comp (fun Z=>f Z.1.val Z.2.val)).symm

/-- No signs or retained-base weights are discarded in this finite
composition of the two actual length grammars. -/
theorem singletonForest_binomial_convolution (d m N : ℕ) (h : ℕ → ℝ) :
    (∑q : Fin (N+1),
      (∑n : Fin (q.val+1),(q.val.choose n.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(q.val-n.val)*h n.val)*
        PowerSeries.coeff (N-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)))=
      ∑n : Fin (N+1),h n.val*
        PowerSeries.coeff (N-n.val) ((gramIndependentGapWeightSeries d m)^(n.val+1)) := by
  simp_rw [Finset.sum_mul]
  let f : ℕ → ℕ → ℝ:=fun q n=>(q.choose n : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(q-n)*h n*
    PowerSeries.coeff (N-q) ((gramLocalTreeWeightSeries d m)^(q+1))
  change (∑q : Fin (N+1),∑n : Fin (q.val+1),f q.val n.val)=_
  rw [singletonForest_triangle_sum N f]
  dsimp only [f]
  apply Finset.sum_congr rfl
  intro n hn
  rw [singletonForest_gap_power_coeff,Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ=>
    ((n.val+r).choose n.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(n.val+r-n.val)*h n.val*
      PowerSeries.coeff (N-(n.val+r)) ((gramLocalTreeWeightSeries d m)^(n.val+r+1))) (N-n.val+1)]
  apply Finset.sum_congr rfl
  intro r hr
  have hnN : n.val ≤ N := by have hh:=n.isLt;omega
  have hrN : r ≤ N-n.val := by have hh:=Finset.mem_range.mp hr;omega
  rw [show n.val+r-n.val=r by omega,show N-(n.val+r)=(N-n.val)-r by omega]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
