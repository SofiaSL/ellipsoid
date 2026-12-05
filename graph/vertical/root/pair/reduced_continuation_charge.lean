import graph.vertical.root.pair.survival
import graph.offdiag.gram.labeled.segment_representatives
import graph.vertical.fresh.row_lift
import graph.vertical.root.pair.generated.continuation_ledger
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
import Mathlib.Logic.Equiv.Prod
import graph.vertical.stem.row_depth_split
import graph.vertical.initial.structural_inflation
import graph.vertical.root.pair.native.leading_label_weights
import graph.vertical.root.pair.native.gap
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.linear.interval
import graph.offdiag.gram.linear_leading
import graph.vertical.root.pair.linear.interval_maximal
import graph.vertical.root.pair.chronological
import graph.pointed_label_gluing
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.fresh.sample_restriction
import graph.offdiag.gram.one_edge_loop
import graph.vertical.root.pair.deleted.row_paths
import graph.vertical.initial.entry_count
import graph.compressed.mp_inverse_identity
import graph.vertical.initial.trace.moment
import graph.norm.weighted_tail
import graph.polynomial.matrix_norm_moments
import graph.vertical.initial.root.skeleton_sample
import graph.core.physical_circle
import graph.vertical.initial.rooted.mate_directions
import graph.cyclic_bipartite_incidence_count
import graph.linear_interval_one_gap
import graph.coefficient_contraction
import graph.projected.identity
import graph.middle.tail_envelope
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import graph.quartic.paired_cover_code_injective
import graph.alternating.matching_slot_frontier
import graph.two.slot_row_mate_recovery
import graph.two.matching
import graph.alternating.matching_sharp_profile_count
import graph.alternating.matching
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic
import graph.exact_horizontal_chain_labels
import graph.finite.partition.opened_kernel
import graph.finite.incidence
import Mathlib.Basic.Finite.Sigma
import graph.vertical.root.pair.single.edge_mate_exclusion
import Mathlib.GroupTheory.Perm.ViaEmbedding
import graph.stationary.source_singleton_circle_kernel
import graph.finite.exceptional_count
import graph.stationary.one_walk_clean_raw
import graph.offdiag.schur.stationary.source
import graph.wick.matching_edge_chart
import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.finite.uniform_coordinate_restriction
import graph.horizontal.source
import Mathlib.Algebra.Order.Ring.Pow
import graph.vertical.initial.mp_defect
import graph.offdiag.schur.root.h2_angular_receiver
import graph.seeded_quartic_row_map_count
import graph.stationary.source_singleton
import graph.stationary.source_terminal_singleton_labels
import graph.finite.quotient.singleton_sector_counts
import graph.multi.walk.clean.ends
import graph.offdiag.schur.clean.partner_transport

/-!
# Reduced continuation charge

Exact common norm factor and retained source-column response
-/

/-! ## `norm_split` -/

section

/-! # Exact common norm factor and retained source-column response

The actual root-pair sample vector is split into its common sample-norm
multiplier and an exact source-column polynomial vector. The fresh sample
vector is the original fresh-row lift, with no free source-weight oracle.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open PairLinearization VerticalRepeatedRowSplit CompressedLiftGram WrapProductBridge

noncomputable def rootPairFreshSampleWeight {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  ∑ S : Fin (τ.squares+1) ↪ Fin m,
    (∑ c : Fin (τ.interior+2) ↪ Fin d, rootPairFreshScalar τ v S c) • Pi.single (S 0) 1

theorem rootPairFreshSampleWeight_lift {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    offdiagLift v (rootPairFreshSampleWeight τ v)=freshRowLift τ v := by
  have hs (a : Fin m) : offdiagLift v (Pi.single a 1)=offdiagFeature v a := by
    rw [offdiagLift_eq_sum]
    simp [Pi.single_apply]
  unfold rootPairFreshSampleWeight
  rw [map_sum]
  simp only [map_smul,hs]
  ext i j
  by_cases hij : i=j
  · simp [freshRowLift,Matrix.sum_apply,Matrix.smul_apply,offdiagFeature,
      offdiagProjection_apply,SeedAlgebra.seedOffDiag,hij]
  · simp only [freshRowLift,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,
      ite_eq_right hij,vecMulVec_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro c _
    have hl : τ.toShape.left=(0 : Fin (τ.interior+2)) := rfl
    have hr : τ.toShape.right=(1 : Fin (τ.interior+2)) := by
      apply Fin.ext
      change 1=1%(τ.interior+2)
      rw [Nat.mod_eq_of_lt (by omega : 1 < τ.interior+2)]
    unfold rootPairFreshScalar interaction
    rw [hl,hr]
    ac_rfl

end EllipsoidFitting.Graph.VerticalRootPairWick

end
