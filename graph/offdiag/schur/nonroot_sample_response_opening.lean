import graph.offdiag.schur.original.root_receiver_alphabet
import graph.vertical.actual.nonroot_comparison
import graph.offdiag.schur.tracefree_lift_energy
import graph.offdiag.lift
import graph.offdiag.schur.leading
import graph.linear_interval_one_gap
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.diagonal_mixed_root_wick
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import graph.coefficient_contraction
import Mathlib.Data.Fintype.Pi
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
import graph.two.slot_row_mate_recovery
import graph.finite.incidence
import graph.vertical.stem.row_depth_split
import graph.polynomial.matrix_norm_moments
import graph.projected.identity
import graph.middle.tail_envelope
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.finite.exceptional_count

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.NonrootSampleOpening
open GramRankOne ProperRecursion WrapTelescope VerticalRepeatedRowSplit
  SeedFirstWrapContractions FreshBoundaryPairContractions VerticalMPCollision
  HorizontalMPEvolution VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening
  NonrootSourceSurrogate

variable {d m : ℕ}

/-- Forward application of the genuine vector opening identifies the
occupied lift. No injectivity of offdiagLift is used or asserted. -/
theorem sourceOccupiedSampleWeight_lift (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    offdiagLift v (sourceOccupiedSampleWeight τ v)=repeatedSampleCollision τ v := by
  have h:=freshRowLift_add_repeated τ v
  change freshRowLift τ v+repeatedSampleCollision τ v=
    offdiagLift v (constraintMap v (τ.toShape.matrix v)) at h
  rw [constraint_source_vector_opening,map_add,rootPairFreshSampleWeight_lift] at h
  exact (add_left_cancel h).symm

end EllipsoidFitting.Graph.CompressedLiftGram.NonrootSampleOpening
