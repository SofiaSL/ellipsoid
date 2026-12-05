import proof.common
import graph.horizontal.scaling
import graph.offdiag.graph_terminal_decay
import graph.vertical.mp_collision_recurrence
import graph.very_long_seed_tail
import graph.sharpened_truncation
import graph.unrestricted_wick_pairing_count
import graph.vertical.limits
import quantitative.rounding_asymptotics
import graph.original.estimates
import quantitative.witness_calibration
import quantitative.endpoint
import graph.size_witness
import linalg.psd

/-!
# The mixed dual objective from the proper recursion

Polarizing arity-two semicircle energy bounds controls the actual step/seed
pairing. The step has an exact untruncated seed coefficient at every retained
MP level. Its covariance defect therefore consists only of the two padded
endpoint terms. The actual dual recursion transfers this scalar estimate to
the mixed objective without an additional Gaussian graph count.
-/

open Matrix Polynomial MeasureTheory Filter Topology Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation

open Quantitative ProperRecursion

theorem mixed_frob_sub_left {d : ℕ} (X Y Z : Mat d) :
    frobInner (X-Y) Z=frobInner X Z-frobInner Y Z := by
  rw [frobInner_comm,frobInner_sub_right,frobInner_comm Z X,frobInner_comm Z Y]

open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation VerticalTailVariance

variable {ε : ℝ}

theorem calibrated_dual_step_error_control {slack margin : ℕ → ℝ}
    (P : CalibratedWitness ε slack margin)
    (CD : ConstructionControl ε P.samplePlus P.degree P.size P.aspectPlus P.dualCoefficients slack margin) :
    ∃u : ℕ→ℝ,(∀d,0≤ u d) ∧ u =o[atTop] slack ∧
      Tendsto (fun d=>gaussianSample d (P.samplePlus d) {v | ¬QFBound
        (dualStepError v (P.aspectPlus d) (P.constant d) (P.dualFactor d)
          (dualHorizontalMatrix v (P.coefficients d) (P.dualCoefficients d)
            (P.degree d) (P.arity d) (P.size d))
          (P.dualCoefficients d) (P.degree d) (P.arity d) (P.size d)) (u d)})
        atTop (𝓝 0) := by
  let r : ℕ→ℝ:=fun d=>|P.constant d*P.dualFactor d| *CD.seedRadius d+
    |dualRatio (P.aspectPlus d)| *CD.verticalRadius d
  let u : ℕ→ℝ:=fun d=>|r d|
  have hr : r =o[atTop] slack :=
    dualStepRadius_isLittleO slack P.eventually_dual_constant_abs
      P.eventually_dualRatio_abs CD.seed_small CD.vertical_small
  have hu : u =o[atTop] slack := by
    simpa only [Real.norm_eq_abs] using hr.norm_left
  have hstep:=dualStepError_failure_tendsto_zero P.samplePlus P.degree P.arity P.size
    P.aspectPlus P.constant P.dualFactor CD.seedRadius CD.verticalRadius
    P.coefficients P.dualCoefficients P.eventually_dual_step_parameters CD.seed CD.vertical
  refine ⟨u,fun d=>abs_nonneg (r d),hu,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hstep
    (Eventually.of_forall (fun _=>zero_le))
  exact Eventually.of_forall (fun d=>measure_mono (fun v hv hg=>
    hv (hg.mono (le_abs_self (r d)))))

open Quantitative ProperRecursion VerticalRawEvaluation

end EllipsoidFitting.Graph.RemainingScaffold
