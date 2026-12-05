import proof.vertical.long_single_initial_root_moment
import graph.offdiag.schur.original.root_receiver_alphabet
import graph.vertical.used.boundary
import graph.vertical.inverse.receiver
import graph.vertical.fresh.boundary_unrestricted_response
import graph.vertical.fresh.split_coefficient_measurable
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import graph.horizontal.mp_whole_terminal_bound
import graph.mp.orthogonal_window_criterion

/-!
# Long single

This module collects the following parts, each in its own section:

- `long_single_initial_root_reduction`
- `long_single_initial_fresh_radial`
- `long_single_initial_fresh_receiver_proxy`
- `long_single_initial_finite_exclusion_proxy`
- `long_single_initial_binary_average`
- `long_single_initial_binary_moment`
- `long_single_kernel_coefficient`
-/

/-! ## `long_single_initial_root_reduction` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  MPInsertion.GaussianIBP GaussianPolynomialEnergy VerticalRootPairWick
  VerticalRootPairWick.OriginalSourceOpening CompressedLiftGram
variable {d m : ℕ}

/-- The literal old-column contribution removed from the root H₂ sum. -/
noncomputable def rootInitialUsedColumnCoordinates (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ := fun r =>
  ∑S : Fin (τ.squares+1) ↪ Fin m, if S 0=r then
    ∑c : Fin (τ.interior+2) ↪ Fin d,
      (∑a : Fin (τ.interior+2),(sampleHermite d 2).eval (v (S 0) (c a)))*
        rootInitialOldBase τ v S c
    else 0

private theorem rootPairFreshSampleWeight_eq_old_base (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    rootPairFreshSampleWeight τ v r=
      ∑S : Fin (τ.squares+1) ↪ Fin m, if S 0=r then
        ∑c : Fin (τ.interior+2) ↪ Fin d,rootInitialOldBase τ v S c else 0 := by
  simp only [rootPairFreshSampleWeight,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hr : S 0=r
  · simp only [ite_eq_left hr,ite_eq_left hr.symm,mul_one]
    apply Finset.sum_congr rfl
    intro c _
    simp only [rootPairFreshScalar,rootInitialOldBase,rootInitialOldBasePolynomial,map_mul,
      MvPolynomial.eval_X,sourceLabelPolynomial_eval]
    ac_rfl
  · simp only [ite_eq_right hr,ite_eq_right (Ne.symm hr),mul_zero]

/-- The actual root coordinates use the same fresh-source vector as the
proved source opening, plus the explicit old-column correction. -/
theorem rootSingleInitialCoordinates_eq_radial_fresh_sub_used
    (hd : d ≠ 0) (τ : FramedShape) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    rootSingleInitialCoordinates τ v r=
      (2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
        (((∑a : Fin d,(v r a)^2)-1)*rootPairFreshSampleWeight τ v r-
          rootInitialUsedColumnCoordinates τ v r) := by
  rw [rootSingleInitialCoordinates_eq_fresh_hermite,
    rootPairFreshSampleWeight_eq_old_base]
  unfold rootInitialFreshHermiteCoordinates rootInitialUsedColumnCoordinates
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hr : S 0=r
  · simp only [ite_eq_left hr]
    rw [←hr]
    simp_rw [sum_unused_hermite_eq_full_sub_used,sum_full_hermite_eq_row_fluctuation hd]
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  · simp only [ite_eq_right hr,mul_zero,sub_zero]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `long_single_initial_fresh_radial` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators Topology Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram ProperRecursion VerticalRootPairWick
  VerticalRootPairWick.OriginalSourceOpening VerticalLongNormalOccupied
variable {d m : ℕ}

noncomputable def signedFreshInverseRootCoefficient (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) : Mat d :=
  (∑τ∈H.support,H τ*rootPairFreshSampleWeight τ v r) • inverseCoordinateReceiver v r

/-- The exact finite exclusion coefficient is retained inside the signed
fresh coefficient; its own-row radius still cancels exactly. -/
noncomputable def initialFreshInverseRootCoefficient (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) : Mat d :=
  (∑τ∈H.support,H τ*(2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
    rootPairFreshSampleWeight τ v r) • inverseCoordinateReceiver v r

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `long_single_initial_finite_exclusion_proxy` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  VerticalLongFiniteCoefficients FreshBoundaryCovariance VerticalLongNormalOccupied
  VerticalRootPairWick MPInverse HorizontalSourceMoments
  HorizontalSpaceSupport MPInsertion.GaussianIBP CompressedLiftGram
variable {d m n Dv T : ℕ}

/-- The exact finite source-capacity factor in the actual radial root term. -/
noncomputable def initialRootExclusionWeight (d : ℕ) (τ : FramedShape) : ℝ :=
  2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ)

noncomputable def initialRootWeightedSource (d : ℕ) (H : FramedCombination) :
    FramedCombination := weightedSourceCombination (initialRootExclusionWeight d) H

theorem initialRootExclusionWeight_abs_le (d : ℕ) (τ : FramedShape) :
    |initialRootExclusionWeight d τ|≤2 := by
  unfold initialRootExclusionWeight
  rw [abs_of_nonneg (by positivity)]
  by_cases hd : d=0
  · simp [hd]
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  apply (div_le_iff₀ hdR).mpr
  have hn : (d-(τ.interior+2)-1 : ℕ)≤ d := by omega
  have hnR : ((d-(τ.interior+2)-1 : ℕ) : ℝ)≤ d := by exact_mod_cast hn
  linarith only [hnR]

theorem initialRootWeightedSource_support (d : ℕ) (H : FramedCombination) :
    (initialRootWeightedSource d H).support⊆H.support :=
  weightedSourceCombination_support _ H

theorem initialRootExclusionWeight_transposeIso (d : ℕ) (ν μ : FramedShape)
    (e : BipartiteShape.Iso ν.toShape.transpose μ.toShape) :
    initialRootExclusionWeight d ν=initialRootExclusionWeight d μ := by
  have hc := Fintype.card_congr e.circle
  simp only [Fintype.card_fin] at hc
  change ν.interior+2=μ.interior+2 at hc
  have hi : ν.interior=μ.interior := by omega
  simp only [initialRootExclusionWeight,hi]

theorem actualFreshCoefficient_weighted (w : FramedShape → ℝ) (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    actualFreshCoefficient (weightedSourceCombination w H) v r=
      ∑τ∈H.support,H τ*w τ*rootPairFreshSampleWeight τ v r := by
  change (Finsupp.linearCombination ℝ (fun τ => rootPairFreshSampleWeight τ v r))
    (weightedSourceCombination w H)=_
  simp only [weightedSourceCombination,map_sum,Finsupp.linearCombination_single,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro τ _
  ring

theorem initialFreshInverseRootCoefficient_eq_weighted (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    initialFreshInverseRootCoefficient H v r=
      signedFreshInverseRootCoefficient (initialRootWeightedSource d H) v r := by
  change _=actualFreshCoefficient (initialRootWeightedSource d H) v r • inverseCoordinateReceiver v r
  rw [initialRootWeightedSource,actualFreshCoefficient_weighted]
  rfl

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `long_single_kernel_coefficient` -/

section

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open MPInverse

theorem signedOrthogonalMode_eval_zero_geometric (γ : ℝ) (n : ℕ) :
    (signedOrthogonalMode γ n).eval 0 = ∑k∈Finset.range (n+1),γ^k := by
  simp only [signedOrthogonalMode,eval_smul,smul_eq_mul,mpOrthogonal_eval_zero]
  rw [←mul_assoc,←mul_pow]
  norm_num

/-- Apart from its literal terminal coefficient, the raw primitive acts by the
same constant on the physical constraint kernel at every finite cutoff. -/
theorem rawMPPrimitivePolynomial_succ_eval_zero (γ : ℝ) (hγ : γ ≠ 1) (n : ℕ) :
    (rawMPPrimitivePolynomial γ (n+1)).eval 0 = 1/(1-γ) := by
  have hden : 1-γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  cases n with
  | zero =>
    rw [rawMPPrimitivePolynomial_one_formula]
    simp only [eval_smul,eval_sub,smul_eq_mul,signedOrthogonalMode_eval_zero_geometric,
      Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    field_simp
    ring
  | succ n =>
    change (rawMPPrimitivePolynomial γ (n+2)).eval 0 = _
    rw [rawMPPrimitivePolynomial_add_two_eq_second_difference γ hγ]
    simp only [eval_smul,eval_add,eval_sub,smul_eq_mul,signedOrthogonalMode_eval_zero_geometric]
    simp only [geom_sum_eq hγ,pow_succ]
    field_simp
    ring

theorem rawMPPrimitivePolynomial_succ_coeff_zero (γ : ℝ) (hγ : γ ≠ 1) (n : ℕ) :
    (rawMPPrimitivePolynomial γ (n+1)).coeff 0 = 1/(1-γ) := by
  simpa only [coeff_zero_eq_eval_zero] using rawMPPrimitivePolynomial_succ_eval_zero γ hγ n

end EllipsoidFitting.Graph.HorizontalMPEvolution

end
