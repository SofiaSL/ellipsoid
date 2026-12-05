import graph.horizontal.mp_whole_terminal_bound
import graph.vertical.finite.forcing
import graph.offdiag.gram.tight_window
import graph.overlap.reflection_steps
import graph.core.prefix_supported_streams
import graph.core.circle
import graph.sparse
import graph.core.exceptional_encoding
import graph.core.square
import graph.cycle_ownership
import graph.cut.partition
import graph.regular.wick_partition
import graph.square.endpoint_balance
import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.nonadjacent_peak_gap
import graph.adjacent.deletion
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.overlap.dimension_bound
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds
import Mathlib.Data.Fintype.Vector
import graph.unrestricted_wick_pairing_count
import graph.proper.correction
import graph.coefficient_contraction
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.gaussian.fourier
import graph.rectangular_collision_intervals
import graph.first.reuse
import graph.exceptional.zero
import quantitative.decorations
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.finite.exceptional_count
import graph.overlap.wick_witness
import Mathlib.Data.Sigma.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import graph.variance.seminorm
import Mathlib.Data.Finset.Sort
import graph.counting
import Mathlib.Algebra.Order.Chebyshev
import graph.critical.repeated_circle_completion
import graph.critical.zero_circle_root
import graph.parent_pairs
import Mathlib.Algebra.CharP.Two
import graph.block.closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import graph.defect_port_cut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import graph.exceptional.square_excess
import graph.minimal
import graph.critical.boundary
import graph.positive.rank_one_inverse_error
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.semicircle.recurrence
import graph.backtrack_leading_covariance
import graph.norm.weighted_tail
import proof.common
import graph.horizontal.scaling
import graph.offdiag.graph_terminal_decay
import graph.vertical.mp_collision_recurrence
import graph.very_long_seed_tail
import graph.sharpened_truncation
import graph.vertical.limits
import quantitative.rounding_asymptotics
import proof.seed.window_rotations
import graph.horizontal.space_support
import graph.centered.semicircle_trace_copies
import graph.compressed.mp_inverse_identity
import graph.mp.weighted_binomial_bound
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import graph.mp.orthogonal_window_criterion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import graph.mp.long_cap_label_room
import proof.seed.diagonal
import graph.seed.leaf_bridge
import graph.lifted_inverse_energy_event
import graph.polynomial.matrix_norm_moments

/-!
# Middle

This module collects the following parts, each in its own section:

- `window`: The actual seed window probability
- `middle`: Seed graph obligation and completed middle-tail comparisons
-/

/-! ## `window` -/

section

/-!
# The actual seed window probability

The complete trace-free Gram window follows from a tighter off-diagonal
window and finite coordinate-rotation averaging. The actual sample-energy
tail is paid separately, with room inside the original quarter budget.
-/

open Matrix MeasureTheory Filter Topology
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open CompressedLiftGram GramRankOne ProjectedIdentityRotation
open OriginalEstimatesProof Quantitative

theorem measurableSet_tight_offdiagGram_failure {d m : ℕ} (γ : ℝ) :
    MeasurableSet {v : Fin m → Fin d → ℝ | ¬QFBound
      (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(2001/2000 : ℝ))} := by
  apply measurableSet_not_QFBound_of_continuous_entries
  · intro i j
    obtain ⟨P,hP⟩ := offdiagGram_isPolyFn (d:=d) (m:=m) i j
    have he : (fun v : Fin m → Fin d → ℝ => offdiagGram v i j) =
        (fun v => MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) P) := funext hP
    have hc : Continuous (fun v : Fin m → Fin d → ℝ => offdiagGram v i j) := by
      rw [he]
      exact P.continuous_eval.comp (by fun_prop)
    show Continuous (fun v : Fin m → Fin d → ℝ => offdiagGram v i j - ((1+γ) • (1 : Mat m)) i j)
    exact hc.fun_sub continuous_const
  · intro v
    exact (offdiagGram_isSymm v).sub (Matrix.isSymm_one.smul (1+γ))

theorem traceFreeGram_failure_measure_le_of_count
    {d m : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (R : J → Rotation d) (γ : ℝ)
    (hcount : ∀ v : Fin m → Fin d → ℝ,
      ¬QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      (Fintype.card J : ℝ)/2 ≤ ∑j : J,
        if ¬QFBound (offdiagGram (rotateSample (R j) v)-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(2001/2000 : ℝ)) then (1 : ℝ) else 0)
    (htight : gaussianSample d m {v | ¬QFBound
      (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(2001/2000 : ℝ))} ≤
        ENNReal.ofReal (1/(32*(d : ℝ)^2))) :
    gaussianSample d m {v | ¬QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))} ≤ ENNReal.ofReal (1/(16*(d : ℝ)^2)) := by
  have htransfer := gaussianSample_le_twice_of_finite_rotations R
    {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(2001/2000 : ℝ))}
    {v | ¬QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))}
    (measurableSet_tight_offdiagGram_failure γ) (fun v hv => by
      refine (hcount v hv).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : QFBound (offdiagGram (rotateSample (R j) v)-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(2001/2000 : ℝ)) <;> simp [hj])
  calc
    _ ≤ 2*gaussianSample d m {v | ¬QFBound
        (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(2001/2000 : ℝ))} := htransfer
    _ ≤ 2*ENNReal.ofReal (1/(32*(d : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left htight (by norm_num)
    _ = _ := by
      rw [show (2 : ENNReal)=ENNReal.ofReal (2 : ℝ) by norm_num,
        ←ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

end EllipsoidFitting.Graph.RemainingScaffold

namespace EllipsoidFitting.Graph.RemainingScaffold
open CompressedLiftGram GramRankOne ProjectedIdentityRotation
open SeedWindowRotations SeedWindowAveraging
open OriginalEstimatesProof Quantitative

theorem eventually_traceFreeGram_window_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} ≤ ENNReal.ofReal (1/(16*(d : ℝ)^2)) := by
  filter_upwards [eventually_offdiagGram_tight_window_failure_le,
    eventually_ge_atTop (80000 : ℕ)] with d htight hd m γ hcal hγ0 hγ1
  obtain ⟨k,hensemble⟩ := exists_plane_rotation_ensemble hd
  let p : PlanePair d := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by
    intro heq
    have hv := congrArg Fin.val heq
    norm_num at hv⟩
  have : Nonempty (PlanePair d) := ⟨p⟩
  let J := Fin k → PlanePair d
  let R : J → Rotation d := fun w => walkRotation pairRotation k w
  have hmean : ∀ F : Mat d, F.IsSymm → F.trace=0 →
      (∑j : J, ∑a : Fin d, (conjugate (R j) F a a)^2) ≤
        (Fintype.card J : ℝ)*(1/20000 : ℝ)*frobInner F F := by
    intro F hF ht
    simpa only [R,J,diagonalEnergy] using hensemble F hF ht
  exact traceFreeGram_failure_measure_le_of_count R γ
    (fun v hv => traceFreeGram_failure_rotation_count R hmean (by omega) hγ0 hγ1 v hv)
    (htight m γ hcal hγ0 hγ1)

end EllipsoidFitting.Graph.RemainingScaffold

namespace EllipsoidFitting.Graph.RemainingScaffold
open CompressedLiftGram GramRankOne ProjectedIdentityRotation
open OriginalEstimatesProof Quantitative

theorem eventually_seedWindow_failure_le_of_traceFree_window
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ)
    (hfull : ∀ᶠ d : ℕ in atTop, ∀ (s : ℕ) (z : ℝ),
      2*((s : ℝ)/(d : ℝ)^2)=z → 1/4 ≤ z → z ≤ 3/4 →
      gaussianSample d s {v | ¬QFBound (traceFreeGram v-(1+z) • (1 : Mat s))
        (2*Real.sqrt z*(1001/1000 : ℝ))} ≤ ENNReal.ofReal (1/(16*(d : ℝ)^2))) :
    ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | ¬(
        QFBound (traceFreeGram v-(1+γ d) • (1 : Mat (m d)))
          (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
        VerticalInverse.sampleSquaredNormSum v ≤ 4*(d : ℝ)^4)} ≤
          (1/4 : ENNReal)*smallFailure d := by
  filter_upwards [hfull,h.calibrated,h.aspect_range,eventually_ge_atTop (1 : ℕ)]
    with d hfull hcal hwindow hd
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
  have hcal' : 2*((m d : ℝ)/(d : ℝ)^2)=γ d := by
    rw [hcal,aspect]
    ring
  have hmR : (m d : ℝ) ≤ (d : ℝ)^2/2 := by
    have hratio : (m d : ℝ)/(d : ℝ)^2 ≤ 1/2 := by
      linarith only [hcal',hwindow.2]
    have hh := (div_le_iff₀ (sq_pos_of_ne_zero hd0)).mp hratio
    linarith only [hh]
  have hF := hfull (m d) (γ d) hcal' hwindow.1 hwindow.2
  have hE := VerticalInverse.sampleSquaredNormSum_tail_four_dimension_four hdpos hmR
  have hsub : {v : Fin (m d) → Fin d → ℝ | ¬(
      QFBound (traceFreeGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      VerticalInverse.sampleSquaredNormSum v ≤ 4*(d : ℝ)^4)} ⊆
      {v | ¬QFBound (traceFreeGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ))} ∪
      {v | 4*(d : ℝ)^4 < VerticalInverse.sampleSquaredNormSum v} := by
    intro v hv
    by_cases hgood : QFBound (traceFreeGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ))
    · exact Or.inr (lt_of_not_ge (fun he => hv ⟨hgood,he⟩))
    · exact Or.inl hgood
  calc
    _ ≤ gaussianSample d (m d) {v | ¬QFBound
        (traceFreeGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ))} +
        gaussianSample d (m d) {v | 4*(d : ℝ)^4 < VerticalInverse.sampleSquaredNormSum v} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (1/(16*(d : ℝ)^2))+
        ENNReal.ofReal (1/(8*(d : ℝ)^2)) := add_le_add hF hE
    _ ≤ _ := by
      rw [←ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 1/(16*(d : ℝ)^2))
        (by positivity)]
      have hquarter : (1/4 : ENNReal)=ENNReal.ofReal (1/4 : ℝ) := by
        symm
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      have hdim : (d : ℝ)^(-2 : ℝ)=1/(d : ℝ)^2 := by
        rw [show (-2 : ℝ)=-(2 : ℝ) by norm_num,
          Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_ofNat]
        simp only [one_div]
      unfold smallFailure
      rw [hquarter,hdim,←ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/4)]
      apply ENNReal.ofReal_le_ofReal
      have hleft : 1/(16*(d : ℝ)^2)+1/(8*(d : ℝ)^2)=(3/16 : ℝ)/(d : ℝ)^2 := by ring
      have hright : (1/4 : ℝ)*(1/(d : ℝ)^2)=(1/4 : ℝ)/(d : ℝ)^2 := by ring
      rw [hleft,hright]
      exact div_le_div_of_nonneg_right (by norm_num : (3/16 : ℝ) ≤ 1/4) (sq_nonneg _)

theorem eventually_seedWindow_failure_le
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | ¬(
        QFBound (traceFreeGram v-(1+γ d) • (1 : Mat (m d)))
          (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
        VerticalInverse.sampleSquaredNormSum v ≤ 4*(d : ℝ)^4)} ≤
          (1/4 : ENNReal)*smallFailure d :=
  eventually_seedWindow_failure_le_of_traceFree_window h
    eventually_traceFreeGram_window_failure_le

end EllipsoidFitting.Graph.RemainingScaffold

end

/-! ## `middle` -/

section

/-!
# Seed graph obligation and completed middle-tail comparisons

The remaining seed graph defect is an explicit proposition input, not an
admitted theorem. The actual seed spectral window, lifted inverse approximation,
and joint diagonal estimate are proved and assemble with that input on one
sample event. No inhabitant of the graph-defect obligation is supplied here.

The seed uses the actual H2 terminal. Its inverse approximant retains the real
positive rank-one denominator and is not assigned ungated polynomial moments.
The whole signed middle-tail comparison is already proved; the obsolete
stronger scalar/collision component route is not part of this scaffold.
-/

open Matrix Polynomial MeasureTheory Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation
open HorizontalMPEvolution WrapTelescope
open CompressedLiftGram.SourceSchurBudget

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-! ## The actual seed and canonical long-bound witnesses -/

/-- Literal spectral and sample-energy gates. Their probability estimate is
separate from every graph comparison. In particular this is not an assumed
"good event" containing the desired conclusion. -/
def SeedWindowGood {d s : ℕ} (z : ℝ) (v : Fin s → Fin d → ℝ) : Prop :=
  QFBound (GramRankOne.traceFreeGram v-(1+z) • (1 : Mat s))
    (2*Real.sqrt z*(1001/1000 : ℝ)) ∧
  VerticalInverse.sampleSquaredNormSum v ≤ 4*(d : ℝ)^4

/-- **S1: actual seed window probability.** A tighter offdiagonal MP
window transfers to the SAME trace-free Gram through a fixed finite
ensemble of coordinate rotations. Its failure costs at most 1/(16*d^2);
the actual sample-energy tail costs 1/(8*d^2). Both fit the original
quarter budget without changing either gate. -/
theorem seed_window_good_failure (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | ¬SeedWindowGood (γ d) v} ≤
        (1/4 : ENNReal)*smallFailure d := by
  simpa only [SeedWindowGood] using eventually_seedWindow_failure_le h

/-- Entrywise matrix error after applying the actual eta vector and lift,
with the full sample-energy and sample-count factors explicit. -/
theorem liftMap_eta_error_qfBound {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (E : Mat s) {t : ℝ} (ht : 0 ≤ t) (hE : ∀i j,|E i j| ≤ t) :
    QFBound (liftMap v (E *ᵥ eta v))
      (t*(VerticalInverse.sampleSquaredNormSum v+(s : ℝ))*
        VerticalInverse.sampleSquaredNormSum v) := by
  have heta (i : Fin s) : |eta v i| ≤ (v i ⬝ᵥ v i)+1 := by
    have hsq : 0 ≤ v i ⬝ᵥ v i := by
      unfold dotProduct
      exact Finset.sum_nonneg (fun _ _=>mul_self_nonneg _)
    simp only [eta,Pi.sub_apply,Pi.one_apply,constraintMap_apply,Matrix.one_mulVec]
    rw [abs_le]
    constructor <;> linarith only [hsq]
  have hsum : (∑i,|eta v i|) ≤ VerticalInverse.sampleSquaredNormSum v+(s : ℝ) := by
    calc
      _ ≤ ∑i,((v i ⬝ᵥ v i)+1) := Finset.sum_le_sum (fun i _=>heta i)
      _ = _ := by simp [VerticalInverse.sampleSquaredNormSum,Finset.sum_add_distrib]
  have hw (i : Fin s) : |(E *ᵥ eta v) i| ≤
      t*(VerticalInverse.sampleSquaredNormSum v+(s : ℝ)) := by
    change |∑j,E i j*eta v j| ≤ _
    calc
      _ ≤ ∑j,|E i j*eta v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑j,|E i j| * |eta v j| := by simp only [abs_mul]
      _ ≤ ∑j,t * |eta v j| := Finset.sum_le_sum (fun j _=>
        mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg _))
      _ = t*(∑j,|eta v j|) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum ht
  exact VerticalInverse.liftMap_qfBound_of_abs_le v (E *ᵥ eta v) hw

/-- The full seed diagonal on the trace-free Gram window, at the radius
given by the Gaussian rotation moment before any graph coefficient estimates. -/
theorem seed_diagonal_at_rotation_radius (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧
      ¬QFBound (diagPart (calR v)) ((16*(sharpenedTraceOrder ε d : ℝ)+1) *
        Real.sqrt ((10^12 : ℝ)*(d : ℝ))/(d : ℝ))} ≤ (1/4 : ENNReal)*smallFailure d := by
  let B : ℝ := 10^12
  have hB : 0 < B := by norm_num [B]
  filter_upwards [h.calibrated, h.aspect_range, scaffold_eta_energy_failure_le,
    HorizontalSourceMoments.eventually_sharpened_source_Markov_ratio ε,
    eventually_sharpenedTraceOrder ε, eventually_ge_atTop (128 : ℕ)]
    with d hcal hwindow henergy hmarkov horder hd
  have hdpos : 0< d := by omega
  have hdR : (0 : ℝ)< d := by exact_mod_cast hdpos
  have hq : 0< sharpenedTraceOrder ε d := horder.2.1
  have hcal' : 2*((m d : ℝ)/(d : ℝ)^2)=γ d := by
    rw [hcal,aspect]
    ring
  have hsample : (d : ℝ)^2/8≤(m d : ℝ) := by
    have hh : (1/8 : ℝ)≤(m d : ℝ)/(d : ℝ)^2 := by
      linarith only [hcal',hwindow.1]
    have hl:=(le_div_iff₀ (sq_pos_of_ne_zero hdR.ne')).mp hh
    nlinarith only [hl]
  let F : (Fin (m d) → Fin d → ℝ) → Mat d:=scaffoldTruncatedSeed B
  let A : Set (Fin (m d) → Fin d → ℝ):={v | 2*(d : ℝ)< eta v ⬝ᵥeta v}
  let D : Set (Fin (m d) → Fin d → ℝ):={v | ∃i : Fin d,
    16*(sharpenedTraceOrder ε d : ℝ)*Real.sqrt (B*(d : ℝ))/(d : ℝ)< |F v i i|}
  have hAfail : gaussianSample d (m d) A≤ ENNReal.ofReal (1/(16*(d : ℝ)^2)) :=
    henergy (m d) (γ d) hcal' (by linarith only [hwindow.1]) hwindow.2
  have hDfail : gaussianSample d (m d) D≤ ENNReal.ofReal (1/(8*(d : ℝ)^2)) :=
    (scaffold_rotation_diagonal_failure_le hdpos F
      (scaffold_measurable_truncatedSeed_entry B)
      (scaffoldTruncatedSeed_isSymm B) (scaffoldTruncatedSeed_trace B)
      (scaffoldTruncatedSeed_rotate B) (mul_pos hB hdR)
      (scaffoldTruncatedSeed_frob_le hB.le) (sharpenedTraceOrder ε d) hq).trans
      (ENNReal.ofReal_le_ofReal hmarkov)
  have hsub : {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧ ¬QFBound
      (diagPart (calR v)) ((16*(sharpenedTraceOrder ε d : ℝ)+1)*Real.sqrt (B*(d : ℝ))/(d : ℝ))}
      ⊆ A ∪ D := by
    intro v hv
    by_cases he : eta v ⬝ᵥeta v≤2*(d : ℝ)
    · by_cases hf : ∃i : Fin d,
          16*(sharpenedTraceOrder ε d : ℝ)*Real.sqrt (B*(d : ℝ))/(d : ℝ)< |F v i i|
      · exact Or.inr hf
      · apply False.elim
        apply hv.2
        have hg : scaffoldSeedDiagonalGood B v :=
          seed_calR_energy_trace_bounds hd hsample v hwindow.1 hwindow.2 hv.1.1 he
        apply scaffold_diagPart_qfBound_of_entries
        intro i
        have hfi : |F v i i|≤
            16*(sharpenedTraceOrder ε d : ℝ)*Real.sqrt (B*(d : ℝ))/(d : ℝ) :=
          le_of_not_gt (fun hh=>hf ⟨i,hh⟩)
        have hdiag:=(scaffold_calR_diagonal_le_truncated v hg hdpos i).trans
          (add_le_add hfi le_rfl)
        exact hdiag.trans_eq (by ring)
    · exact Or.inl (lt_of_not_ge he)
  calc
    _ ≤ gaussianSample d (m d) A+gaussianSample d (m d) D :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (1/(16*(d : ℝ)^2))+ENNReal.ofReal (1/(8*(d : ℝ)^2)) :=
      add_le_add hAfail hDfail
    _ ≤ _ := by
      have h14 : (1/4 : ENNReal)=ENNReal.ofReal (1/4 : ℝ) := by
        symm
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      unfold smallFailure
      rw [h14,show (-2 : ℝ)=-(2 : ℝ) by norm_num,
        Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_ofNat,
        ←ENNReal.ofReal_mul (by norm_num : (0 : ℝ)≤1/4),
        ←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have heq : 1/(16*(d : ℝ)^2)+1/(8*(d : ℝ)^2)=(3/16 : ℝ)*((d : ℝ)^2)⁻¹ := by
        field_simp; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by norm_num : (3/16 : ℝ)≤1/4) (by positivity)

/-! ## Actual whole signed middle tails -/

end EllipsoidFitting.Graph.RemainingScaffold

end
