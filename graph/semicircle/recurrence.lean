import graph.unrestricted_wick_pairing_count
import Mathlib.Analysis.Complex.ExponentialBounds
import model.basic
import graph.construction_parameters
import graph.product_gaussian_polynomial_ibp
import graph.chain_reversal

/-!
# Recurrence

This module collects the following parts, each in its own section:

- `centering_dimension`: +# Dimension absorption at the actual trace order
- `error`: Algebra and integrability of the semicircle residual
- `recurrence`: The exact semicircle residual as a collision convolution
-/

/-! ## `centering_dimension` -/

section

/-!+# Dimension absorption at the actual trace order

The extra dimension in the elementary norm-based centering estimate is
absorbed by a constant in its moment radius at logarithmic trace order.+-/

open Filter Topology

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

theorem dimension_add_one_le_two_pow {d k : ℕ} (hd : 2 ≤ d)
    (hk : 3 * Real.log (d : ℝ) ≤ (k : ℝ)) :
    (d : ℝ) + 1 ≤ (2 : ℝ)^k := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
  have hl2 : (2 : ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he : 2*Real.log (d : ℝ) ≤ (k : ℝ)*Real.log 2 := by
    have ha := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ 3*Real.log (d : ℝ))
    have hb := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ Real.log 2)
    nlinarith
  have hpow : (d : ℝ)^2 ≤ (2 : ℝ)^k := by
    have hh := Real.exp_le_exp.mpr he
    have hleft : Real.exp (2*Real.log (d : ℝ)) = (d : ℝ)^2 := by
      calc
        _ = Real.exp (Real.log (d : ℝ))^2 := Real.exp_nat_mul _ 2
        _ = _ := by rw [Real.exp_log hd0]
    rw [hleft] at hh
    simpa only [Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ)<2)] using hh
  exact (by nlinarith : (d : ℝ)+1 ≤ (d : ℝ)^2).trans hpow

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `error` -/

section

/-!
# Algebra and integrability of the semicircle residual

Reversing the chain of graph factors proves symmetry for arbitrary signed
coefficient vectors. The actual Chebyshev residual and its centered version
are polynomial functions of the sample, hence all trace moments are integrable.
These facts require no probabilistic graph-estimate assumption.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

noncomputable def semicircleError {d m : ℕ} (f : DerivationTree →₀ ℝ) (j : ℕ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  aeval (evaluate v f) (varianceChebyshev 1 j) -
    evaluateFramed v (properHorizontalChain f j)

private theorem chain_matrix_reverse {d m : ℕ} (ts : List DerivationTree)
    (v : Fin m → Fin d → ℝ) :
    ((FramedShape.chain (ts.map Cactus.encode)).toShape.matrix v)ᵀ =
      (FramedShape.chain (ts.reverse.map Cactus.encode)).toShape.matrix v := by
  by_cases hts : ts = []
  · subst ts
    exact (BipartiteShape.matrix_isSymm _
      ((FramedShape.chain []).transposeIso (by intro s; rfl)) v).eq
  · have he := (SquareTree.chainReverseFirstPortIso (ts.map SquareTree.expand)
        (by simpa using hts)).iso.matrix_eq v
    rw [BipartiteShape.matrix_transpose] at he
    simpa only [SquareTree.chainFrame, SquareTree.encodeList_eq_map, List.map_map,
      Function.comp_def, SquareTree.encode_expand, List.map_reverse] using he

private theorem ofFn_rev {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.rev]
    omega

theorem evaluateFramed_horizontal_isSymm {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) :
    (evaluateFramed v (properHorizontalChain f j)).IsSymm := by
  let e : (Fin j → f.support) ≃ (Fin j → f.support) :=
    { toFun := fun t i => t i.rev
      invFun := fun t i => t i.rev
      left_inv := by intro t; funext i; simp
      right_inv := by intro t; funext i; simp }
  change (evaluateFramed v (properHorizontalChain f j))ᵀ = _
  simp only [properHorizontalChain, map_sum, evaluateFramed,
    Finsupp.linearCombination_single, Matrix.transpose_sum, Matrix.transpose_smul]
  apply Fintype.sum_equiv e
  intro children
  have hprod : (∏ i : Fin j, f (children i).val) = ∏ i : Fin j, f (children i.rev).val := by
    apply Fintype.prod_equiv Fin.revPerm
    intro i
    simp
  have hrev : (List.ofFn (fun i => Cactus.encode (children i).val)).reverse =
      List.ofFn (fun i => Cactus.encode (children i.rev).val) := (ofFn_rev _).symm
  have hmat := chain_matrix_reverse (List.ofFn (fun i => (children i).val)) v
  simp only [List.map_ofFn, List.map_reverse, Function.comp_def] at hmat
  dsimp [e]
  rw [hprod, hmat, hrev]

theorem evaluateFramed_isPolyFn {d m : ℕ} (H : FramedCombination) (i k : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => evaluateFramed v H i k) := by
  simp only [evaluateFramed, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact IsPolyFn.sum _ fun t _ => (t.toShape.matrix_isPolyFn i k).smul (H t)

theorem matrix_aeval_isSymm {d : ℕ} {Y : Mat d} (hY : Y.IsSymm) (p : ℝ[X]) :
    (aeval Y p).IsSymm := by
  change (aeval Y p)ᵀ = _
  rw [Polynomial.aeval_eq_sum_range, Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.transpose_smul, (hY.pow l).eq]

theorem semicircleError_isSymm {d m : ℕ} (f : DerivationTree →₀ ℝ) (j : ℕ)
    (v : Fin m → Fin d → ℝ) : (semicircleError f j v).IsSymm :=
  (matrix_aeval_isSymm (evaluate_isSymm f v) _).sub (evaluateFramed_horizontal_isSymm f j v)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `recurrence` -/

section

/-!
# The exact semicircle residual as a collision convolution

The zero level of the recurrence is the identity matrix. It must be specified
separately: the raw empty injective horizontal graph has two distinct boundary
vertices and does not evaluate to the identity. Positive levels below are the
actual proper horizontal chains from the graph construction.

No collision estimate is assumed in the identities. The final norm transfer
has explicit operator-norm hypotheses on the full collision matrices, which
can be nonsymmetric. Its conclusion is a quadratic-form bound on the genuine
symmetric semicircle residual.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

theorem evaluateFramed_horizontal_one {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    evaluateFramed v (properHorizontalChain f 1) = evaluate v f := by
  classical
  simp only [properHorizontalChain, map_sum, evaluateFramed,
    Finsupp.linearCombination_single]
  calc
    _ = ∑ t : f.support, f t.val • (Cactus.encode t.val).toShape.matrix v := by
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) f.support)
      intro children
      simp [List.ofFn_succ, FramedShape.chain, Equiv.funUnique, Equiv.piUnique]
    _ = _ := by
      simp only [evaluate, Finsupp.linearCombination_apply, Finsupp.sum]
      simpa only [Finset.univ_eq_attach] using
        f.support.sum_attach (fun t => f t • (Cactus.encode t).toShape.matrix v)

/-- The identity at arity zero, and the actual injective horizontal chain at
every positive arity. -/
noncomputable def horizontalRecurrenceLevel {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  if j = 0 then 1 else evaluateFramed v (properHorizontalChain f j)

@[simp] theorem horizontalRecurrenceLevel_zero {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : horizontalRecurrenceLevel f 0 v = 1 := by
  simp [horizontalRecurrenceLevel]

@[simp] theorem horizontalRecurrenceLevel_one {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : horizontalRecurrenceLevel f 1 v = evaluate v f := by
  simp [horizontalRecurrenceLevel, evaluateFramed_horizontal_one]

theorem horizontalRecurrenceLevel_pos {d m : ℕ} (f : DerivationTree →₀ ℝ)
    {j : ℕ} (hj : 0 < j) (v : Fin m → Fin d → ℝ) :
    horizontalRecurrenceLevel f j v = evaluateFramed v (properHorizontalChain f j) := by
  simp [horizontalRecurrenceLevel, Nat.ne_of_gt hj]

/-- The complete algebraic collision at a positive step, including the isolated
backtracking, nonbacktracking, and merged-boundary contributions. -/
noncomputable def semicircleCollision {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  evaluate v f * horizontalRecurrenceLevel f s v -
    horizontalRecurrenceLevel f (s + 1) v - horizontalRecurrenceLevel f (s - 1) v

/-- The corrected residual has zero initial levels and agrees with the requested
semicircle residual at every positive arity. -/
noncomputable def semicircleRecurrenceResidual {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  aeval (evaluate v f) (varianceChebyshev 1 j) - horizontalRecurrenceLevel f j v

theorem semicircleRecurrenceResidual_pos {d m : ℕ} (f : DerivationTree →₀ ℝ)
    {j : ℕ} (hj : 0 < j) (v : Fin m → Fin d → ℝ) :
    semicircleRecurrenceResidual f j v = semicircleError f j v := by
  rw [semicircleRecurrenceResidual, horizontalRecurrenceLevel_pos f hj]
  rfl

theorem horizontal_collision_recurrence {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (t : ℕ) (v : Fin m → Fin d → ℝ) :
    evaluate v f * horizontalRecurrenceLevel f (t + 1) v =
      horizontalRecurrenceLevel f (t + 2) v + horizontalRecurrenceLevel f t v +
        semicircleCollision f (t + 1) v := by
  simp only [semicircleCollision, Nat.add_sub_cancel, Nat.add_assoc]
  abel

/-- The exact all-arity collision sum. Its empty sums correctly give zero at
arity zero and one. Matrix factors remain in their original multiplication order. -/
theorem semicircleRecurrenceResidual_eq_collision_sum {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j : ℕ) (v : Fin m → Fin d → ℝ) :
    semicircleRecurrenceResidual f j v =
      ∑ s ∈ Finset.Ico 1 j,
        aeval (evaluate v f) (varianceChebyshev 1 (j - 1 - s)) * semicircleCollision f s v := by
  have h := three_term_propagation (evaluate v f)
    (fun t => horizontalRecurrenceLevel f t v) (fun s => semicircleCollision f s v)
    (varianceChebyshev 1) (varianceChebyshev_zero 1) (varianceChebyshev_one 1)
    (fun t => by simp [varianceChebyshev_add_two])
    (horizontalRecurrenceLevel_zero f v) (horizontalRecurrenceLevel_one f v)
    (fun t => horizontal_collision_recurrence f t v) j
  rw [semicircleRecurrenceResidual, h]
  abel

theorem semicircleError_eq_collision_sum {d m : ℕ}
    (f : DerivationTree →₀ ℝ) {j : ℕ} (hj : 0 < j) (v : Fin m → Fin d → ℝ) :
    semicircleError f j v =
      ∑ s ∈ Finset.Ico 1 j,
        aeval (evaluate v f) (varianceChebyshev 1 (j - 1 - s)) * semicircleCollision f s v := by
  rw [← semicircleRecurrenceResidual_pos f hj]
  exact semicircleRecurrenceResidual_eq_collision_sum f j v

/-- A scalar polynomial bound on the spectral interval gives its true Euclidean
operator-norm bound. -/
theorem norm_aeval_le_of_QFBound {d : ℕ} {Q : Mat d} {r B : ℝ}
    (hQ : QFBound Q r) (p : ℝ[X]) (hB : 0 ≤ B)
    (hp : ∀ x ∈ Set.Icc (-r) r, |p.eval x| ≤ B) : ‖aeval Q p‖ ≤ B := by
  have hsa : IsSelfAdjoint Q := (isHermitian_iff_isSymm.mpr hQ.1).isSelfAdjoint
  rw [← cfc_polynomial p Q hsa]
  apply norm_cfc_le hB
  intro x hx
  simpa only [Real.norm_eq_abs] using hp x (spectrum_subset_Icc_of_QFBound hQ hx)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
