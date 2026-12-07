import refactor.graph_matrices.moments

/-!
# From moments to operator norms

Operator norms are the `ℓ²` operator norms (`Matrix.Norms.L2Operator`).

* `opNorm_sq_le_frobSq`: `‖A‖² ≤ Σ_{i,j} A_{ij}²`.
* `frobSq_eq_trace`: `Σ_{i,j} A_{ij}² = tr(Aᵀ A)`.
* `opNorm_pow_le_trace` (**trace method**): `‖A‖^(2·2^j) ≤ tr((Aᵀ A)^(2^j))` for every `j`.
* `measure_opNorm_ge_le` (**Markov**): for a random matrix whose trace moment is integrable,
  `P(‖A‖ ≥ t) ≤ E[tr((Aᵀ A)^(2^j))] / t^(2·2^j)`.
* `isPolyFn_trace_pow`: the trace moments of a matrix with polynomial entries are polynomial, hence
  integrable; `Shape.matrix_eq_map_matrixPoly` makes every graph matrix such a matrix, so
  `Shape.measure_opNorm_ge_le` applies to graph matrices directly.
-/

open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.GraphMatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The squared Frobenius norm. -/
def frobSq (A : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem frobSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem mulVec_sq_sum_le (A : Matrix ι κ ℝ) (y : κ → ℝ) :
    ∑ i, (A.mulVec y) i ^ 2 ≤ frobSq A * ∑ j, y j ^ 2 := by
  have he (i : ι) : (A.mulVec y) i ^ 2 ≤ (∑ j, A i j ^ 2) * ∑ j, y j ^ 2 := by
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (A i) y
  calc ∑ i, (A.mulVec y) i ^ 2 ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, y j ^ 2 :=
        Finset.sum_le_sum fun i _ => he i
    _ = frobSq A * ∑ j, y j ^ 2 := by rw [← Finset.sum_mul]; rfl

/-- The operator norm is at most the Frobenius norm. -/
theorem opNorm_sq_le_frobSq (A : Matrix ι κ ℝ) : ‖A‖ ^ 2 ≤ frobSq A := by
  have hF := frobSq_nonneg A
  have hle : ‖A‖ ≤ Real.sqrt (frobSq A) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt hF, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa using mulVec_sq_sum_le A (WithLp.ofLp x)
  calc ‖A‖ ^ 2 ≤ Real.sqrt (frobSq A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = frobSq A := Real.sq_sqrt hF

theorem frobSq_eq_trace (A : Matrix ι κ ℝ) : frobSq A = (A.transpose * A).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

theorem opNorm_transpose_mul_self (A : Matrix ι κ ℝ) : ‖A.transpose * A‖ = ‖A‖ * ‖A‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- **Trace method.** -/
theorem opNorm_pow_le_trace (A : Matrix ι κ ℝ) (j : ℕ) :
    ‖A‖ ^ (2 * 2 ^ j) ≤ ((A.transpose * A) ^ (2 ^ j)).trace := by
  set B := A.transpose * A with hB
  have hsym : B.transpose = B := by rw [hB, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hpowsym : ∀ n, (B ^ n).transpose = B ^ n := fun n => by
    rw [Matrix.transpose_pow, hsym]
  have hnorm : ∀ k, ‖B ^ (2 ^ k)‖ = ‖B‖ ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := opNorm_transpose_mul_self (B ^ (2 ^ k))
      rw [hpowsym, ← pow_add, ← two_mul, ← pow_succ'] at h
      rw [h, ih, ← pow_add, ← two_mul, ← pow_succ']
  have hA : ‖A‖ ^ 2 = ‖B‖ := by rw [hB, opNorm_transpose_mul_self, sq]
  cases j with
  | zero =>
    simp only [pow_zero, mul_one, pow_one]
    exact (opNorm_sq_le_frobSq A).trans (frobSq_eq_trace A).le
  | succ k =>
    have h1 : ‖A‖ ^ (2 * 2 ^ (k + 1)) = ‖B ^ (2 ^ k)‖ ^ 2 := by
      rw [hnorm, ← hA, ← pow_mul, ← pow_mul]
      ring_nf
    rw [h1]
    refine (opNorm_sq_le_frobSq _).trans ?_
    rw [frobSq_eq_trace, hpowsym, ← pow_add, ← two_mul, ← pow_succ']

/-- The trace moments of the trace method are nonnegative. -/
theorem trace_pow_nonneg (A : Matrix ι κ ℝ) (j : ℕ) : 0 ≤ ((A.transpose * A) ^ (2 ^ j)).trace :=
  (pow_nonneg (norm_nonneg A) _).trans (opNorm_pow_le_trace A j)

/-- **Markov's inequality for operator norms.** -/
theorem measure_opNorm_ge_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → Matrix ι κ ℝ) (j : ℕ)
    (hint : Integrable (fun ω => (((A ω).transpose * A ω) ^ (2 ^ j)).trace) μ) {t : ℝ} (ht : 0 < t) :
    μ {ω | t ≤ ‖A ω‖} ≤
      ENNReal.ofReal ((∫ ω, (((A ω).transpose * A ω) ^ (2 ^ j)).trace ∂μ) / t ^ (2 * 2 ^ j)) := by
  set f := fun ω => (((A ω).transpose * A ω) ^ (2 ^ j)).trace
  have hε : 0 < t ^ (2 * 2 ^ j) := pow_pos ht _
  have hsub : {ω | t ≤ ‖A ω‖} ⊆ {ω | t ^ (2 * 2 ^ j) ≤ f ω} := fun ω hω =>
    (pow_le_pow_left₀ ht.le hω _).trans (opNorm_pow_le_trace (A ω) j)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun ω => trace_pow_nonneg (A ω) j) hint (t ^ (2 * 2 ^ j))
  have hfin : μ {ω | t ^ (2 * 2 ^ j) ≤ f ω} ≠ ⊤ := measure_ne_top _ _
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.le_ofReal_iff_toReal_le hfin (div_nonneg (integral_nonneg fun ω =>
    trace_pow_nonneg (A ω) j) hε.le), le_div_iff₀ hε, mul_comm]
  exact hmk

/-- The trace moments of a matrix with polynomial entries are polynomials in the sample. -/
theorem isPolyFn_trace_pow {m d : ℕ} (P : Matrix ι κ (MvPolynomial (Fin m × Fin d) ℝ)) (n : ℕ) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (((P.map (MvPolynomial.eval fun p => v p.1 p.2)).transpose *
        P.map (MvPolynomial.eval fun p => v p.1 p.2)) ^ n).trace) := by
  refine ⟨((P.transpose * P) ^ n).trace, fun v => ?_⟩
  set f := MvPolynomial.eval fun p : Fin m × Fin d => v p.1 p.2
  have hmap : ((P.map f).transpose * P.map f) ^ n = ((P.transpose * P) ^ n).map f := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← RingHom.mapMatrix_apply,
      ← RingHom.mapMatrix_apply, map_pow]
  show (((P.map f).transpose * P.map f) ^ n).trace = f ((P.transpose * P) ^ n).trace
  rw [hmap]
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]

namespace Shape

variable (τ : Shape) {m d : ℕ}

/-- Every graph matrix is the evaluation of its polynomial matrix. -/
theorem matrix_eq_map_matrixPoly (v : Fin m → Fin d → ℝ) :
    τ.matrix v = τ.matrixPoly.map (MvPolynomial.eval fun p => v p.1 p.2) := by
  ext r q
  exact (τ.eval_matrixPoly v r q).symm

/-- **High-probability norm bounds for graph matrices.** -/
theorem measure_opNorm_ge_le (j : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v | t ≤ ‖τ.matrix v‖} ≤
      ENNReal.ofReal ((∫ v, (((τ.matrix v).transpose * τ.matrix v) ^ (2 ^ j)).trace
        ∂gaussianSample d m) / t ^ (2 * 2 ^ j)) := by
  apply GraphMatrix.measure_opNorm_ge_le _ (fun v => τ.matrix v) j _ ht
  simp_rw [matrix_eq_map_matrixPoly]
  exact (isPolyFn_trace_pow τ.matrixPoly (2 ^ j)).integrable

end Shape

end EllipsoidFitting.GraphMatrix
