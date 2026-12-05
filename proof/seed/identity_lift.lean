import proof.ridge.high_moment
import proof.ridge.row_moments
import proof.matrix_fourth_variance
import proof.bounded_product_integration
import proof.ridge.regularity
import proof.seed.trace_bound

/-!
# The inverse lift of the identity, `‖offdiagInverseProjection v 1‖ ≤ C d^(6/7)`

Write `Y = projPerp v 1` for the part of the identity orthogonal to the lifted span, and
`τ = Tr Y / d`. The off-diagonal part of `Y` lies in the off-diagonal lifted span and has the
constraints of minus the diagonal part, so the off-diagonal inverse lift of `diag Y` is
`-offdiag Y`. Splitting `diag Y = τ I + diag y` with `y` trace free gives the exact identity

  `offdiagInverseProjection v 1 = -(1/τ) (offdiag Y + offdiagInverseProjection v (diag y))`.

On the windows `Tr Y` is of order one, so `1/τ = O(d)`. The second lift is bounded by the length
of `y`. Both `Y` and `y` are compared with the capped ridge residual at `λ = d^(-1/7)`, whose
operator norm and diagonal fluctuation are at most `d^(-1/7)` except with probability
`O(d^(-17/7))` and `O(d^(-15/7))`, by the sixteenth trace moment and the rotation-invariant
diagonal moment. The row-norm gate costs `d^(-2)/64`.
-/

open Matrix MeasureTheory Filter Topology ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof Quantitative CompressedLiftGram GramRankOne MPInverse
open ProductVariance ProjectedIdentityRotation

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-! ## The exact identity -/

/-- The off-diagonal inverse lift of the diagonal of the projected identity is minus its
off-diagonal part. -/
theorem offdiagInverseProjection_diagonalPart_projPerp_one {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det) :
    offdiagInverseProjection v (diagonalPart (projPerp v (1 : Mat d))) =
      -offdiagProjection d (projPerp v (1 : Mat d)) := by
  set c := (gramMatrix v)⁻¹ *ᵥ constraintMap v (1 : Mat d) with hc
  have hY : projPerp v (1 : Mat d) = 1 - liftMap v c := by
    rw [projPerp_apply, projS_apply]
  have hoff1 : offdiagProjection d (1 : Mat d) = 0 := by
    ext i j
    by_cases h : i = j <;> simp [SeedAlgebra.seedOffDiag, h]
  have hoffY : offdiagProjection d (projPerp v (1 : Mat d)) = -offdiagLift v c := by
    rw [hY, map_sub, hoff1, zero_sub]
    rfl
  have hconY : constraintMap v (projPerp v (1 : Mat d)) = 0 := by
    rw [hY, map_sub, constraintMap_liftMap, hc, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec, sub_self]
  have hdiag : constraintMap v (diagonalPart (projPerp v (1 : Mat d))) =
      offdiagGram v *ᵥ c := by
    rw [diagonalPart, map_sub, hconY, hoffY, map_neg, constraintMap_offdiagLift, zero_sub,
      neg_neg]
  change offdiagLift v ((offdiagGram v)⁻¹ *ᵥ
    constraintMap v (diagonalPart (projPerp v (1 : Mat d)))) = _
  rw [hdiag, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec, hoffY,
    neg_neg]

/-- **The identity lift through the projected identity.** -/
theorem offdiagInverseProjection_one_eq {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (htr : (projPerp v (1 : Mat d)).trace ≠ 0) :
    offdiagInverseProjection v (1 : Mat d) =
      -((d : ℝ) / (projPerp v (1 : Mat d)).trace) •
        (offdiagProjection d (projPerp v (1 : Mat d)) +
          offdiagInverseProjection v (Matrix.diagonal fun i =>
            projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d)) := by
  have h1 := offdiagInverseProjection_diagonalPart_projPerp_one v hG hM
  set Y := projPerp v (1 : Mat d) with hYdef
  have hsplit : (Matrix.diagonal fun i => Y i i - Y.trace / d) =
      diagonalPart Y - (Y.trace / d) • (1 : Mat d) := by
    ext i j
    rw [Matrix.sub_apply, diagonalPart_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Matrix.one_apply_ne h]
  rw [hsplit, map_sub, map_smul, h1]
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    ext i
    exact i.elim0
  · have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hk : (d : ℝ) / Y.trace * (Y.trace / d) = 1 := by field_simp
    rw [show offdiagProjection d Y + (-offdiagProjection d Y -
        (Y.trace / d) • offdiagInverseProjection v (1 : Mat d)) =
        -((Y.trace / d) • offdiagInverseProjection v (1 : Mat d)) by abel,
      neg_smul_neg, smul_smul, hk, one_smul]

/-! ## Deterministic bounds on the windows -/

/-! ## Deterministic bounds on the windows -/

/-! ### Helpers (t10) for the deterministic window bounds -/

/-- Cauchy–Schwarz for real vectors. -/
theorem t10_cs {n : ℕ} (a b : Fin n → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

private theorem t10_dot_self_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ a ⬝ᵥ a := by
  simpa using dotProduct_star_self_nonneg a

/-- Both sides of the quadratic form of a matrix on the window. -/
theorem t10_window_qf {s : ℕ} {A : Mat s} {z : ℝ}
    (hA : QFBound (A - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (x : Fin s → ℝ) :
    (1 + z - 2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ (1 + z + 2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (x ⬝ᵥ x) := by
  have h := abs_le.mp (hA.2 x)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h
  constructor <;> linarith [h.1, h.2]

/-- The window gap `1 + z - 2.002 √z ≥ 1/100`. -/
private theorem t10_window_gap {z : ℝ} (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4) :
    (1 / 100 : ℝ) ≤ 1 + z - 2 * Real.sqrt z * (1001 / 1000 : ℝ) := by
  have hR : 0 ≤ 2 * Real.sqrt z * (1001 / 1000 : ℝ) := by positivity
  exact mp_window_lower_bound hz hz1 (by
    rw [show 1 + z - 2 * Real.sqrt z * (1001 / 1000 : ℝ) - (1 + z) =
      -(2 * Real.sqrt z * (1001 / 1000 : ℝ)) by ring, abs_neg, abs_of_nonneg hR])

/-- On the window, `|A x|² ≤ (7/2) xᵀ A x`. -/
private theorem t10_window_sq_le {s : ℕ} {A : Mat s} {z : ℝ} (hz : 1 / 4 ≤ z)
    (hz1 : z ≤ 3 / 4)
    (hA : QFBound (A - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (x : Fin s → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ 7 / 2 * (x ⬝ᵥ (A *ᵥ x)) := by
  have hR : 0 ≤ 2 * Real.sqrt z * (1001 / 1000 : ℝ) := by positivity
  have hgap := t10_window_gap hz hz1
  have hx := t10_dot_self_nonneg x
  have hnorm := MiddleTailSourceVariance.norm_le_of_qfBound hA hR
  have hn2 : ‖A - (1 + z) • (1 : Mat s)‖ ^ 2 ≤ (2 * Real.sqrt z * (1001 / 1000 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hE := (dotProduct_mulVec_self_le_l2_opNorm (A - (1 + z) • (1 : Mat s)) x).trans
    (mul_le_mul_of_nonneg_right hn2 hx)
  have hexp : ((A - (1 + z) • (1 : Mat s)) *ᵥ x) ⬝ᵥ ((A - (1 + z) • (1 : Mat s)) *ᵥ x) =
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) - 2 * (1 + z) * (x ⬝ᵥ (A *ᵥ x)) + (1 + z) ^ 2 * (x ⬝ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm x (A *ᵥ x)]
    ring
  rw [hexp] at hE
  have hlow := (t10_window_qf hA x).1
  have hAx : 0 ≤ x ⬝ᵥ (A *ᵥ x) := le_trans (mul_nonneg (by linarith) hx) hlow
  have h1 : 0 ≤ ((1 + z) - 2 * Real.sqrt z * (1001 / 1000 : ℝ)) *
      ((1 + z) + 2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (x ⬝ᵥ x) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx
  have h2 : 2 * (1 + z) * (x ⬝ᵥ (A *ᵥ x)) ≤ 7 / 2 * (x ⬝ᵥ (A *ᵥ x)) :=
    mul_le_mul_of_nonneg_right (by linarith) hAx
  nlinarith [hE, h1, h2]

/-- The scalar inequalities behind the trace bounds. -/
private theorem t10_scalar_core {d p C U : ℝ} (hd : 1 ≤ d) (hC : 0 ≤ C)
    (h1 : C / 100 * d ≤ (d - p) * p)
    (h2 : (d - p) ^ 2 * U ≤ 7 / 2 * ((d - p) * p) * d)
    (h3 : p ^ 2 ≤ U * C)
    (hU1 : d ^ 2 / 32 ≤ U) (hU2 : U ≤ 9 / 4 * d ^ 2) :
    1 / 226 ≤ d - p ∧ d - p ≤ 128 := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d ^ 2 := by positivity
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU1
  have hCd : 0 ≤ C / 100 * d := by positivity
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp] at h2
    have h2' : d ^ 2 * U ≤ 0 := by linarith [h2]
    linarith [mul_pos hd2 hU0]
  have hprod : 0 ≤ (d - p) * p := le_trans hCd h1
  have hp : 0 < p := by
    rcases lt_or_gt_of_ne hp0 with hneg | hpos
    · exfalso
      have hdp : 0 < d - p := by linarith
      have : (d - p) * p < 0 := mul_neg_of_pos_of_neg hdp hneg
      linarith
    · exact hpos
  have hdp : 0 < d - p := by
    by_contra hle
    have hle' : d - p ≤ 0 := not_lt.mp hle
    have h0 : (d - p) * p ≤ 0 := by nlinarith
    have hC0 : C / 100 * d ≤ 0 := le_trans h1 h0
    have hC0' : C ≤ 0 := by
      by_contra hc
      have hc' : 0 < C := not_le.mp hc
      have : 0 < C / 100 * d := by positivity
      linarith
    have hUC : U * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hU0.le hC0'
    have : 0 < p ^ 2 := by positivity
    linarith
  constructor
  · have hC' : C * d ≤ 100 * ((d - p) * p) := by linarith
    have h4 : p ^ 2 * d ≤ U * (100 * ((d - p) * p)) := by
      calc p ^ 2 * d ≤ U * C * d := mul_le_mul_of_nonneg_right h3 hd0.le
        _ = U * (C * d) := by ring
        _ ≤ U * (100 * ((d - p) * p)) := mul_le_mul_of_nonneg_left hC' hU0.le
    have h5 : p * d ≤ 100 * U * (d - p) := by
      have : p * (p * d) ≤ p * (100 * U * (d - p)) := by nlinarith [h4]
      exact le_of_mul_le_mul_left this hp
    have h6 : p * d ≤ 225 * d ^ 2 * (d - p) := by
      have : 100 * U * (d - p) ≤ 225 * d ^ 2 * (d - p) := by
        apply mul_le_mul_of_nonneg_right _ hdp.le
        linarith
      linarith
    have h7 : p ≤ 225 * d * (d - p) := by
      have : d * p ≤ d * (225 * d * (d - p)) := by nlinarith [h6]
      exact le_of_mul_le_mul_left this hd0
    by_contra hlt
    have hlt' : d - p < 1 / 226 := not_le.mp hlt
    have h8 : (d - p) * d ≤ 1 / 226 * d := mul_le_mul_of_nonneg_right hlt'.le hd0.le
    nlinarith [h7, h8, hlt', hd]
  · have h4 : (d - p) * U ≤ 7 / 2 * p * d := by
      have : (d - p) * ((d - p) * U) ≤ (d - p) * (7 / 2 * p * d) := by nlinarith [h2]
      exact le_of_mul_le_mul_left this hdp
    have h5 : (d - p) * (d ^ 2 / 32) ≤ 7 / 2 * d * d := by
      calc (d - p) * (d ^ 2 / 32) ≤ (d - p) * U := mul_le_mul_of_nonneg_left hU1 hdp.le
        _ ≤ 7 / 2 * p * d := h4
        _ ≤ 7 / 2 * d * d := by nlinarith
    have h6 : (d - p) * d ^ 2 ≤ 112 * d ^ 2 := by nlinarith [h5]
    have h7 : d - p ≤ 112 := le_of_mul_le_mul_right h6 hd2
    linarith

/-- The trace bounds from the coefficient equation `d T c = (d - u⬝c) u`. -/
private theorem t10_vector_core {s : ℕ} (T : Mat s) (u c : Fin s → ℝ) {d : ℝ} (hd : 1 ≤ d)
    (hTc : d • (T *ᵥ c) = (d - u ⬝ᵥ c) • u)
    (hlb : (1 / 100 : ℝ) * (c ⬝ᵥ c) ≤ c ⬝ᵥ (T *ᵥ c))
    (hsq : (T *ᵥ c) ⬝ᵥ (T *ᵥ c) ≤ 7 / 2 * (c ⬝ᵥ (T *ᵥ c)))
    (hU1 : d ^ 2 / 32 ≤ u ⬝ᵥ u) (hU2 : u ⬝ᵥ u ≤ 9 / 4 * d ^ 2) :
    1 / 226 ≤ d - u ⬝ᵥ c ∧ d - u ⬝ᵥ c ≤ 128 := by
  have hcT : d * (c ⬝ᵥ (T *ᵥ c)) = (d - u ⬝ᵥ c) * (u ⬝ᵥ c) := by
    have h := congrArg (fun x => c ⬝ᵥ x) hTc
    simp only [dotProduct_smul, smul_eq_mul] at h
    rw [h, dotProduct_comm c u]
  have hTT : d ^ 2 * ((T *ᵥ c) ⬝ᵥ (T *ᵥ c)) = (d - u ⬝ᵥ c) ^ 2 * (u ⬝ᵥ u) := by
    have h := congrArg (fun x => x ⬝ᵥ x) hTc
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
    linear_combination h
  have hcs : (u ⬝ᵥ c) ^ 2 ≤ (u ⬝ᵥ u) * (c ⬝ᵥ c) := t10_cs u c
  have hC : 0 ≤ c ⬝ᵥ c := t10_dot_self_nonneg c
  have hd0 : 0 < d := by linarith
  refine t10_scalar_core hd hC ?_ ?_ hcs hU1 hU2
  · have h := mul_le_mul_of_nonneg_left hlb hd0.le
    linarith [hcT]
  · have h := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ d ^ 2)
    have hcT' : d ^ 2 * (c ⬝ᵥ (T *ᵥ c)) = d * ((d - u ⬝ᵥ c) * (u ⬝ᵥ c)) := by
      rw [← hcT]; ring
    linarith [hTT, hcT']

/-- On the trace-free window and the row-norm gate, the projected identity has trace between
`1/226` and `128`. -/
theorem trace_projPerp_one_bounds {d s : ℕ} (hd : 0 < d) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4) (hs : (d : ℝ) ^ 2 / 8 ≤ s) (hs1 : (s : ℝ) ≤ (d : ℝ) ^ 2)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2) :
    1 / 226 ≤ (projPerp v (1 : Mat d)).trace ∧ (projPerp v (1 : Mat d)).trace ≤ 128 := by
  have hd0 : d ≠ 0 := hd.ne'
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hMlb := ridge_fullGram_loewnerLB_of_traceFree_window hd0 v hz hz1 hT
  have hM := isUnit_det_of_LoewnerLB hMlb (by norm_num)
  have htr : (projPerp v (1 : Mat d)).trace =
      (d : ℝ) - sampleNormVector v ⬝ᵥ ((gramMatrix v)⁻¹ *ᵥ sampleNormVector v) := by
    rw [projPerp_apply, projS_apply, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      ← frobInner_one_left, frobInner_comm, frobInner_liftMap_left,
      ← sampleNormVector_eq_constraint_one,
      dotProduct_comm ((gramMatrix v)⁻¹ *ᵥ sampleNormVector v)]
  have hMc : gramMatrix v *ᵥ ((gramMatrix v)⁻¹ *ᵥ sampleNormVector v) = sampleNormVector v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  rw [htr]
  generalize (gramMatrix v)⁻¹ *ᵥ sampleNormVector v = c at hMc ⊢
  -- the row-norm gate bounds `|u|²`
  have hua : ∀ a, sampleNormVector v a = v a ⬝ᵥ v a := by
    intro a
    rw [sampleNormVector_eq_constraint_one, constraintMap_apply, Matrix.one_mulVec]
  have hterm : ∀ a ∈ (Finset.univ : Finset (Fin s)),
      (1 / 4 : ℝ) ≤ sampleNormVector v a * sampleNormVector v a ∧
        sampleNormVector v a * sampleNormVector v a ≤ 9 / 4 := by
    intro a _
    rw [hua a]
    have h := abs_le.mp (hη a)
    constructor <;> nlinarith [h.1, h.2]
  have hsum1 := Finset.sum_le_sum (fun a ha => (hterm a ha).1)
  have hsum2 := Finset.sum_le_sum (fun a ha => (hterm a ha).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1 hsum2
  have hUdef : sampleNormVector v ⬝ᵥ sampleNormVector v =
      ∑ a, sampleNormVector v a * sampleNormVector v a := rfl
  have hU1 : (d : ℝ) ^ 2 / 32 ≤ sampleNormVector v ⬝ᵥ sampleNormVector v := by
    rw [hUdef]; linarith
  have hU2 : sampleNormVector v ⬝ᵥ sampleNormVector v ≤ 9 / 4 * (d : ℝ) ^ 2 := by
    rw [hUdef]; linarith
  -- the coefficient equation through the rank-one decomposition
  have hTc : (d : ℝ) • (traceFreeGram v *ᵥ c) =
      ((d : ℝ) - sampleNormVector v ⬝ᵥ c) • sampleNormVector v := by
    have h := hMc
    rw [gramMatrix_eq_traceFreeGram_add_rankOne hd0, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul] at h
    have hdd : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hdR.ne'
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination (d : ℝ) * hi - (sampleNormVector v ⬝ᵥ c * sampleNormVector v i) * hdd
  have hlb : (1 / 100 : ℝ) * (c ⬝ᵥ c) ≤ c ⬝ᵥ (traceFreeGram v *ᵥ c) :=
    le_trans (mul_le_mul_of_nonneg_right (t10_window_gap hz hz1) (t10_dot_self_nonneg c))
      (t10_window_qf hT c).1
  have hsq := t10_window_sq_le hz hz1 hT c
  exact t10_vector_core (traceFreeGram v) (sampleNormVector v) c hd1 hTc hlb hsq hU1 hU2

/-- The constraints of a diagonal matrix with trace-free diagonal are the trace-free diagonal
coordinates applied to the diagonal. -/
theorem t10_constraint_diagonal {d s : ℕ} (v : Fin s → Fin d → ℝ) (y : Fin d → ℝ)
    (hy : ∑ i, y i = 0) :
    constraintMap v (Matrix.diagonal y) =
      (Matrix.of fun i a => traceFreeDiagonalCoordinate v i a) *ᵥ y := by
  ext i
  have hR : ((Matrix.of fun i a => traceFreeDiagonalCoordinate v i a) *ᵥ y) i =
      ∑ a, traceFreeDiagonalCoordinate v i a * y a := rfl
  rw [hR, constraintMap_apply]
  simp only [traceFreeDiagonalCoordinate, sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hy, mul_zero, sub_zero]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The trace-free diagonal feature Gram is `P Pᵀ`. -/
theorem t10_diagGram_eq {d s : ℕ} (v : Fin s → Fin d → ℝ) :
    traceFreeDiagonalFeatureGram v =
      (Matrix.of fun i a => traceFreeDiagonalCoordinate v i a) *
        (Matrix.of fun i a => traceFreeDiagonalCoordinate v i a)ᵀ := by
  ext i j
  simp only [traceFreeDiagonalFeatureGram, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply]

/-- On both windows the constraints of a trace-free diagonal matrix have squared length at most
`4.004 √z` times the squared length of the diagonal. -/
theorem t10_diag_constraint_sq_le {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ)
    {z : ℝ}
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (y : Fin d → ℝ) (hy : ∑ i, y i = 0) :
    constraintMap v (Matrix.diagonal y) ⬝ᵥ constraintMap v (Matrix.diagonal y) ≤
      2 * (2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (y ⬝ᵥ y) := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin s) (Fin d) ℝ,
      P = Matrix.of fun i a => traceFreeDiagonalCoordinate v i a := ⟨_, rfl⟩
  have hw : constraintMap v (Matrix.diagonal y) = P *ᵥ y := by
    rw [hP]; exact t10_constraint_diagonal v y hy
  have hDg : traceFreeDiagonalFeatureGram v = P * Pᵀ := by
    rw [hP]; exact t10_diagGram_eq v
  have hy0 := t10_dot_self_nonneg y
  have hD : ∀ x : Fin s → ℝ, (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) ≤
      2 * (2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (x ⬝ᵥ x) := by
    intro x
    have hT1 := (t10_window_qf hT x).2
    have hG1 := (t10_window_qf hG x).1
    have hsplit : x ⬝ᵥ (traceFreeGram v *ᵥ x) =
        x ⬝ᵥ (offdiagGram v *ᵥ x) + (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) := by
      rw [traceFreeGram_eq_offdiag_add_diagonal hd, Matrix.add_mulVec, dotProduct_add, hDg,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x P (Pᵀ *ᵥ x),
        ← Matrix.mulVec_transpose]
    linarith
  rw [hw]
  have he : (P *ᵥ y) ⬝ᵥ (P *ᵥ y) = (Pᵀ *ᵥ (P *ᵥ y)) ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec (P *ᵥ y) P y, ← Matrix.mulVec_transpose]
  have hcs := t10_cs (Pᵀ *ᵥ (P *ᵥ y)) y
  rw [← he] at hcs
  have hq := hD (P *ᵥ y)
  have hw0 := t10_dot_self_nonneg (P *ᵥ y)
  rcases hw0.lt_or_eq with hpos | hzero
  · have h1 : ((P *ᵥ y) ⬝ᵥ (P *ᵥ y)) * ((P *ᵥ y) ⬝ᵥ (P *ᵥ y)) ≤
        ((P *ᵥ y) ⬝ᵥ (P *ᵥ y)) * (2 * (2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (y ⬝ᵥ y)) := by
      nlinarith [mul_le_mul_of_nonneg_right hq hy0]
    exact le_of_mul_le_mul_left h1 hpos
  · rw [← hzero]
    exact mul_nonneg (by positivity) hy0

/-- The Frobenius square of the off-diagonal lift of `G⁻¹ w` is at most `100 |w|²`. -/
theorem t10_lift_frob_le {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hGlb : LoewnerLB (offdiagGram v) (1 / 100)) (w : Fin s → ℝ) :
    frobInner (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ w))
        (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ w)) ≤ 100 * (w ⬝ᵥ w) := by
  have hGu := isUnit_det_of_LoewnerLB hGlb (by norm_num)
  have hGc : offdiagGram v *ᵥ ((offdiagGram v)⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]
  have hlb := hGlb.2 ((offdiagGram v)⁻¹ *ᵥ w)
  rw [frobInner_offdiagLift_self, hGc]
  rw [hGc] at hlb
  generalize (offdiagGram v)⁻¹ *ᵥ w = c at hlb ⊢
  have hcs := t10_cs c w
  have hw0 := t10_dot_self_nonneg w
  rcases le_or_gt (c ⬝ᵥ w) 0 with h | h
  · linarith
  · have h' : (c ⬝ᵥ w) * (c ⬝ᵥ w) ≤ (c ⬝ᵥ w) * (100 * (w ⬝ᵥ w)) := by
      nlinarith [mul_le_mul_of_nonneg_right hlb hw0]
    exact le_of_mul_le_mul_left h' h

/-- On both windows, the off-diagonal inverse lift of a trace-free diagonal matrix is bounded by
the length of its diagonal. -/
theorem offdiagInverseProjection_diagonal_qfBound {d s : ℕ} (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (y : Fin d → ℝ) (hy : ∑ i, y i = 0) :
    QFBound (offdiagInverseProjection v (Matrix.diagonal y)) (19 * Real.sqrt (y ⬝ᵥ y)) := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    refine ⟨Matrix.IsSymm.ext (fun i => i.elim0), fun x => ?_⟩
    simp [dotProduct]
  have hsz : Real.sqrt z ≤ 7 / 8 := sqrt_aspect_le_seven_eighths hz1
  have hy0 := t10_dot_self_nonneg y
  have hGlb := offdiagGram_loewnerLB_of_mp_window v hz hz1 hG
  have hww := t10_diag_constraint_sq_le hd.ne' v hT hG y hy
  have hL : offdiagInverseProjection v (Matrix.diagonal y) =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ constraintMap v (Matrix.diagonal y)) := rfl
  rw [hL]
  apply QFBound_of_frobInner_self_le (offdiagLift_isSymm v _) (by positivity)
  refine le_trans (t10_lift_frob_le v hGlb _) ?_
  have hsq : (19 * Real.sqrt (y ⬝ᵥ y)) ^ 2 = 361 * (y ⬝ᵥ y) := by
    rw [mul_pow, Real.sq_sqrt hy0]; norm_num
  rw [hsq]
  have hz' : Real.sqrt z * (y ⬝ᵥ y) ≤ 7 / 8 * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_right hsz hy0
  nlinarith [hww, hz', hy0]

/-- The projected identity is an orthogonal projection of the identity, so its squared Frobenius
norm is its trace. -/
theorem t11_frob_projPerp_one {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det) :
    frobInner (projPerp v (1 : Mat d)) (projPerp v (1 : Mat d)) =
      (projPerp v (1 : Mat d)).trace := by
  have h := projS_add_projPerp v (1 : Mat d)
  calc frobInner (projPerp v (1 : Mat d)) (projPerp v (1 : Mat d))
      = frobInner (projS v (1 : Mat d)) (projPerp v (1 : Mat d)) +
          frobInner (projPerp v (1 : Mat d)) (projPerp v (1 : Mat d)) := by
        rw [frobInner_projS_projPerp v hM, zero_add]
    _ = frobInner (projS v (1 : Mat d) + projPerp v (1 : Mat d)) (projPerp v (1 : Mat d)) :=
        (frobInner_add_left _ _ _).symm
    _ = frobInner (1 : Mat d) (projPerp v (1 : Mat d)) := by rw [h]
    _ = (projPerp v (1 : Mat d)).trace := frobInner_one_left _

/-- The trace-free diagonal of a matrix sums to zero. -/
private theorem t11_diag_sub_sum {d : ℕ} (hd : 0 < d) (X : Mat d) :
    ∑ i, (X i i - X.trace / d) = 0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hdR]
  exact sub_self _

/-! ## The probability estimate -/

end EllipsoidFitting.Graph.RemainingScaffold
