import proof.ridge.row_moments
import proof.matrix_fourth_variance
import proof.bounded_product_integration
import proof.ridge.regularity
import graph.vertical.receiver_leave_one_row

/-!
# Eighth and sixteenth trace moments of the capped ridge residual

For sample counts at most `d²` the capped ridge residual `Ŷ_λ` has
`E Tr Ŷ_λ⁸ ≤ C/(λ⁸ d³)` and `E Tr Ŷ_λ¹⁶ ≤ C/(λ¹⁶ d⁷)`, the scaling of a matrix whose operator
norm is of order `λ⁻¹ d^(-1/2)`.

Both estimates come from the fourth-moment estimate by one doubling step each. The Efron–Stein
inequality for the matrix `Ŷⁿ`, whose mean is a multiple of the identity by rotation invariance,
gives `E Tr Ŷ²ⁿ ≤ (E Tr Ŷⁿ)²/d + Σᵢ E ‖Ŷⁿ - Ŷ₍ᵢ₎ⁿ‖²_F`, where `Ŷ₍ᵢ₎` is the residual with row `i`
zeroed. The row delta `D = Ŷ - Ŷ₍ᵢ₎` controls each summand:
the one-delta part through the directional second moment of `D` and a log-convexity estimate
(`trace_sandwich_le`), the remaining part through the Frobenius moments of `D`.
A zeroed row does not change the residual
(`cappedRidgeResidual_removeNth_of_zero`), so the estimate closes by induction on the number of
rows.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open ProductVariance GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse

/-! ## Zero rows -/

/-- The normal operator term `𝓛*𝓛` ignores a zero row. -/
theorem t1_liftMap_constraintMap_removeNth {d m : ℕ} (v : Fin (m + 1) → Fin d → ℝ)
    (i : Fin (m + 1)) (hzero : v i = 0) (X : Mat d) :
    liftMap v (constraintMap v X) =
      liftMap (Fin.removeNth i v) (constraintMap (Fin.removeNth i v) X) := by
  rw [liftMap_apply, liftMap_apply, Fin.sum_univ_succAbove _ i, hzero, zero_vecMulVec,
    smul_zero, zero_add]
  rfl

/-- A zero row does not change the capped ridge residual. -/
theorem cappedRidgeResidual_removeNth_of_zero {d m : ℕ} (v : Fin (m + 1) → Fin d → ℝ)
    (i : Fin (m + 1)) (hzero : v i = 0) {lam : ℝ} (hlam : 0 < lam) :
    cappedRidgeResidual v lam = cappedRidgeResidual (Fin.removeNth i v) lam := by
  have hres : ridgeResidual v lam = ridgeResidual (Fin.removeNth i v) lam := by
    rw [← ridgeMap_one v lam]
    symm
    apply ridgeMap_unique v hlam
    rw [ridgeNormal_apply, t1_liftMap_constraintMap_removeNth v i hzero, ← ridgeNormal_apply,
      ← ridgeMap_one]
    exact ridgeMap_normal _ hlam _
  simp only [cappedRidgeResidual, ridgeTrace, hres]

/-! ## Deterministic trace inequalities -/

/-! ## Deterministic trace inequalities -/

/-- Ratio monotonicity of a nonnegative log-convex sequence, in multiplicative form:
`a_(i+1) a_j ≤ a_i a_(j+1)` for `i ≤ j < n`. -/
private theorem t2_ratio_mono {n : ℕ} (a : ℕ → ℝ) (h0 : ∀ k, 0 ≤ a k)
    (hconv : ∀ k, 0 < k → k < n → a k ^ 2 ≤ a (k - 1) * a (k + 1)) {i j : ℕ} (hij : i ≤ j) :
    j + 1 ≤ n → a (i + 1) * a j ≤ a i * a (j + 1) := by
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_of_eq (mul_comm _ _)
  | succ j hij ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hconv (j + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h2
    rcases (h0 (j + 1)).eq_or_lt with hz | hpos
    · rw [← hz, mul_zero]
      exact mul_nonneg (h0 _) (h0 _)
    · have e1 : a (i + 1) * a (j + 1) ^ 2 ≤ a (i + 1) * (a j * a (j + 1 + 1)) :=
        mul_le_mul_of_nonneg_left h2 (h0 _)
      have e2 : a (i + 1) * a j * a (j + 1 + 1) ≤ a i * a (j + 1) * a (j + 1 + 1) :=
        mul_le_mul_of_nonneg_right h1 (h0 _)
      have key : a (j + 1) * (a (i + 1) * a (j + 1)) ≤ a (j + 1) * (a i * a (j + 1 + 1)) :=
        calc a (j + 1) * (a (i + 1) * a (j + 1)) = a (i + 1) * a (j + 1) ^ 2 := by ring
          _ ≤ a (i + 1) * (a j * a (j + 1 + 1)) := e1
          _ = a (i + 1) * a j * a (j + 1 + 1) := by ring
          _ ≤ a i * a (j + 1) * a (j + 1 + 1) := e2
          _ = a (j + 1) * (a i * a (j + 1 + 1)) := by ring
      exact le_of_mul_le_mul_left key hpos

/-- The final combination in the chord inequality: from `x^(r+1) ≤ y^r z` and
`y^(j+1) ≤ w x^j` follows `x^(j+1+r) ≤ w^r z^(j+1)`. -/
private theorem t2_chord_combine {x y z w : ℝ} {j r : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hr : 0 < r)
    (hR : x ^ (r + 1) ≤ y ^ r * z) (hL : y ^ (j + 1) ≤ w * x ^ j) :
    x ^ (j + 1 + r) ≤ w ^ r * z ^ (j + 1) := by
  have e1 : x ^ ((r + 1) * (j + 1)) ≤ y ^ (r * (j + 1)) * z ^ (j + 1) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg hx _) hR _
  have e2 : y ^ (r * (j + 1)) ≤ w ^ r * x ^ (j * r) := by
    rw [show r * (j + 1) = (j + 1) * r by ring, pow_mul y (j + 1) r, pow_mul x j r, ← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg hy _) hL _
  have e3 : x ^ (j * r) * x ^ (j + 1 + r) ≤ x ^ (j * r) * (w ^ r * z ^ (j + 1)) :=
    calc x ^ (j * r) * x ^ (j + 1 + r) = x ^ ((r + 1) * (j + 1)) := by
          rw [← pow_add]; congr 1; ring
      _ ≤ y ^ (r * (j + 1)) * z ^ (j + 1) := e1
      _ ≤ (w ^ r * x ^ (j * r)) * z ^ (j + 1) := mul_le_mul_of_nonneg_right e2 (pow_nonneg hz _)
      _ = x ^ (j * r) * (w ^ r * z ^ (j + 1)) := by ring
  rcases hx.eq_or_lt with hx0 | hxpos
  · rw [← hx0, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg hw _) (pow_nonneg hz _)
  · exact le_of_mul_le_mul_left e3 (pow_pos hxpos _)

/-- A nonnegative log-convex sequence lies below its chord: `a_k^n ≤ a_0^(n-k) a_n^k`. -/
theorem pow_le_of_logConvex {n : ℕ} (a : ℕ → ℝ) (h0 : ∀ k, 0 ≤ a k)
    (hconv : ∀ k, 0 < k → k < n → a k ^ 2 ≤ a (k - 1) * a (k + 1)) {k : ℕ} (hk : k ≤ n) :
    a k ^ n ≤ a 0 ^ (n - k) * a n ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  rcases hk.lt_or_eq with hkn | rfl
  swap
  · simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = j + 1 + r := ⟨n - (j + 1), by omega⟩
  have hR : ∀ i, j + 1 + i ≤ j + 1 + r → a (j + 1) ^ (i + 1) ≤ a j ^ i * a (j + 1 + i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := t2_ratio_mono a h0 hconv (show j ≤ j + 1 + i by omega) (by omega)
      calc a (j + 1) ^ (i + 1 + 1) = a (j + 1) * a (j + 1) ^ (i + 1) := by ring
        _ ≤ a (j + 1) * (a j ^ i * a (j + 1 + i)) := mul_le_mul_of_nonneg_left h1 (h0 _)
        _ = a j ^ i * (a (j + 1) * a (j + 1 + i)) := by ring
        _ ≤ a j ^ i * (a j * a (j + 1 + i + 1)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (h0 _) _)
        _ = a j ^ (i + 1) * a (j + 1 + (i + 1)) := by
          rw [show j + 1 + (i + 1) = j + 1 + i + 1 by omega]; ring
  have hL : ∀ i t, t + i = j → a j ^ (i + 1) ≤ a t * a (j + 1) ^ i := by
    intro i
    induction i with
    | zero =>
      intro t ht
      rw [add_zero] at ht
      subst ht
      simp
    | succ i ih =>
      intro t ht
      have h1 := ih (t + 1) (by omega)
      have h2 := t2_ratio_mono a h0 hconv (show t ≤ j by omega) (by omega)
      calc a j ^ (i + 1 + 1) = a j * a j ^ (i + 1) := by ring
        _ ≤ a j * (a (t + 1) * a (j + 1) ^ i) := mul_le_mul_of_nonneg_left h1 (h0 _)
        _ = (a (t + 1) * a j) * a (j + 1) ^ i := by ring
        _ ≤ (a t * a (j + 1)) * a (j + 1) ^ i :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (h0 _) _)
        _ = a t * a (j + 1) ^ (i + 1) := by ring
  rw [show j + 1 + r - (j + 1) = r by omega]
  exact t2_chord_combine (h0 _) (h0 _) (h0 _) (h0 _) (by omega) (hR r le_rfl)
    (hL j 0 (by omega))

/-- `⟨G^p D G^q, G^p' D G^q'⟩ = Tr(G^(p+p') D G^(q+q') D)` for symmetric `G`, `D`. -/
private theorem t2_frobInner_sandwich {d : ℕ} {G D : Mat d} (hG : G.IsSymm) (hD : D.IsSymm)
    (p q p' q' : ℕ) :
    frobInner (G ^ p * D * G ^ q) (G ^ p' * D * G ^ q') =
      (G ^ (p + p') * D * G ^ (q + q') * D).trace := by
  have hGt : ∀ k : ℕ, (G ^ k)ᵀ = G ^ k := fun k => by rw [Matrix.transpose_pow, hG.eq]
  calc frobInner (G ^ p * D * G ^ q) (G ^ p' * D * G ^ q')
      = (G ^ q * (D * G ^ p * G ^ p' * D * G ^ q')).trace := by
        rw [frobInner, Matrix.transpose_mul, Matrix.transpose_mul, hGt, hGt, hD.eq]
        simp only [Matrix.mul_assoc]
    _ = (D * G ^ p * G ^ p' * D * G ^ q' * G ^ q).trace := Matrix.trace_mul_comm _ _
    _ = (D * (G ^ (p + p') * D * G ^ (q + q'))).trace := by
        rw [pow_add G p p', add_comm q q', pow_add G q' q]
        simp only [Matrix.mul_assoc]
    _ = (G ^ (p + p') * D * G ^ (q + q') * D).trace := Matrix.trace_mul_comm _ _

/-- Moving powers of `G` across `D` does not increase the trace: for `a ≤ m`,
`Tr(G^(2(m-a)) D G^(2a) D) ≤ Tr(G^(2m) D²)`. -/
theorem trace_sandwich_le {d : ℕ} {G D : Mat d} (hG : G.IsSymm) (hD : D.IsSymm) {a m : ℕ}
    (ha : a ≤ m) :
    (G ^ (2 * (m - a)) * D * G ^ (2 * a) * D).trace ≤ (G ^ (2 * m) * D ^ 2).trace := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, ∀ t, φ t = (G ^ (2 * (m - t)) * D * G ^ (2 * t) * D).trace :=
    ⟨_, fun t => rfl⟩
  have hφX : ∀ t, φ t = frobInner (G ^ (m - t) * D * G ^ t) (G ^ (m - t) * D * G ^ t) := by
    intro t
    rw [hφ, t2_frobInner_sandwich hG hD, show m - t + (m - t) = 2 * (m - t) by omega,
      show t + t = 2 * t by omega]
  have h0 : ∀ t, 0 ≤ φ t := fun t => by rw [hφX]; exact frobInner_self_nonneg _
  have hconv : ∀ t, 0 < t → t < m → φ t ^ 2 ≤ φ (t - 1) * φ (t + 1) := by
    intro t ht htm
    have e : φ t = frobInner (G ^ (m - (t - 1)) * D * G ^ (t - 1))
        (G ^ (m - (t + 1)) * D * G ^ (t + 1)) := by
      rw [hφ, t2_frobInner_sandwich hG hD, show m - (t - 1) + (m - (t + 1)) = 2 * (m - t) by omega,
        show t - 1 + (t + 1) = 2 * t by omega]
    rw [e, hφX (t - 1), hφX (t + 1)]
    exact frobInner_sq_le_self_mul_self _ _
  have hm : φ m = φ 0 := by
    rw [hφ, hφ]
    simp only [Nat.sub_self, Nat.sub_zero, mul_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have key := pow_le_of_logConvex φ h0 hconv ha
  rw [hm, ← pow_add, Nat.sub_add_cancel ha] at key
  have hle : φ a ≤ φ 0 := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · obtain rfl : a = 0 := by omega
      exact le_rfl
    · exact le_of_pow_le_pow_left₀ (by omega) (h0 0) key
  have h00 : φ 0 = (G ^ (2 * m) * D ^ 2).trace := by
    rw [hφ]
    simp only [Nat.sub_zero, mul_zero, pow_zero, Matrix.mul_one, sq, Matrix.mul_assoc]
  calc (G ^ (2 * (m - a)) * D * G ^ (2 * a) * D).trace = φ a := (hφ a).symm
    _ ≤ φ 0 := hle
    _ = _ := h00

/-! ### Helpers for `frob_pow_add_sub_pow_le` -/

theorem t3_frob_add_le_two {d : ℕ} (A B : Mat d) :
    frobInner (A + B) (A + B) ≤ 2 * frobInner A A + 2 * frobInner B B := by
  simp only [frobInner_eq_sum, Matrix.add_apply]
  calc
    _ ≤ ∑ i, ∑ j, (2 * (A i j * A i j) + 2 * (B i j * B i j)) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
        nlinarith [sq_nonneg (A i j - B i j)]))
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem t3_frob_mul_le {d : ℕ} (X Y : Mat d) :
    frobInner (X * Y) (X * Y) ≤ frobInner X X * frobInner Y Y := by
  rw [frob_eq_sum_column_energy (X * Y), frob_eq_sum_column_energy Y, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← Matrix.mulVec_mulVec]
  exact matrix_mulVec_energy_le_frob X _

private theorem t3_frob_opNorm_mul_le {d : ℕ} (G X : Mat d) :
    frobInner (G * X) (G * X) ≤ ‖G‖ ^ 2 * frobInner X X := by
  rw [frob_eq_sum_column_energy (G * X), frob_eq_sum_column_energy X, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← Matrix.mulVec_mulVec]
  exact dotProduct_mulVec_self_le_l2_opNorm G _

private theorem t3_frob_transpose {d : ℕ} (X : Mat d) :
    frobInner Xᵀ Xᵀ = frobInner X X := by
  simp only [frobInner, Matrix.transpose_transpose]
  exact Matrix.trace_mul_comm _ _

private theorem t3_frob_mul_opNorm_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) (X : Mat d) :
    frobInner (X * G) (X * G) ≤ frobInner X X * ‖G‖ ^ 2 := by
  calc frobInner (X * G) (X * G) = frobInner (G * Xᵀ) (G * Xᵀ) := by
        rw [← t3_frob_transpose (X * G), Matrix.transpose_mul, hG.eq]
    _ ≤ ‖G‖ ^ 2 * frobInner Xᵀ Xᵀ := t3_frob_opNorm_mul_le G Xᵀ
    _ = frobInner X X * ‖G‖ ^ 2 := by rw [t3_frob_transpose, mul_comm]

private theorem t3_sqrt_frob_add_le {d : ℕ} (X Y : Mat d) :
    Real.sqrt (frobInner (X + Y) (X + Y)) ≤
      Real.sqrt (frobInner X X) + Real.sqrt (frobInner Y Y) := by
  have hX := frobInner_self_nonneg X
  have hY := frobInner_self_nonneg Y
  have hcs : frobInner X Y ≤ Real.sqrt (frobInner X X) * Real.sqrt (frobInner Y Y) := by
    rw [← Real.sqrt_mul hX]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (frobInner_sq_le_self_mul_self X Y))
  have hexp : frobInner (X + Y) (X + Y) =
      frobInner X X + 2 * frobInner X Y + frobInner Y Y := by
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_comm Y X]
    ring
  rw [Real.sqrt_le_left (by positivity), hexp, add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
  linarith

private theorem t3_sqrt_frob_opNorm_mul_le {d : ℕ} (G X : Mat d) :
    Real.sqrt (frobInner (G * X) (G * X)) ≤ ‖G‖ * Real.sqrt (frobInner X X) := by
  calc Real.sqrt (frobInner (G * X) (G * X)) ≤ Real.sqrt (‖G‖ ^ 2 * frobInner X X) :=
        Real.sqrt_le_sqrt (t3_frob_opNorm_mul_le G X)
    _ = ‖G‖ * Real.sqrt (frobInner X X) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem t3_sqrt_frob_mul_le {d : ℕ} (X Y : Mat d) :
    Real.sqrt (frobInner (X * Y) (X * Y)) ≤
      Real.sqrt (frobInner X X) * Real.sqrt (frobInner Y Y) := by
  rw [← Real.sqrt_mul (frobInner_self_nonneg X)]
  exact Real.sqrt_le_sqrt (t3_frob_mul_le X Y)

private theorem t3_sqrt_frob_mul_opNorm_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) (X : Mat d) :
    Real.sqrt (frobInner (X * G) (X * G)) ≤ Real.sqrt (frobInner X X) * ‖G‖ := by
  calc Real.sqrt (frobInner (X * G) (X * G)) ≤ Real.sqrt (frobInner X X * ‖G‖ ^ 2) :=
        Real.sqrt_le_sqrt (t3_frob_mul_opNorm_le hG X)
    _ = Real.sqrt (frobInner X X) * ‖G‖ := by
        rw [Real.sqrt_mul (frobInner_self_nonneg X), Real.sqrt_sq (norm_nonneg _)]

/-- `(x + y)^(k+1) - x^(k+1) - (k+1) x^k y` is the part of the binomial expansion with at least two
factors `y`. -/
private theorem t3_binomial_tail (x y : ℝ) (k : ℕ) :
    (x + y) ^ (k + 1) - x ^ (k + 1) - ((k : ℝ) + 1) * x ^ k * y =
      ∑ j ∈ Finset.Icc 2 (k + 1), y ^ j * x ^ (k + 1 - j) * ((k + 1).choose j : ℝ) := by
  rw [add_comm x y, add_pow, ← Finset.sum_range_add_sum_Ico _ (show 2 ≤ k + 1 + 1 by omega),
    Finset.Ico_add_one_right_eq_Icc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_add,
    one_mul, mul_one, zero_add]
  ring

/-- The Frobenius norm of `G^t D G^s` is a sandwiched trace. -/
private theorem t3_frob_sandwich {d : ℕ} {G D : Mat d} (hG : G.IsSymm) (hD : D.IsSymm)
    (t s : ℕ) :
    frobInner (G ^ t * D * G ^ s) (G ^ t * D * G ^ s) =
      (G ^ (2 * s) * D * G ^ (2 * t) * D).trace := by
  have h1 : (G ^ t * D * G ^ s)ᵀ * (G ^ t * D * G ^ s) =
      G ^ s * (D * G ^ (2 * t) * D * G ^ s) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_pow, hG.eq, hD.eq, two_mul, pow_add,
      mul_assoc]
  have h2 : G ^ (2 * s) * D * G ^ (2 * t) * D = G ^ (2 * s) * (D * G ^ (2 * t) * D) := by
    simp only [mul_assoc]
  rw [frobInner, h1, h2, Matrix.trace_mul_comm (G ^ s), Matrix.trace_mul_comm (G ^ (2 * s)),
    two_mul s, pow_add]
  simp only [mul_assoc]

/-- The power difference splits into its one-delta part, controlled by `Tr(G^(2(n-1)) D²)`, and
the terms with at least two deltas. -/
theorem frob_pow_add_sub_pow_le {d : ℕ} {G D : Mat d} (hG : G.IsSymm) (hD : D.IsSymm) {n : ℕ}
    (hn : 1 ≤ n) :
    frobInner ((G + D) ^ n - G ^ n) ((G + D) ^ n - G ^ n) ≤
      2 * (n : ℝ) ^ 2 * (G ^ (2 * (n - 1)) * D ^ 2).trace +
        2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j := by
  -- `f` is the Frobenius norm
  obtain ⟨f, hf⟩ : ∃ f : Mat d → ℝ, ∀ X, f X = Real.sqrt (frobInner X X) :=
    ⟨_, fun _ => rfl⟩
  have hf0 : ∀ X, 0 ≤ f X := fun X => by rw [hf]; exact Real.sqrt_nonneg _
  have hfsq : ∀ X, f X ^ 2 = frobInner X X := fun X => by
    rw [hf]; exact Real.sq_sqrt (frobInner_self_nonneg X)
  have hfadd : ∀ X Y, f (X + Y) ≤ f X + f Y := fun X Y => by
    simp only [hf]; exact t3_sqrt_frob_add_le X Y
  have hfGl : ∀ X, f (G * X) ≤ ‖G‖ * f X := fun X => by
    simp only [hf]; exact t3_sqrt_frob_opNorm_mul_le G X
  have hfmul : ∀ X Y, f (X * Y) ≤ f X * f Y := fun X Y => by
    simp only [hf]; exact t3_sqrt_frob_mul_le X Y
  have hfGr : ∀ X, f (X * G) ≤ f X * ‖G‖ := fun X => by
    simp only [hf]; exact t3_sqrt_frob_mul_opNorm_le hG X
  have hfzero : f 0 = 0 := by rw [hf, frobInner_zero_left, Real.sqrt_zero]
  -- the power difference `P`, its one-delta part `L`, and their recurrences
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Mat d, ∀ k, P k = (G + D) ^ k - G ^ k := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → Mat d, ∀ k,
      L k = ∑ t ∈ Finset.range k, G ^ t * D * G ^ (k - 1 - t) := ⟨_, fun _ => rfl⟩
  have hPrec : ∀ k, P (k + 1) = G * P k + D * P k + D * G ^ k := by
    intro k
    rw [hP, hP, pow_succ', pow_succ', add_mul, mul_sub, mul_sub]
    abel
  have hLrec : ∀ k, L (k + 1) = G * L k + D * G ^ k := by
    intro k
    rw [hL, hL, Finset.sum_range_succ', Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [show k + 1 - 1 - (t + 1) = k - 1 - t by omega, pow_succ']
      simp only [mul_assoc]
    · simp
  have hRrec : ∀ k, P (k + 1) - L (k + 1) = G * (P k - L k) + D * P k := by
    intro k
    rw [hPrec, hLrec, mul_sub]
    abel
  -- norm bounds along the recurrences
  have hDG : ∀ k : ℕ, f (D * G ^ k) ≤ f D * ‖G‖ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc f (D * G ^ (k + 1)) = f (D * G ^ k * G) := by rw [pow_succ, mul_assoc]
        _ ≤ f (D * G ^ k) * ‖G‖ := hfGr _
        _ ≤ (f D * ‖G‖ ^ k) * ‖G‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg _)
        _ = f D * ‖G‖ ^ (k + 1) := by rw [pow_succ]; ring
  have hPb : ∀ k : ℕ, f (P k) ≤ (‖G‖ + f D) ^ k - ‖G‖ ^ k := by
    intro k
    induction k with
    | zero => rw [hP]; simp [hfzero]
    | succ k ih =>
      rw [hPrec]
      have h1 := hfadd (G * P k + D * P k) (D * G ^ k)
      have h2 := hfadd (G * P k) (D * P k)
      have h3 := hfGl (P k)
      have h4 := hfmul D (P k)
      have h5 := hDG k
      have h6 := mul_le_mul_of_nonneg_left ih (norm_nonneg G)
      have h7 := mul_le_mul_of_nonneg_left ih (hf0 D)
      have e : (‖G‖ + f D) ^ (k + 1) - ‖G‖ ^ (k + 1) =
          ‖G‖ * ((‖G‖ + f D) ^ k - ‖G‖ ^ k) + f D * ((‖G‖ + f D) ^ k - ‖G‖ ^ k) +
            f D * ‖G‖ ^ k := by ring
      rw [e]
      linarith
  have hRb : ∀ k : ℕ, f (P (k + 1) - L (k + 1)) ≤
      (‖G‖ + f D) ^ (k + 1) - ‖G‖ ^ (k + 1) - ((k : ℝ) + 1) * ‖G‖ ^ k * f D := by
    intro k
    induction k with
    | zero =>
      have h0 : P (0 + 1) - L (0 + 1) = 0 := by
        rw [hP, hL]; simp
      rw [h0, hfzero]
      simp
    | succ k ih =>
      rw [hRrec]
      have h1 := hfadd (G * (P (k + 1) - L (k + 1))) (D * P (k + 1))
      have h2 := hfGl (P (k + 1) - L (k + 1))
      have h3 := hfmul D (P (k + 1))
      have h4 := mul_le_mul_of_nonneg_left ih (norm_nonneg G)
      have h5 := mul_le_mul_of_nonneg_left (hPb (k + 1)) (hf0 D)
      have e : (‖G‖ + f D) ^ (k + 1 + 1) - ‖G‖ ^ (k + 1 + 1) -
          (((k + 1 : ℕ) : ℝ) + 1) * ‖G‖ ^ (k + 1) * f D =
          ‖G‖ * ((‖G‖ + f D) ^ (k + 1) - ‖G‖ ^ (k + 1) - ((k : ℝ) + 1) * ‖G‖ ^ k * f D) +
            f D * ((‖G‖ + f D) ^ (k + 1) - ‖G‖ ^ (k + 1)) := by push_cast; ring
      rw [e]
      linarith
  -- the one-delta part
  have hLF : frobInner (L n) (L n) ≤ (n : ℝ) ^ 2 * (G ^ (2 * (n - 1)) * D ^ 2).trace := by
    have hterm : ∀ t ∈ Finset.range n,
        frobInner (G ^ t * D * G ^ (n - 1 - t)) (G ^ t * D * G ^ (n - 1 - t)) ≤
          (G ^ (2 * (n - 1)) * D ^ 2).trace := by
      intro t ht
      rw [t3_frob_sandwich hG hD]
      exact trace_sandwich_le hG hD (by rw [Finset.mem_range] at ht; omega)
    have hT0 : 0 ≤ (G ^ (2 * (n - 1)) * D ^ 2).trace :=
      (frobInner_self_nonneg _).trans (hterm 0 (Finset.mem_range.mpr (by omega)))
    have hsub : f (L n) ≤ ∑ t ∈ Finset.range n, f (G ^ t * D * G ^ (n - 1 - t)) := by
      rw [hL]
      exact Finset.le_sum_of_subadditive f hfzero.le hfadd _ _
    have hsum : ∑ t ∈ Finset.range n, f (G ^ t * D * G ^ (n - 1 - t)) ≤
        (n : ℝ) * Real.sqrt ((G ^ (2 * (n - 1)) * D ^ 2).trace) := by
      calc _ ≤ ∑ t ∈ Finset.range n, Real.sqrt ((G ^ (2 * (n - 1)) * D ^ 2).trace) :=
            Finset.sum_le_sum (fun t ht => by rw [hf]; exact Real.sqrt_le_sqrt (hterm t ht))
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hfsq (L n)]
    calc f (L n) ^ 2 ≤ ((n : ℝ) * Real.sqrt ((G ^ (2 * (n - 1)) * D ^ 2).trace)) ^ 2 :=
          pow_le_pow_left₀ (hf0 _) (hsub.trans hsum) 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hT0]
  -- the terms with at least two deltas
  have hRF : frobInner (P n - L n) (P n - L n) ≤
      (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j := by
    have h1 : f (P n - L n) ≤
        ∑ j ∈ Finset.Icc 2 n, f D ^ j * ‖G‖ ^ (n - j) * (n.choose j : ℝ) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [← t3_binomial_tail]
      exact hRb k
    have hterm : ∀ j : ℕ, (f D ^ j * ‖G‖ ^ (n - j) * (n.choose j : ℝ)) ^ 2 ≤
        4 ^ n * (‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j) := by
      intro j
      have hc : (n.choose j : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n j
      have hc2 : (n.choose j : ℝ) ^ 2 ≤ 4 ^ n := by
        calc (n.choose j : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
          _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have e : (f D ^ j * ‖G‖ ^ (n - j) * (n.choose j : ℝ)) ^ 2 =
          (n.choose j : ℝ) ^ 2 * (‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j) := by
        rw [← hfsq D]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hc2
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (frobInner_self_nonneg D) _))
    have hS0 : 0 ≤ ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j :=
      Finset.sum_nonneg (fun j _ =>
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (frobInner_self_nonneg D) _))
    have hsq : ∑ j ∈ Finset.Icc 2 n, (f D ^ j * ‖G‖ ^ (n - j) * (n.choose j : ℝ)) ^ 2 ≤
        4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => hterm j)
    have hcard : ((Finset.Icc 2 n).card : ℝ) ≤ n := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : n + 1 - 2 ≤ n)
    rw [← hfsq (P n - L n)]
    calc f (P n - L n) ^ 2 ≤
          (∑ j ∈ Finset.Icc 2 n, f D ^ j * ‖G‖ ^ (n - j) * (n.choose j : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (hf0 _) h1 2
      _ ≤ ((Finset.Icc 2 n).card : ℝ) *
          ∑ j ∈ Finset.Icc 2 n, (f D ^ j * ‖G‖ ^ (n - j) * (n.choose j : ℝ)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (n : ℝ) * (4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j) :=
          mul_le_mul hcard hsq (Finset.sum_nonneg (fun j _ => sq_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by ring
  -- combine
  have hsplit : (G + D) ^ n - G ^ n = L n + (P n - L n) := by
    rw [← hP]; abel
  rw [hsplit]
  have h := t3_frob_add_le_two (L n) (P n - L n)
  linarith

/-! ## One row -/

/-! ## One row -/

/-- Even Frobenius moments of the row delta: with `a = d·zᵀCz/(8192 + Tr C)` and `s = z ⬝ z`,
`‖D‖_F⁴ ≤ 12 (8192/(λd))⁴ (a⁸ + s⁸)`, and the Gaussian moments of `a` and `s` are bounded. -/
private theorem t4_frob_even_le_of_budget {d m : ℕ} (hd : 0 < d) (v0 : Fin m → Fin d → ℝ)
    (i : Fin m) (hzero : v0 i = 0) {lam : ℝ} (hlam : 0 < lam) {q : ℕ} (B : ℝ) (hB : 0 < B)
    (hnum : 0 < q → (12 * ((8192 : ℝ) / B) ^ 4) ^ q * 2 ^ (q - 1) *
      (4 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q)) ≤ 1) :
    ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ (2 * q)
        ∂gaussianPoint d ≤ (B / (lam * d)) ^ (2 * (2 * q)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simp
  let C := ridgeResidual v0 lam
  let t : (Fin d → ℝ) → ℝ := fun z => (z ⬝ᵥ (C *ᵥ z)) / (8192 + C.trace)
  let s : (Fin d → ℝ) → ℝ := fun z => z ⬝ᵥ z
  let F : (Fin d → ℝ) → ℝ := fun z =>
    frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z)
  let K : ℝ := 8192 / lam
  let x : ℝ := B / (lam * d)
  let W : ℝ := 8192 / B * x
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hx : 0 < x := div_pos hB (mul_pos hlam hdpos)
  have hCs : C.IsSymm := ridgeResidual_isSymm v0 lam
  have ht : 0 ≤ C.trace := ridgeTrace_nonneg v0 hlam
  have he : frobInner C C ≤ C.trace := ridgeResidual_frob_le_trace v0 hlam
  have hWd : W * d = K := by
    simp only [W, x, K]
    field_simp
  have hpoint (z : Fin d → ℝ) :
      F z ^ 2 ≤ 12 * W ^ 4 * (((d : ℝ) * t z) ^ 8 + s z ^ 8) := by
    have h : F z ^ 2 ≤ 8 * K ^ 4 * (t z ^ 4 * s z ^ 4 + t z ^ 8 * (d : ℝ) ^ 2) :=
      ridgeRowDelta_frob_fourth_domination v0 i hzero hlam z
    have hKt : K * t z = W * ((d : ℝ) * t z) := by rw [← hWd]; ring
    have hdd : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hdR (by norm_num)
    have hab : ((d : ℝ) * t z) ^ 4 * s z ^ 4 ≤ (((d : ℝ) * t z) ^ 8 + s z ^ 8) / 2 := by
      nlinarith [sq_nonneg (((d : ℝ) * t z) ^ 4 - s z ^ 4)]
    have hs8 : 0 ≤ W ^ 4 * s z ^ 8 := by positivity
    calc F z ^ 2 ≤ 8 * K ^ 4 * (t z ^ 4 * s z ^ 4 + t z ^ 8 * (d : ℝ) ^ 2) := h
      _ = 8 * (K * t z) ^ 4 * (s z ^ 4 + t z ^ 4 * (d : ℝ) ^ 2) := by ring
      _ = 8 * W ^ 4 * ((d : ℝ) * t z) ^ 4 * (s z ^ 4 + t z ^ 4 * (d : ℝ) ^ 2) := by
        rw [hKt]; ring
      _ ≤ 8 * W ^ 4 * ((d : ℝ) * t z) ^ 4 * (s z ^ 4 + t z ^ 4 * (d : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hdd (by positivity))) (by positivity)
      _ = 8 * W ^ 4 * (((d : ℝ) * t z) ^ 4 * s z ^ 4 + ((d : ℝ) * t z) ^ 8) := by ring
      _ ≤ 8 * W ^ 4 * ((((d : ℝ) * t z) ^ 8 + s z ^ 8) / 2 + ((d : ℝ) * t z) ^ 8) :=
        mul_le_mul_of_nonneg_left (add_le_add hab le_rfl) (by positivity)
      _ ≤ 12 * W ^ 4 * (((d : ℝ) * t z) ^ 8 + s z ^ 8) := by nlinarith [hs8]
  have hpoint2 (z : Fin d → ℝ) : F z ^ (2 * q) ≤
      (12 * W ^ 4) ^ q * 2 ^ (q - 1) * (((d : ℝ) * t z) ^ (8 * q) + s z ^ (8 * q)) := by
    have hA : 0 ≤ ((d : ℝ) * t z) ^ 8 := by positivity
    have hB : 0 ≤ s z ^ 8 := by positivity
    calc F z ^ (2 * q) = (F z ^ 2) ^ q := pow_mul _ _ _
      _ ≤ (12 * W ^ 4 * (((d : ℝ) * t z) ^ 8 + s z ^ 8)) ^ q :=
        pow_le_pow_left₀ (sq_nonneg _) (hpoint z) q
      _ = (12 * W ^ 4) ^ q * (((d : ℝ) * t z) ^ 8 + s z ^ 8) ^ q := mul_pow _ _ _
      _ ≤ (12 * W ^ 4) ^ q * (2 ^ (q - 1) * ((((d : ℝ) * t z) ^ 8) ^ q + (s z ^ 8) ^ q)) :=
        mul_le_mul_of_nonneg_left (add_pow_le hA hB q) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_mul]; ring
  have hTi : Integrable (fun z => ((d : ℝ) * t z) ^ (8 * q)) (gaussianPoint d) := by
    simp_rw [mul_pow]
    exact (GaussianRidgeMoments.integrable_normalized_gaussianPoint_quadratic_pow
      C 8192 (8 * q)).const_mul _
  have hSi : Integrable (fun z => s z ^ (8 * q)) (gaussianPoint d) :=
    GaussianRidgeMoments.integrable_gaussianPoint_squaredNorm_pow (8 * q)
  have hTb : ∫ z, ((d : ℝ) * t z) ^ (8 * q) ∂gaussianPoint d ≤
      2 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q) := by
    have h := GaussianRidgeMoments.normalized_gaussianPoint_quadratic_pow_even_le C hCs ht he
      (by norm_num : (1 : ℝ) ≤ 8192) (4 * q)
    rw [show 2 * (4 * q) = 8 * q by ring] at h
    simp_rw [mul_pow]
    rw [integral_const_mul]
    calc (d : ℝ) ^ (8 * q) * ∫ z, t z ^ (8 * q) ∂gaussianPoint d
        ≤ (d : ℝ) ^ (8 * q) * (2 * ((8 * ((4 * q : ℕ) : ℝ) + 2) / d) ^ (8 * q)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * ((d : ℝ) * ((8 * ((4 * q : ℕ) : ℝ) + 2) / d)) ^ (8 * q) := by
          rw [mul_pow]; ring
      _ = _ := by rw [mul_div_cancel₀ _ hd0]
  have hSb : ∫ z, s z ^ (8 * q) ∂gaussianPoint d ≤
      2 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q) := by
    have h := GaussianRidgeMoments.integral_gaussianPoint_squaredNorm_even_le hd (4 * q)
    rwa [show 2 * (4 * q) = 8 * q by ring] at h
  have hint : Integrable (fun z => (12 * W ^ 4) ^ q * 2 ^ (q - 1) *
      (((d : ℝ) * t z) ^ (8 * q) + s z ^ (8 * q))) (gaussianPoint d) :=
    (hTi.add hSi).const_mul _
  have hi := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => pow_nonneg (frobInner_self_nonneg
      (ridgeRowDelta v0 i lam z)) (2 * q))) hint (Filter.Eventually.of_forall hpoint2)
  rw [integral_const_mul, integral_add hTi hSi] at hi
  have hnum := hnum hq0
  calc ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ (2 * q)
        ∂gaussianPoint d
      ≤ (12 * W ^ 4) ^ q * 2 ^ (q - 1) * ((∫ z, ((d : ℝ) * t z) ^ (8 * q) ∂gaussianPoint d) +
          ∫ z, s z ^ (8 * q) ∂gaussianPoint d) := hi
    _ ≤ (12 * W ^ 4) ^ q * 2 ^ (q - 1) * (2 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q) +
          2 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q)) :=
        mul_le_mul_of_nonneg_left (add_le_add hTb hSb) (by positivity)
    _ = ((12 * ((8192 : ℝ) / B) ^ 4) ^ q * 2 ^ (q - 1) *
          (4 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q))) * x ^ (4 * q) := by
        have key : ∀ y : ℝ, (12 * (8192 / B * y) ^ 4) ^ q * 2 ^ (q - 1) *
            (2 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q) +
              2 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q)) =
            ((12 * ((8192 : ℝ) / B) ^ 4) ^ q * 2 ^ (q - 1) *
              (4 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q))) * y ^ (4 * q) := fun y => by ring
        exact key x
    _ ≤ 1 * x ^ (4 * q) := mul_le_mul_of_nonneg_right hnum (pow_pos hx _).le
    _ = x ^ (2 * (2 * q)) := by rw [one_mul, show 2 * (2 * q) = 4 * q by ring]

/-- Cauchy–Schwarz interpolates adjacent even Frobenius moments. -/
private theorem ridgeRowDelta_moment_of_even {d m : ℕ} (hd : 0 < d) (v0 : Fin m → Fin d → ℝ)
    (i : Fin m) {lam : ℝ} (hlam : 0 < lam) {j : ℕ} {B : ℝ} (hB : 0 < B)
    (heven : ∀ q, q ≤ (j+1)/2 →
      ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ (2*q)
          ∂gaussianPoint d ≤ (B / (lam*d))^(2*(2*q))) :
    ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ j ∂gaussianPoint d ≤
      (B / (lam * d)) ^ (2 * j) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · exact heven k (by omega)
  · let F : (Fin d → ℝ) → ℝ := fun z =>
      frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z)
    have hFm : Measurable F :=
      measurable_frob_self (ridgeRowDelta v0 i lam) (measurable_ridgeRowDelta_entry v0 i lam)
    have hF0 (z : Fin d → ℝ) : 0 ≤ F z := frobInner_self_nonneg _
    have hF1 (z : Fin d → ℝ) : F z ≤ 32768 := ridgeRowDelta_frob_le v0 i hlam z
    have hpowb (p : ℕ) (z : Fin d → ℝ) : |F z ^ p| ≤ (32768 : ℝ) ^ p := by
      rw [abs_of_nonneg (pow_nonneg (hF0 z) p)]
      exact pow_le_pow_left₀ (hF0 z) (hF1 z) p
    have h1 := heven k (by omega)
    have h2 := heven (k+1) (by omega)
    have hff : Integrable (fun z => (F z ^ k) ^ 2) (gaussianPoint d) :=
      integrable_bounded_sq (hFm.pow_const k) (hpowb k)
    have hgg : Integrable (fun z => (F z ^ (k + 1)) ^ 2) (gaussianPoint d) :=
      integrable_bounded_sq (hFm.pow_const (k + 1)) (hpowb (k + 1))
    have hfg : Integrable (fun z => F z ^ k * F z ^ (k + 1)) (gaussianPoint d) :=
      integrable_bounded ((hFm.pow_const k).mul (hFm.pow_const (k + 1)))
        (B := (32768 : ℝ) ^ k * 32768 ^ (k + 1)) (fun z => by
          rw [abs_mul]
          exact mul_le_mul (hpowb k z) (hpowb (k + 1) z) (abs_nonneg _) (by positivity))
    have hf : ∫ z, (F z ^ k) ^ 2 ∂gaussianPoint d ≤
        (B / (lam * d)) ^ (2 * (2 * k)) := by
      have e : (fun z => (F z ^ k) ^ 2) = fun z => F z ^ (2 * k) := by
        funext z; ring
      rw [e]; exact h1
    have hg : ∫ z, (F z ^ (k + 1)) ^ 2 ∂gaussianPoint d ≤
        (B / (lam * d)) ^ (2 * (2 * (k + 1))) := by
      have e : (fun z => (F z ^ (k + 1)) ^ 2) = fun z => F z ^ (2 * (k + 1)) := by
        funext z; ring
      rw [e]; exact h2
    have e : (fun z => F z ^ (2 * k + 1)) = fun z => F z ^ k * F z ^ (k + 1) := by
      funext z; ring
    show ∫ z, F z ^ (2 * k + 1) ∂gaussianPoint d ≤ _
    rw [e]
    exact GaussianRidgeMoments.integral_mul_le_of_square_bounds (fun z => F z ^ k)
      (fun z => F z ^ (k + 1)) hff hgg hfg hf hg (by positivity) (by positivity)
      (le_of_eq (by ring))

/-- All Frobenius row-delta moments up to any given fixed order share a dimension-free base. -/
theorem integral_ridgeRowDelta_frob_pow_le_all (n : ℕ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ {d m : ℕ}, 0 < d → ∀ (v0 : Fin m → Fin d → ℝ) (i : Fin m), v0 i = 0 →
      ∀ {lam : ℝ}, 0 < lam → ∀ j ≤ n,
      ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ j ∂gaussianPoint d ≤
        (B/(lam*d))^(2*j) := by
  let U : ℝ := 32*(n:ℝ)+2
  let B := 8192*4*U^2
  have hU : 1 ≤ U := by dsimp [U]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hU0 : 0 < U := by linarith
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [one_le_pow₀ hU (n := 2)]
  refine ⟨B,hB,?_⟩
  intro d m hd v0 i hz lam hlam j hj
  apply ridgeRowDelta_moment_of_even hd v0 i hlam (zero_lt_one.trans_le hB)
  intro q hq
  apply t4_frob_even_le_of_budget hd v0 i hz hlam B (zero_lt_one.trans_le hB)
  intro hqpos
  have hqn : (q:ℝ) ≤ n := by exact_mod_cast (show q ≤ n by omega)
  have hA : 0 ≤ 12*((8192:ℝ)/B)^4 := by positivity
  have h0 : (0:ℝ) ≤ 8*((4*q : ℕ):ℝ)+2 := by positivity
  have hle : 8*((4*q : ℕ):ℝ)+2 ≤ U := by dsimp [U]; push_cast; linarith
  have hscalar : 12*((8192:ℝ)/B)^4 * 2 * (4*U^8) ≤ 1 := by
    dsimp [B]; field_simp; nlinarith [pow_pos hU0 8]
  calc
    _ ≤ (12*((8192:ℝ)/B)^4)^q * (2:ℝ)^q * (4^q * U^(8*q)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_nonneg hA _)
      · exact mul_le_mul (le_self_pow₀ (by norm_num) hqpos.ne')
          (pow_le_pow_left₀ h0 hle _) (by positivity) (by positivity)
      · positivity
      · positivity
    _ = (12*((8192:ℝ)/B)^4 * 2 * (4*U^8))^q := by simp only [mul_pow, pow_mul]
    _ ≤ 1 := pow_le_one₀ (by positivity) hscalar

/-- One row's contribution to the variance of `Ŷⁿ`. -/
private theorem rowDelta_pow_diff_of_moments {d m : ℕ} (hd : 0 < d) (v0 : Fin m → Fin d → ℝ)
    (i : Fin m) (hzero : v0 i = 0) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n)
    (B : ℝ) (hmoment : ∀ j ∈ Finset.Icc 2 n,
        ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ j ∂gaussianPoint d ≤
          (B / (lam*d))^(2*j)) :
    ∫ z, frobInner (cappedRidgeResidual (Function.update v0 i z) lam ^ n -
        cappedRidgeResidual v0 lam ^ n) (cappedRidgeResidual (Function.update v0 i z) lam ^ n -
        cappedRidgeResidual v0 lam ^ n) ∂gaussianPoint d ≤
      2 * (n : ℝ) ^ 2 * ((10 : ℝ) ^ 16 / (lam ^ 2 * (d : ℝ) ^ 3)) *
          (cappedRidgeResidual v0 lam ^ (2 * (n - 1))).trace +
        2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n,
          ‖cappedRidgeResidual v0 lam‖ ^ (2 * (n - j)) * (B / (lam * d)) ^ (2 * j) := by
  let G := cappedRidgeResidual v0 lam
  let D := ridgeRowDelta v0 i lam
  let F : (Fin d → ℝ) → ℝ := fun z => frobInner (D z) (D z)
  let M := G ^ (2 * (n - 1))
  let τ : ℝ := (10 : ℝ) ^ 16 / (lam ^ 2 * (d : ℝ) ^ 3)
  have hGs : G.IsSymm := cappedRidgeResidual_isSymm v0 lam
  have hDs (z : Fin d → ℝ) : (D z).IsSymm := ridgeRowDelta_isSymm v0 i lam z
  have hDm (a b : Fin d) : Measurable (fun z => D z a b) :=
    measurable_ridgeRowDelta_entry v0 i lam a b
  have hGb (a b : Fin d) : |G a b| ≤ 128 := cappedRidgeResidual_entry_abs_le v0 hlam a b
  have hDb (z : Fin d → ℝ) (a b : Fin d) : |D z a b| ≤ 256 := by
    change |cappedRidgeResidual (Function.update v0 i z) lam a b -
      cappedRidgeResidual v0 lam a b| ≤ _
    exact (abs_sub _ _).trans ((add_le_add
      (cappedRidgeResidual_entry_abs_le _ hlam a b)
      (cappedRidgeResidual_entry_abs_le _ hlam a b)).trans_eq (by norm_num))
  have hupd (z : Fin d → ℝ) :
      cappedRidgeResidual (Function.update v0 i z) lam =
        cappedRidgeResidual v0 lam + ridgeRowDelta v0 i lam z := by
    unfold ridgeRowDelta
    abel
  -- the pointwise power-difference bound
  have hpt (z : Fin d → ℝ) :
      frobInner (cappedRidgeResidual (Function.update v0 i z) lam ^ n - G ^ n)
          (cappedRidgeResidual (Function.update v0 i z) lam ^ n - G ^ n) ≤
        2 * (n : ℝ) ^ 2 * (M * D z ^ 2).trace +
          2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * F z ^ j := by
    rw [hupd z]
    exact frob_pow_add_sub_pow_le hGs (hDs z) hn
  -- integrability of the dominating terms
  have hFm : Measurable F := measurable_frob_self D hDm
  have hFi (j : ℕ) : Integrable (fun z => F z ^ j) (gaussianPoint d) :=
    integrable_bounded (hFm.pow_const j) (B := (32768 : ℝ) ^ j) (fun z => by
      have hF0 : 0 ≤ F z := frobInner_self_nonneg _
      have hF1 : F z ≤ 32768 := ridgeRowDelta_frob_le v0 i hlam z
      rw [abs_of_nonneg (pow_nonneg hF0 j)]
      exact pow_le_pow_left₀ hF0 hF1 j)
  have hMb (a b : Fin d) : |M a b| ≤ ((d : ℝ) * 128 + 1) ^ (2 * (n - 1)) :=
    matrix_power_abs_le (by norm_num) hGb _ a b
  have hD2b (z : Fin d → ℝ) (a b : Fin d) : |(D z ^ 2) a b| ≤ ((d : ℝ) * 256 + 1) ^ 2 :=
    matrix_power_abs_le (by norm_num) (hDb z) 2 a b
  have htrm : Measurable (fun z => (M * D z ^ 2).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ (fun a _ => Finset.measurable_fun_sum _
      (fun b _ => (measurable_matrix_power_entries D hDm 2 b a).const_mul _))
  have htri : Integrable (fun z => (M * D z ^ 2).trace) (gaussianPoint d) :=
    integrable_bounded htrm (fun z => matrix_trace_abs_le
      (matrix_mul_abs_le hMb (hD2b z) (by positivity) (by positivity)))
  have hsumi : Integrable (fun z => ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * F z ^ j)
      (gaussianPoint d) :=
    integrable_finsetSum _ (fun j _ => (hFi j).const_mul (‖G‖ ^ (2 * (n - j))))
  have hint : Integrable (fun z => 2 * (n : ℝ) ^ 2 * (M * D z ^ 2).trace +
      2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * F z ^ j)
      (gaussianPoint d) :=
    (htri.const_mul _).add (hsumi.const_mul _)
  have hi := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => frobInner_self_nonneg
      (cappedRidgeResidual (Function.update v0 i z) lam ^ n - G ^ n))) hint
    (Filter.Eventually.of_forall hpt)
  rw [integral_add (htri.const_mul (2 * (n : ℝ) ^ 2)) (hsumi.const_mul (2 * (n : ℝ) * 4 ^ n)),
    integral_const_mul, integral_const_mul,
    integral_finsetSum (Finset.Icc 2 n) (fun j _ => (hFi j).const_mul (‖G‖ ^ (2 * (n - j))))]
    at hi
  simp only [integral_const_mul] at hi
  -- the one-delta part
  have hcross : ∫ z, (M * D z ^ 2).trace ∂gaussianPoint d ≤ τ * M.trace := by
    have h := integral_cross_trace_le_of_directional (μ := gaussianPoint d) (G ^ (n - 1)) D
      (hGs.pow (n - 1)) hDs hDm (((d : ℝ) * 128 + 1) ^ (n - 1)) 256 (by positivity)
      (by norm_num) (matrix_power_abs_le (by norm_num) hGb (n - 1)) hDb τ
      (integral_ridgeRowDelta_directional_le hd v0 i hzero hlam)
    have hM : (G ^ (n - 1)) ^ 2 = M := (pow_mul' G 2 (n - 1)).symm
    have hfr : frobInner (G ^ (n - 1)) (G ^ (n - 1)) = M.trace := by
      rw [frobInner, Matrix.transpose_pow, hGs.eq, ← pow_add, ← two_mul]
    rw [hM, hfr] at h
    exact h
  have hfirst : 2 * (n : ℝ) ^ 2 * ∫ z, (M * D z ^ 2).trace ∂gaussianPoint d ≤
      2 * (n : ℝ) ^ 2 * τ * M.trace := by
    calc 2 * (n : ℝ) ^ 2 * ∫ z, (M * D z ^ 2).trace ∂gaussianPoint d
        ≤ 2 * (n : ℝ) ^ 2 * (τ * M.trace) := mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = 2 * (n : ℝ) ^ 2 * τ * M.trace := by ring
  -- the parts with at least two deltas
  have hmom (j : ℕ) (hj : j ∈ Finset.Icc 2 n) :
      ∫ z, F z ^ j ∂gaussianPoint d ≤ (B / (lam * d)) ^ (2 * j) :=
    hmoment j hj
  have hsecond : 2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n,
        ‖G‖ ^ (2 * (n - j)) * ∫ z, F z ^ j ∂gaussianPoint d ≤
      2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n,
        ‖G‖ ^ (2 * (n - j)) * (B / (lam * d)) ^ (2 * j) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hmom j hj) (by positivity))
  exact hi.trans (add_le_add hfirst hsecond)

/-- For every power, the conditional one-row Efron–Stein bound has a constant independent of
the dimension, the number of rows, the ridge shift, and the sample configuration. -/
theorem integral_rowDelta_pow_diff_le_all (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d m : ℕ}, 0 < d → ∀ (v0 : Fin m → Fin d → ℝ) (i : Fin m),
    v0 i = 0 → ∀ {lam : ℝ}, 0 < lam →
    ∫ z, frobInner (cappedRidgeResidual (Function.update v0 i z) lam ^ n -
        cappedRidgeResidual v0 lam ^ n) (cappedRidgeResidual (Function.update v0 i z) lam ^ n -
        cappedRidgeResidual v0 lam ^ n) ∂gaussianPoint d ≤
      C / (lam ^ 2 * (d : ℝ) ^ 3) * (cappedRidgeResidual v0 lam ^ (2 * (n - 1))).trace +
      C * ∑ j ∈ Finset.Icc 2 n,
        ‖cappedRidgeResidual v0 lam‖ ^ (2 * (n - j)) / (lam * d) ^ (2*j) := by
  obtain ⟨B,hB,hmom⟩ := integral_ridgeRowDelta_frob_pow_le_all n
  let c : ℝ := 2*(n:ℝ)^2*10^16
  let k : ℝ := 2*(n:ℝ)*4^n
  let C := 1+c+k*B^(2*n)
  have hb0 := zero_lt_one.trans_le hB
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk' := mul_nonneg hk (pow_nonneg hb0.le (2*n))
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro d m hd v0 i hz lam hl
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := rowDelta_pow_diff_of_moments hd v0 i hz hl hn B
    (fun j hj => hmom hd v0 i hz hl j (Finset.mem_Icc.mp hj).2)
  apply h.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_right _ (trace_pow_two_mul_nonneg (cappedRidgeResidual_isSymm v0 lam) _)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change c ≤ C
    dsimp only [C]; linarith
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjn := (Finset.mem_Icc.mp hj).2
    have hcoef : k*B^(2*j) ≤ C := by
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega : 2*j ≤ 2*n)) hk).trans
      dsimp only [C]; linarith
    rw [div_pow]
    calc _ = (k*B^(2*j)) *
             (‖cappedRidgeResidual v0 lam‖^(2*(n-j))/(lam*d)^(2*j)) := by dsimp [k]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

/-! ## Doubling -/

/-! ## Doubling -/

theorem t5_conjugate_pow {d : ℕ} (U : Rotation d) (X : Mat d) (k : ℕ) :
    conjugate U (X ^ k) = conjugate U X ^ k := by
  induction k with
  | zero => simp only [pow_zero, conjugate_one]
  | succ k ih => rw [pow_succ, pow_succ, ← ih, conjugate_mul]

/-! ## The moment estimates -/

/-! ## The moment estimates -/

/-! ### Helpers for the eighth moment -/

/-! ### Helpers for the sixteenth moment -/

end EllipsoidFitting.Graph.RemainingScaffold
