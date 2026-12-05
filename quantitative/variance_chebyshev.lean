import quantitative.localized_positive

/-!
# Three-term propagation and Chebyshev polynomials with a perturbed variance

`three_term_propagation` is the deterministic core of Lemma 2.21 and
Theorem 5.21: if `X₀ = 1`, `X₁ = K` and
`K X_{t+1} = X_{t+2} + X_t + E_{t+1}` in any real algebra, then
`X_t = P_t(K) − ∑_{s ∈ [1, t)} P_{t−1−s}(K) E_s`, where `P_{t+2} = X P_{t+1} − P_t`
(so `P_t(x) = U_t(x/2)`).

Proper concatenation at variance `v` obeys the monic recurrence with backward
coefficient `v`. Its difference from the variance-one recurrence is a finite
convolution. On a sufficiently thin spectral edge this costs a polynomial in
the degree, allowing normalization of a retained expansion of variance near one.
-/

open Polynomial

namespace EllipsoidFitting.Quantitative

/-- The error sums obey the same three-term recurrence as the polynomials: with
`S_t = ∑_{s ∈ [1, t)} P_{t−1−s}(K) E_s`, one has `S_{t+2} = K S_{t+1} − S_t + E_{t+1}`
(the inductive step of `three_term_propagation`; this is the bookkeeping in the proof of
Lemma 2.21). Only associativity is used, so `R` may be noncommutative. -/
private theorem three_term_sum_step {R : Type*} [Ring R] [Algebra ℝ R] (K : R) (E : ℕ → R)
    (P : ℕ → ℝ[X]) (hP0 : P 0 = 1) (hP1 : P 1 = Polynomial.X)
    (hP : ∀ t, P (t + 2) = Polynomial.X * P (t + 1) - P t) (t : ℕ) :
    ∑ s ∈ Finset.Ico 1 (t + 1), aeval K (P (t + 1 - s)) * E s
      = K * ∑ s ∈ Finset.Ico 1 (t + 1), aeval K (P (t - s)) * E s
        - ∑ s ∈ Finset.Ico 1 t, aeval K (P (t - 1 - s)) * E s := by
  rcases t with _ | m
  · simp
  · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1),
      Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), mul_add, Finset.mul_sum]
    have hterm : ∀ s ∈ Finset.Ico 1 (m + 1),
        aeval K (P (m + 1 + 1 - s)) * E s
          = K * (aeval K (P (m + 1 - s)) * E s) - aeval K (P (m + 1 - 1 - s)) * E s := by
      intro s hs
      have hs' : s ≤ m := by simp only [Finset.mem_Ico] at hs; omega
      have e2 : m + 1 + 1 - s = (m - s) + 2 := by omega
      have e1 : m + 1 - s = (m - s) + 1 := by omega
      have e0 : m + 1 - 1 - s = m - s := by omega
      rw [e2, e1, e0, hP (m - s), map_sub, map_mul, aeval_X, sub_mul, mul_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have e1 : m + 1 + 1 - (m + 1) = 1 := by omega
    have e0 : m + 1 - (m + 1) = 0 := by omega
    rw [e1, e0, hP0, hP1, aeval_X, map_one, one_mul]
    abel

/-- **Three-term propagation.** If `X₀ = 1`, `X₁ = K` and
`K X_{t+1} = X_{t+2} + X_t + E_{t+1}`, then `X_t = P_t(K) − ∑_{s ∈ [1, t)} P_{t−1−s}(K) E_s`
(the deterministic core of Lemma 2.21 / Theorem 5.21).

Paper: Lemma 2.21 / Theorem 5.21 (algebraic core). -/
theorem three_term_propagation {R : Type*} [Ring R] [Algebra ℝ R] (K : R) (X E : ℕ → R)
    (P : ℕ → ℝ[X]) (hP0 : P 0 = 1) (hP1 : P 1 = Polynomial.X)
    (hP : ∀ t, P (t + 2) = Polynomial.X * P (t + 1) - P t)
    (hX0 : X 0 = 1) (hX1 : X 1 = K)
    (hrec : ∀ t, K * X (t + 1) = X (t + 2) + X t + E (t + 1)) (t : ℕ) :
    X t = aeval K (P t) - ∑ s ∈ Finset.Ico 1 t, aeval K (P (t - 1 - s)) * E s := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  match t, ih with
  | 0, _ => simp [hX0, hP0]
  | 1, _ => simp [hX1, hP1]
  | t + 2, ih =>
    have h1 := ih (t + 1) (by omega)
    have h0 := ih t (by omega)
    have hX2 : X (t + 2) = K * X (t + 1) - X t - E (t + 1) := by rw [hrec t]; abel
    have hidx : ∀ s, t + 2 - 1 - s = t + 1 - s := fun s => by omega
    have hidx' : ∀ s, t + 1 - 1 - s = t - s := fun s => by omega
    simp only [hidx]
    simp only [hidx'] at h1
    rw [hX2, h1, h0, Finset.sum_Ico_succ_top (by omega : 1 ≤ t + 1),
      three_term_sum_step K E P hP0 hP1 hP t, hP t, map_sub, map_mul, aeval_X,
      Nat.sub_self, hP0, map_one, one_mul, mul_sub]
    abel

/-- The monic semicircle polynomials for variance `v`.

Paper: Lemma 2.21 / Theorem 5.21 (algebraic core). -/
noncomputable def varianceChebyshev (v : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * varianceChebyshev v (n + 1) - C v * varianceChebyshev v n

@[simp] theorem varianceChebyshev_zero (v : ℝ) : varianceChebyshev v 0 = 1 := rfl
@[simp] theorem varianceChebyshev_one (v : ℝ) : varianceChebyshev v 1 = X := rfl

theorem varianceChebyshev_add_two (v : ℝ) (n : ℕ) :
    varianceChebyshev v (n + 2) =
      X * varianceChebyshev v (n + 1) - C v * varianceChebyshev v n := rfl

private theorem varianceChebyshev_eval_aux (v s x ξ : ℝ)
    (hs : s ^ 2 = v) (hx : x = 2 * s * ξ) (n : ℕ) :
    (varianceChebyshev v n).eval x = s ^ n * (Chebyshev.U ℝ n).eval ξ := by
  subst v
  subst x
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [Chebyshev.U_zero]
    | 1, _ => simp [Chebyshev.U_one]; ring
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      have e2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by omega
      rw [varianceChebyshev_add_two]
      simp only [eval_sub, eval_mul, eval_X, eval_C, h1, h0, e1, e2,
        Chebyshev.U_add_two, eval_ofNat]
      ring

theorem varianceChebyshev_eval (v : ℝ) (hv : 0 < v) (n : ℕ) (x : ℝ) :
    (varianceChebyshev v n).eval x =
      Real.sqrt v ^ n * (Chebyshev.U ℝ n).eval (x / (2 * Real.sqrt v)) := by
  apply varianceChebyshev_eval_aux v _ _ _ (Real.sq_sqrt hv.le)
  have hs : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  field_simp

/-- Exact normalization of the variance-`v` recurrence to variance one, as a
polynomial identity (hence also valid under matrix evaluation). -/
theorem varianceChebyshev_normalize (v : ℝ) (hv : 0 < v) (n : ℕ) :
    varianceChebyshev v n = C (Real.sqrt v ^ n) *
      (varianceChebyshev 1 n).comp (C ((Real.sqrt v)⁻¹) * X) := by
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_C, eval_comp, eval_X]
  rw [varianceChebyshev_eval v hv, varianceChebyshev_eval 1 (by norm_num)]
  simp only [Real.sqrt_one, one_pow, one_mul, mul_one]
  congr 2
  ring

/-- The concrete kernel bound, including spectral thickening. -/
theorem abs_varianceChebyshev_eval_le (v : ℝ) (hv : 0 < v) (n : ℕ)
    {R x : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ 2 * Real.sqrt v * R) :
    |(varianceChebyshev v n).eval x| ≤
      (n + 1) * (Real.sqrt v * chebRatio R) ^ n := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hξ : |x / (2 * Real.sqrt v)| ≤ R := by
    rw [abs_div, abs_of_pos (show 0 < 2 * Real.sqrt v by positivity),
      div_le_iff₀ (show 0 < 2 * Real.sqrt v by positivity)]
    nlinarith [hx]
  rw [varianceChebyshev_eval v hv, abs_mul,
    abs_of_nonneg (pow_nonneg hs.le n)]
  calc
    _ ≤ Real.sqrt v ^ n * ((n + 1) * chebRatio R ^ n) :=
      mul_le_mul_of_nonneg_left (abs_chebyshevU_eval_le_chebRatio n hR hξ)
        (pow_nonneg hs.le n)
    _ = _ := by rw [mul_pow]; ring

end EllipsoidFitting.Quantitative
