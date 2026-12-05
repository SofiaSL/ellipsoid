import proof.seed.defect

/-!
# The seed diagonal correction

The diagonal correction `offdiagInverseProjection (diagonalPart calR)` of `seed_defect` splits
exactly into the trace part `(Tr calR / d) • offdiagInverseProjection 1` and the inverse lift of
the trace-free diagonal of `calR`. It follows from three estimates: a trace bound, an
operator-norm bound for the inverse lift of the identity, and one for the trace-free part.

Writing `v_a = r_a θ_a` with `|θ_a| = 1`, the trace-free Gram is `D T₀ D` with `D = diag(r_a²)`
and `T₀` the trace-free Gram of the unit rows. Hence `Tr calR` depends on the radii only through
the linear form `⟨T₀⁻¹ 1, ε⟩`, where `ε_a = 1 - 1/r_a²`.
-/

open Matrix Polynomial MeasureTheory Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation
open HorizontalMPEvolution WrapTelescope MPInverse MPForcedRecurrence CompressedLiftGram
open GramRankOne

variable {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-! ## Trace and trace-free parts -/

/-- The trace-free diagonal of `calR`. -/
noncomputable def calRTraceFreeDiagonal {d s : ℕ} (v : Fin s → Fin d → ℝ) : Mat d :=
  diagonalPart (calR v) - ((calR v).trace / d) • (1 : Mat d)

/-- The diagonal correction is the trace part plus the inverse lift of the trace-free
diagonal. -/
theorem diagonal_correction_split {d s : ℕ} (v : Fin s → Fin d → ℝ) :
    offdiagInverseProjection v (diagonalPart (calR v)) =
      ((calR v).trace / d) • offdiagInverseProjection v (1 : Mat d) +
        offdiagInverseProjection v (calRTraceFreeDiagonal v) := by
  rw [calRTraceFreeDiagonal, map_sub, map_smul]
  abel

/-! ## Polar form of the trace -/

/-- The rows normalized to unit length. -/
noncomputable def unitRows {d s : ℕ} (v : Fin s → Fin d → ℝ) : Fin s → Fin d → ℝ :=
  fun a => (Real.sqrt (v a ⬝ᵥ v a))⁻¹ • v a

/-- The radial vector `ε_a = 1 - 1/|v_a|²`. -/
noncomputable def radialDeviation {d s : ℕ} (v : Fin s → Fin d → ℝ) : Fin s → ℝ :=
  fun a => 1 - (v a ⬝ᵥ v a)⁻¹

private theorem frobInner_smul_right_local {d : ℕ} (c : ℝ) (A B : Mat d) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm B A]

/-- The traceless rank-one form of a unit row is the traceless rank-one form of the row divided
by its squared norm. -/
theorem traceFreeRankOne_unitRows {d s : ℕ} (v : Fin s → Fin d → ℝ) (a : Fin s) :
    traceFreeRankOne (unitRows v) a = (v a ⬝ᵥ v a)⁻¹ • traceFreeRankOne v a := by
  have h0 : 0 ≤ v a ⬝ᵥ v a := by simpa using dotProduct_star_self_nonneg (v a)
  have hsq : (Real.sqrt (v a ⬝ᵥ v a))⁻¹ * (Real.sqrt (v a ⬝ᵥ v a))⁻¹ = (v a ⬝ᵥ v a)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h0]
  ext i j
  simp only [traceFreeRankOne, unitRows, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, Pi.smul_apply, dotProduct_smul, smul_dotProduct]
  linear_combination (v a i * v a j - (v a ⬝ᵥ v a) / (d : ℝ) * (1 : Mat d) i j) * hsq

/-- The trace-free Gram is the radial diagonal times the angular trace-free Gram times the radial
diagonal. -/
theorem traceFreeGram_eq_radial_mul_angular {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ)
    (hv : ∀ a, v a ⬝ᵥ v a ≠ 0) :
    traceFreeGram v = Matrix.diagonal (fun a => v a ⬝ᵥ v a) * traceFreeGram (unitRows v) *
      Matrix.diagonal (fun a => v a ⬝ᵥ v a) := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, traceFreeGram_apply_eq_frob hd,
    traceFreeGram_apply_eq_frob hd, traceFreeRankOne_unitRows,
    traceFreeRankOne_unitRows, frobInner_smul_left, frobInner_smul_right_local]
  have ha := hv a
  have hb := hv b
  field_simp

private theorem eta_apply_dot_self {d s : ℕ} (v : Fin s → Fin d → ℝ) (a : Fin s) :
    eta v a = v a ⬝ᵥ v a - 1 := by
  simp only [eta, Pi.sub_apply, Pi.one_apply, constraintMap_apply, one_mulVec]

private theorem sampleNormVector_apply_dot_self {d s : ℕ} (v : Fin s → Fin d → ℝ) (a : Fin s) :
    sampleNormVector v a = v a ⬝ᵥ v a := by
  simp only [sampleNormVector, Pi.add_apply, eta_apply_dot_self]
  ring

/-- The trace identity `Tr calR * (1 + s/d) = n` of the positive rank-one inverse, with
`s = u ⬝ T⁻¹ u`, `n = u ⬝ T⁻¹ η`, `u` the sample-norm vector and `T` the trace-free Gram. -/
theorem trace_calR_mul_rankOne_denominator {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ)
    (hunit : IsUnit (traceFreeGram v).det) :
    (calR v).trace * (1 + (d : ℝ)⁻¹ * (sampleNormVector v ⬝ᵥ
        ((traceFreeGram v)⁻¹ *ᵥ sampleNormVector v))) =
      sampleNormVector v ⬝ᵥ ((traceFreeGram v)⁻¹ *ᵥ eta v) := by
  have hInv := (gramMatrix_inv_eq_rankOne hd v hunit).2
  let u := sampleNormVector v
  let T := (traceFreeGram v)⁻¹
  let S := u ⬝ᵥ (T *ᵥ u)
  let D := 1 + (d : ℝ)⁻¹ * S
  let n := u ⬝ᵥ (T *ᵥ eta v)
  have hDpos : 0 < D :=
    rankOneInverseDenominator_pos (traceFreeGram_posSemidef hd v) u (α := (d : ℝ)⁻¹)
      (by positivity)
  have ht : (calR v).trace = u ⬝ᵥ ((gramMatrix v)⁻¹ *ᵥ eta v) := by
    rw [← frobInner_one_left]
    change frobInner (1 : Mat d) (liftMap v ((gramMatrix v)⁻¹ *ᵥ eta v)) = _
    rw [frobInner_liftMap_right, ← sampleNormVector_eq_constraint_one]
  change (calR v).trace * D = n
  rw [ht, hInv]
  change (u ⬝ᵥ ((T - ((d : ℝ)⁻¹ / D) • (T * vecMulVec u u * T)) *ᵥ eta v)) * D = n
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  change (n - ((d : ℝ)⁻¹ / D) * (n * S)) * D = n
  have hD : D = 1 + (d : ℝ)⁻¹ * S := rfl
  have hD0 : D ≠ 0 := hDpos.ne'
  calc (n - ((d : ℝ)⁻¹ / D) * (n * S)) * D = n * D - (d : ℝ)⁻¹ * (n * S) * (D / D) := by ring
    _ = n := by rw [div_self hD0, hD]; ring

/-- On the trace-free window, the trace of `calR` is determined by the angular inverse applied
to the all-ones vector and by the radial vector. -/
theorem trace_calR_polar {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hB : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hv : ∀ a, v a ⬝ᵥ v a ≠ 0) :
    (calR v).trace * ((d : ℝ) + (fun _ => (1 : ℝ)) ⬝ᵥ
        ((traceFreeGram (unitRows v))⁻¹ *ᵥ fun _ => 1)) =
      (d : ℝ) * (((traceFreeGram (unitRows v))⁻¹ *ᵥ fun _ => 1) ⬝ᵥ radialDeviation v) := by
  have hunit : IsUnit (traceFreeGram v).det := MPInverse.isUnit_det_of_mp_window hz hz1 hB
  have htr := trace_calR_mul_rankOne_denominator hd v hunit
  have hDg : (Matrix.diagonal (fun a => v a ⬝ᵥ v a))⁻¹ =
      Matrix.diagonal (fun a => (v a ⬝ᵥ v a)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    convert (Matrix.diagonal_one : (Matrix.diagonal fun _ => (1 : ℝ) : Mat s) = 1) using 2
    funext a
    exact mul_inv_cancel₀ (hv a)
  have hT : (traceFreeGram v)⁻¹ = Matrix.diagonal (fun a => (v a ⬝ᵥ v a)⁻¹) *
      ((traceFreeGram (unitRows v))⁻¹ * Matrix.diagonal (fun a => (v a ⬝ᵥ v a)⁻¹)) := by
    rw [traceFreeGram_eq_radial_mul_angular hd v hv, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDg]
  have hu : Matrix.diagonal (fun a => (v a ⬝ᵥ v a)⁻¹) *ᵥ sampleNormVector v = fun _ => 1 := by
    funext a
    rw [Matrix.mulVec_diagonal, sampleNormVector_apply_dot_self]
    exact inv_mul_cancel₀ (hv a)
  have hu' : sampleNormVector v ᵥ* Matrix.diagonal (fun a => (v a ⬝ᵥ v a)⁻¹) = fun _ => 1 := by
    funext a
    rw [Matrix.vecMul_diagonal, sampleNormVector_apply_dot_self]
    exact mul_inv_cancel₀ (hv a)
  have he : Matrix.diagonal (fun a => (v a ⬝ᵥ v a)⁻¹) *ᵥ eta v = radialDeviation v := by
    funext a
    rw [Matrix.mulVec_diagonal, eta_apply_dot_self]
    simp only [radialDeviation]
    have ha := hv a
    field_simp
  have hsymm : ((traceFreeGram (unitRows v))⁻¹)ᵀ = (traceFreeGram (unitRows v))⁻¹ :=
    (traceFreeGram_isSymm (unitRows v)).inv.eq
  have hvm : (fun _ => (1 : ℝ)) ᵥ* (traceFreeGram (unitRows v))⁻¹ =
      (traceFreeGram (unitRows v))⁻¹ *ᵥ fun _ => 1 := by
    rw [← Matrix.mulVec_transpose, hsymm]
  have hs : sampleNormVector v ⬝ᵥ ((traceFreeGram v)⁻¹ *ᵥ sampleNormVector v) =
      (fun _ => (1 : ℝ)) ⬝ᵥ ((traceFreeGram (unitRows v))⁻¹ *ᵥ fun _ => 1) := by
    rw [hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, Matrix.dotProduct_mulVec, hu']
  have hn : sampleNormVector v ⬝ᵥ ((traceFreeGram v)⁻¹ *ᵥ eta v) =
      ((traceFreeGram (unitRows v))⁻¹ *ᵥ fun _ => 1) ⬝ᵥ radialDeviation v := by
    rw [hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he, Matrix.dotProduct_mulVec, hu',
      Matrix.dotProduct_mulVec, hvm]
  rw [hs, hn] at htr
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [← htr]
  field_simp

/-! ## The diagonal correction from three estimates -/

/-! ## The diagonal correction from three estimates -/

end EllipsoidFitting.Graph.RemainingScaffold
