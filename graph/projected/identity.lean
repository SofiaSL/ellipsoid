import graph.wishart.projected_identity_event
import graph.offdiag.schur.projected_deficit_decomposition
import graph.offdiag.graph_terminal_decay
import graph.horizontal.source
import model.basic
import graph.construction_parameters
import graph.positive.rank_one_inverse_error
import graph.offdiag.schur.full_error_lift_energy

/-!
# Identity

This module collects the following parts, each in its own section:

- `identity_rotation`: Exact coordinate rotations of the actual projected identity.
- `identity_diagonal_feedback`: Exact diagonal feedback for the actual projected identity. Every inverse, feature matrix and sample-norm vector is the original object.
- `identity_feedback_bound`: Deterministic feedback bounds from the actual offdiagonal MP window and the independently available H₂ covariance gate. No new random norm event.
- `identity_truncation_bounds`: Actual bounded trace-free projected identity on the invariant event.
-/

/-! ## `identity_rotation` -/

section

/-! Exact coordinate rotations of the actual projected identity.

The full sample Gram is unchanged, so all identities also hold at singular
Gram matrices with the existing inverse-zero convention.  The only truncation
used here is full-Gram invertibility and the invariant Wishart statistic.
-/
open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProjectedIdentityRotation

variable {d m : ℕ}

/-- A genuine orthogonal transformation of the original coordinate space. -/
abbrev Rotation (d : ℕ) := Matrix.orthogonalGroup (Fin d) ℝ

def rotatePoint (U : Rotation d) (x : Fin d  →  ℝ) : Fin d  →  ℝ :=
  (U : Mat d) *ᵥ x

def rotateSample (U : Rotation d) (v : Fin m  →  Fin d  →  ℝ) : Fin m  →  Fin d  →  ℝ :=
  fun i => rotatePoint U (v i)

def conjugate (U : Rotation d) (X : Mat d) : Mat d :=
  (U : Mat d) * X * (U : Mat d)ᵀ

theorem rotation_mul_transpose (U : Rotation d) :
    (U : Mat d) * (U : Mat d)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp U.property

theorem rotation_transpose_mul (U : Rotation d) :
    (U : Mat d)ᵀ * (U : Mat d) = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp U.property

theorem rotatePoint_dotProduct (U : Rotation d) (x y : Fin d  →  ℝ) :
    rotatePoint U x ⬝ᵥ rotatePoint U y = x ⬝ᵥ y := by
  change ((U : Mat d) *ᵥ x) ⬝ᵥ ((U : Mat d) *ᵥ y) = x ⬝ᵥ y
  calc
    _ = y ⬝ᵥ ((U : Mat d)ᵀ *ᵥ ((U : Mat d) *ᵥ x)) :=
      (Matrix.dotProduct_transpose_mulVec (U : Mat d) y ((U : Mat d) *ᵥ x)).symm
    _ = y ⬝ᵥ x := by
      rw [Matrix.mulVec_mulVec, rotation_transpose_mul, Matrix.one_mulVec]
    _ = x ⬝ᵥ y := dotProduct_comm _ _

theorem transpose_mulVec_rotatePoint (U : Rotation d) (x : Fin d  →  ℝ) :
    (U : Mat d)ᵀ *ᵥ rotatePoint U x = x := by
  rw [rotatePoint, Matrix.mulVec_mulVec, rotation_transpose_mul, Matrix.one_mulVec]

@[simp] theorem conjugate_zero (U : Rotation d) : conjugate U (0 : Mat d) = 0 := by
  simp [conjugate]

@[simp] theorem conjugate_one (U : Rotation d) : conjugate U (1 : Mat d) = 1 := by
  rw [conjugate, Matrix.mul_one, rotation_mul_transpose]

theorem conjugate_sub (U : Rotation d) (X Y : Mat d) :
    conjugate U (X - Y) = conjugate U X - conjugate U Y := by
  simp only [conjugate, Matrix.mul_sub, Matrix.sub_mul]

theorem conjugate_smul (U : Rotation d) (c : ℝ) (X : Mat d) :
    conjugate U (c • X) = c • conjugate U X := by
  simp only [conjugate, Matrix.mul_smul, Matrix.smul_mul]

theorem conjugate_mul (U : Rotation d) (X Y : Mat d) :
    conjugate U X * conjugate U Y = conjugate U (X * Y) := by
  change ((U : Mat d) * X * (U : Mat d)ᵀ) *
      ((U : Mat d) * Y * (U : Mat d)ᵀ) =
    (U : Mat d) * (X * Y) * (U : Mat d)ᵀ
  calc
    _ = (U : Mat d) * X * ((U : Mat d)ᵀ * (U : Mat d)) * Y * (U : Mat d)ᵀ := by
      noncomm_ring
    _ = _ := by rw [rotation_transpose_mul]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem conjugate_transpose (U : Rotation d) (X : Mat d) :
    (conjugate U X)ᵀ = conjugate U Xᵀ := by
  simp only [conjugate, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem trace_conjugate (U : Rotation d) (X : Mat d) :
    (conjugate U X).trace = X.trace := by
  rw [conjugate, Matrix.trace_mul_cycle, rotation_transpose_mul, Matrix.one_mul]

theorem frobInner_conjugate (U : Rotation d) (X Y : Mat d) :
    frobInner (conjugate U X) (conjugate U Y) = frobInner X Y := by
  unfold frobInner
  rw [conjugate_transpose, conjugate_mul, trace_conjugate]

theorem conjugate_mulVec_rotatePoint (U : Rotation d) (X : Mat d) (x : Fin d  →  ℝ) :
    conjugate U X *ᵥ rotatePoint U x = rotatePoint U (X *ᵥ x) := by
  change ((U : Mat d) * X * (U : Mat d)ᵀ) *ᵥ rotatePoint U x =
    (U : Mat d) *ᵥ (X *ᵥ x)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, transpose_mulVec_rotatePoint]

theorem constraintMap_rotate (U : Rotation d) (v : Fin m  →  Fin d  →  ℝ) (X : Mat d) :
    constraintMap (rotateSample U v) (conjugate U X) = constraintMap v X := by
  ext i
  change rotatePoint U (v i) ⬝ᵥ (conjugate U X *ᵥ rotatePoint U (v i)) =
    v i ⬝ᵥ (X *ᵥ v i)
  rw [conjugate_mulVec_rotatePoint, rotatePoint_dotProduct]

theorem liftMap_rotate (U : Rotation d) (v : Fin m  →  Fin d  →  ℝ) (w : Fin m  →  ℝ) :
    liftMap (rotateSample U v) w = conjugate U (liftMap v w) := by
  rw [liftMap_apply, liftMap_apply]
  simp only [conjugate, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, rotateSample,
    rotatePoint]

theorem gramMatrix_rotate (U : Rotation d) (v : Fin m  →  Fin d  →  ℝ) :
    gramMatrix (rotateSample U v) = gramMatrix v := by
  ext i j
  exact congrArg (fun x : ℝ => x ^ 2) (rotatePoint_dotProduct U (v i) (v j))

/-- No invertibility hypothesis is used: the same full Gram inverse occurs on both sides. -/
theorem projS_rotate (U : Rotation d) (v : Fin m  →  Fin d  →  ℝ) (X : Mat d) :
    projS (rotateSample U v) (conjugate U X) = conjugate U (projS v X) := by
  simp only [projS_apply, gramMatrix_rotate, constraintMap_rotate, liftMap_rotate]

theorem projPerp_rotate (U : Rotation d) (v : Fin m  →  Fin d  →  ℝ) (X : Mat d) :
    projPerp (rotateSample U v) (conjugate U X) = conjugate U (projPerp v X) := by
  simp only [projPerp_apply, projS_rotate, conjugate_sub]

theorem projectedIdentity_rotate (U : Rotation d) (v : Fin m  →  Fin d  →  ℝ) :
    projPerp (rotateSample U v) (1 : Mat d) = conjugate U (projPerp v (1 : Mat d)) := by
  simpa only [conjugate_one] using projPerp_rotate U v (1 : Mat d)

theorem wishartError_rotate (U : Rotation d) (v : Fin m  →  Fin d  →  ℝ) :
    WishartProjection.wishartError (rotateSample U v) =
      conjugate U (WishartProjection.wishartError v) := by
  simp only [WishartProjection.wishartError, liftMap_rotate, conjugate_sub,
    conjugate_one, conjugate_smul]

theorem wishartStatistic_rotate (U : Rotation d) (v : Fin m  →  Fin d  →  ℝ) :
    WishartProjection.wishartStatistic (rotateSample U v) =
      WishartProjection.wishartStatistic v := by
  by_cases hm : m = 0
  · subst m
    simp [WishartProjection.wishartStatistic]
  · rw [← WishartProjection.wishartError_frob_eq hm, wishartError_rotate,
      frobInner_conjugate, WishartProjection.wishartError_frob_eq hm]

/-- The invariant event used before any coordinate-dependent MP intersection. -/
def identityTruncationGood (v : Fin m  →  Fin d  →  ℝ) : Prop :=
  IsUnit (gramMatrix v).det ∧ WishartProjection.wishartStatistic v  ≤  4096

theorem identityTruncationGood_rotate (U : Rotation d) (v : Fin m  →  Fin d  →  ℝ) :
    identityTruncationGood (rotateSample U v)  ↔  identityTruncationGood v := by
  simp only [identityTruncationGood, gramMatrix_rotate, wishartStatistic_rotate]

noncomputable def traceFreeIdentity (v : Fin m  →  Fin d  →  ℝ) : Mat d :=
  projPerp v (1 : Mat d) - ((projPerp v (1 : Mat d)).trace / (d : ℝ)) • (1 : Mat d)

theorem traceFreeIdentity_rotate (U : Rotation d) (v : Fin m  →  Fin d  →  ℝ) :
    traceFreeIdentity (rotateSample U v) = conjugate U (traceFreeIdentity v) := by
  simp only [traceFreeIdentity, projectedIdentity_rotate, trace_conjugate,
    conjugate_sub, conjugate_smul, conjugate_one]

noncomputable def truncatedTraceFreeIdentity (v : Fin m  →  Fin d  →  ℝ) : Mat d :=
  if identityTruncationGood v then traceFreeIdentity v else 0

theorem truncatedTraceFreeIdentity_rotate (U : Rotation d) (v : Fin m  →  Fin d  →  ℝ) :
    truncatedTraceFreeIdentity (rotateSample U v) =
      conjugate U (truncatedTraceFreeIdentity v) := by
  by_cases hg : identityTruncationGood v
  · simp only [truncatedTraceFreeIdentity, identityTruncationGood_rotate, hg, ite_eq_left,
      traceFreeIdentity_rotate]
  · have hrot : ¬identityTruncationGood (rotateSample U v) :=
      fun h => hg ((identityTruncationGood_rotate U v).mp h)
    rw [truncatedTraceFreeIdentity, ite_eq_right hrot, truncatedTraceFreeIdentity, ite_eq_right hg,
      conjugate_zero]

end EllipsoidFitting.Graph.ProjectedIdentityRotation

end

/-! ## `identity_diagonal_feedback` -/

section

/-! Exact diagonal feedback for the actual projected identity. Every inverse,
feature matrix and sample-norm vector is the original object. -/
open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProjectedIdentityFeedback
open GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse

variable {d m : ℕ}

noncomputable def traceFreeIdentityDiagonal (v : Fin m → Fin d → ℝ) : Fin d → ℝ :=
  fun a => traceFreeIdentity v a a

noncomputable def identityRankOneResponse (v : Fin m → Fin d → ℝ) : ℝ :=
  sampleNormVector v ⬝ᵥ ((traceFreeGram v)⁻¹ *ᵥ sampleNormVector v)

noncomputable def identityFeedbackScale (v : Fin m → Fin d → ℝ) : ℝ :=
  1 + identityRankOneResponse v / (d : ℝ)

theorem trace_liftMap_eq_sampleNorm_dot (hd : d  ≠  0)
    (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (liftMap v w).trace = sampleNormVector v ⬝ᵥ w := by
  have h := congrArg Matrix.trace (diagonalPart_liftMap_eq_traceFree v w)
  have ht : (diagonalPart (liftMap v w)).trace = (liftMap v w).trace := by
    simp only [Matrix.trace, Matrix.diag, diagonalPart_apply, ite_true]
  rw [ht, Matrix.trace_add, trace_traceFreeDiagonalLift hd,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at h
  have hdR : (d : ℝ)  ≠  0 := by exact_mod_cast hd
  simpa only [zero_add, smul_eq_mul, div_mul_cancel₀ _ hdR] using h

/-- Multiplication by the actual rank-one denominator removes the full
Gram inverse on the same sample-norm vector. No scalar inverse premise is used. -/
theorem identityFeedbackScale_smul_gramInverse_sampleNorm (hd : d  ≠  0)
    (v : Fin m → Fin d → ℝ) (hT : IsUnit (traceFreeGram v).det) :
    identityFeedbackScale v • ((gramMatrix v)⁻¹ *ᵥ sampleNormVector v) =
      (traceFreeGram v)⁻¹ *ᵥ sampleNormVector v := by
  let n : Fin m → ℝ := sampleNormVector v
  let u : Fin m → ℝ := (traceFreeGram v)⁻¹ *ᵥ n
  have hTu : traceFreeGram v *ᵥ u = n := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, Matrix.one_mulVec]
  have houter : Matrix.vecMulVec n n *ᵥ u = (n ⬝ᵥ u) • n := by
    ext i
    change (∑ j, n i * n j * u j) = (∑ j, n j * u j) * n i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hMu : gramMatrix v *ᵥ u = identityFeedbackScale v • n := by
    rw [gramMatrix_eq_traceFreeGram_add_rankOne hd, Matrix.add_mulVec,
      Matrix.smul_mulVec, hTu, houter]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      identityFeedbackScale, identityRankOneResponse, div_eq_mul_inv]
    change n i + (d : ℝ)⁻¹ * ((n ⬝ᵥ u) * n i) =
      (1 + (n ⬝ᵥ u) * (d : ℝ)⁻¹) * n i
    ring
  have hM := (gramMatrix_inv_eq_rankOne hd v hT).1
  have h := congrArg (fun w : Fin m → ℝ => (gramMatrix v)⁻¹ *ᵥ w) hMu
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec,
    Matrix.mulVec_smul] at h
  exact h.symm

end EllipsoidFitting.Graph.ProjectedIdentityFeedback

end

/-! ## `identity_feedback_bound` -/

section

/-! Deterministic feedback bounds from the actual offdiagonal MP window and
the independently available H₂ covariance gate. No new random norm event. -/
open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.ProjectedIdentityFeedback
open GramRankOne CompressedLiftGram MPInverse

variable {d m : ℕ}

private theorem quadratic_le_operator_norm {r : ℕ} (A : Mat r) (x : Fin r → ℝ) :
    x ⬝ᵥ (A *ᵥ x)  ≤  ‖A‖ * (x ⬝ᵥ x) := by
  have hx : 0  ≤  x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  have hcs : (x ⬝ᵥ (A *ᵥ x)) ^ 2  ≤ 
      (x ⬝ᵥ x) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
    simpa only [dotProduct, pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) x (A *ᵥ x)
  have hm := mul_le_mul_of_nonneg_left (dotProduct_mulVec_self_le_l2_opNorm A x) hx
  have hs : (x ⬝ᵥ (A *ᵥ x)) ^ 2  ≤  (‖A‖ * (x ⬝ᵥ x)) ^ 2 := by
    calc
      _  ≤  (x ⬝ᵥ x) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := hcs
      _  ≤  (x ⬝ᵥ x) * (‖A‖ ^ 2 * (x ⬝ᵥ x)) := hm
      _ = _ := by ring
  have ha : |x ⬝ᵥ (A *ᵥ x)|  ≤  ‖A‖ * (x ⬝ᵥ x) := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) hx)).mp
    simpa only [sq_abs] using hs
  exact (le_abs_self _).trans ha

theorem identityFeedbackScale_ge_one (hd : d  ≠  0) (v : Fin m → Fin d → ℝ) :
    1  ≤  identityFeedbackScale v := by
  have ht : 0  ≤  identityRankOneResponse v :=
    (traceFreeGram_posSemidef hd v).inv.dotProduct_mulVec_nonneg _
  exact le_add_of_nonneg_right (div_nonneg ht (Nat.cast_nonneg d))

end EllipsoidFitting.Graph.ProjectedIdentityFeedback

end

/-! ## `identity_truncation_bounds` -/

section

/-! Actual bounded trace-free projected identity on the invariant event.

The empty-sample case is handled by its exact zero trace-free matrix.
There is no bound on the uncentered projected identity in that case.
-/
open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProjectedIdentityRotation

variable {d m : ℕ}

private theorem traceRemoval_sub_left (X Y Z : Mat d) :
    frobInner (X-Y) Z = frobInner X Z-frobInner Y Z := by
  rw [frobInner_comm, frobInner_sub_right, frobInner_comm Z X,
    frobInner_comm Z Y]

private theorem traceRemoval_smul_right (c : ℝ) (X Y : Mat d) :
    frobInner X (c • Y) = c*frobInner X Y := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm Y X]

/-- Removing the scalar identity component is an exact orthogonal subtraction. -/
theorem frobInner_remove_scalar_identity (X : Mat d) (c : ℝ) :
    frobInner (X-c • (1 : Mat d)) (X-c • (1 : Mat d)) =
      frobInner X X-2*c*X.trace+c^2*(d : ℝ) := by
  rw [traceRemoval_sub_left, frobInner_sub_right, traceRemoval_smul_right,
    frobInner_smul_left, frobInner_sub_right, traceRemoval_smul_right,
    frobInner_one_left, frobInner_one_right, frobInner_one_one]
  ring

theorem frobInner_remove_trace_eq (hd : d  ≠  0) (X : Mat d) :
    frobInner (X-(X.trace/(d : ℝ)) • (1 : Mat d))
      (X-(X.trace/(d : ℝ)) • (1 : Mat d)) =
        frobInner X X-X.trace^2/(d : ℝ) := by
  rw [frobInner_remove_scalar_identity]
  have hd0 : (d : ℝ)  ≠  0 := Nat.cast_ne_zero.mpr hd
  field_simp [hd0]
  ring

/-- No symmetry or positive-dimension premise is needed for contraction. -/
theorem frobInner_remove_trace_le (X : Mat d) :
    frobInner (X-(X.trace/(d : ℝ)) • (1 : Mat d))
      (X-(X.trace/(d : ℝ)) • (1 : Mat d))  ≤  frobInner X X := by
  by_cases hd : d = 0
  · subst d
    simp only [frobInner_eq_sum, Fin.sum_univ_zero]
    exact le_rfl
  · rw [frobInner_remove_trace_eq hd]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem traceFreeIdentity_trace (v : Fin m  →  Fin d  →  ℝ) :
    (traceFreeIdentity v).trace = 0 := by
  by_cases hd : d = 0
  · subst d
    simp only [Matrix.trace, Fin.sum_univ_zero]
  · have hd0 : (d : ℝ)  ≠  0 := Nat.cast_ne_zero.mpr hd
    rw [traceFreeIdentity, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      div_mul_cancel₀ _ hd0, sub_self]

theorem traceFreeIdentity_isSymm (v : Fin m  →  Fin d  →  ℝ) :
    (traceFreeIdentity v).IsSymm := by
  have hp : (projPerp v (1 : Mat d)).IsSymm := by
    rw [projPerp_apply]
    exact Matrix.isSymm_one.sub (projS_isSymm v (1 : Mat d))
  exact hp.sub (Matrix.isSymm_one.smul _)

/-- The actual invariant good event permits zero samples. Its trace-free
projected identity is nevertheless exactly zero. -/
theorem traceFreeIdentity_zero_samples (v : Fin 0  →  Fin d  →  ℝ) :
    traceFreeIdentity v = 0 := by
  have hp : projPerp v (1 : Mat d) = (1 : Mat d) := by
    simp [projPerp_apply, projS_apply, liftMap_apply]
  by_cases hd : d = 0
  · subst d
    ext a
    exact Fin.elim0 a
  · have hd0 : (d : ℝ)  ≠  0 := Nat.cast_ne_zero.mpr hd
    simp only [traceFreeIdentity, hp, Matrix.trace_one, Fintype.card_fin,
      div_self hd0, one_smul, sub_self]

theorem traceFreeIdentity_frob_le (v : Fin m  →  Fin d  →  ℝ) :
    frobInner (traceFreeIdentity v) (traceFreeIdentity v)  ≤ 
      frobInner (projPerp v (1 : Mat d)) (projPerp v (1 : Mat d)) :=
  frobInner_remove_trace_le _

theorem truncatedTraceFreeIdentity_trace (v : Fin m  →  Fin d  →  ℝ) :
    (truncatedTraceFreeIdentity v).trace = 0 := by
  by_cases hg : identityTruncationGood v
  · simpa only [truncatedTraceFreeIdentity, ite_eq_left hg] using traceFreeIdentity_trace v
  · simp only [truncatedTraceFreeIdentity, ite_eq_right hg, Matrix.trace_zero]

theorem truncatedTraceFreeIdentity_isSymm (v : Fin m  →  Fin d  →  ℝ) :
    (truncatedTraceFreeIdentity v).IsSymm := by
  by_cases hg : identityTruncationGood v
  · simpa only [truncatedTraceFreeIdentity, ite_eq_left hg] using traceFreeIdentity_isSymm v
  · simpa only [truncatedTraceFreeIdentity, ite_eq_right hg] using
      (Matrix.isSymm_zero : (0 : Mat d).IsSymm)

/-- This bound is pointwise for every sample, including inverse junk values,
zero dimension and the separately treated empty sample. -/
theorem truncatedTraceFreeIdentity_frob_le (v : Fin m  →  Fin d  →  ℝ) :
    frobInner (truncatedTraceFreeIdentity v) (truncatedTraceFreeIdentity v)  ≤  4096 := by
  by_cases hg : identityTruncationGood v
  · rw [truncatedTraceFreeIdentity, ite_eq_left hg]
    by_cases hm : m = 0
    · subst m
      rw [traceFreeIdentity_zero_samples, frobInner_zero_left]
      norm_num
    · exact (traceFreeIdentity_frob_le v).trans
        ((WishartProjection.frob_projected_identity_le_wishartStatistic hm v hg.1).trans hg.2)
  · rw [truncatedTraceFreeIdentity, ite_eq_right hg, frobInner_zero_left]
    norm_num

theorem entry_square_le_frobInner (X : Mat d) (a b : Fin d) :
    (X a b)^2  ≤  frobInner X X := by
  calc
    _  ≤  ∑j : Fin d, (X a j)^2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    _  ≤  ∑i : Fin d, ∑j : Fin d, (X i j)^2 :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        (Finset.mem_univ a)
    _ = _ := by simp only [frobInner_eq_sum, pow_two]

theorem truncatedTraceFreeIdentity_entry_abs_le (v : Fin m  →  Fin d  →  ℝ)
    (a b : Fin d) : |truncatedTraceFreeIdentity v a b|  ≤  64 := by
  have hs := (entry_square_le_frobInner (truncatedTraceFreeIdentity v) a b).trans
    (truncatedTraceFreeIdentity_frob_le v)
  have ha := abs_nonneg (truncatedTraceFreeIdentity v a b)
  have hab := sq_abs (truncatedTraceFreeIdentity v a b)
  nlinarith

theorem frobInner_vecMulVec_self_same (z : Fin d  →  ℝ) :
    frobInner (vecMulVec z z) (vecMulVec z z) = (z ⬝ᵥ z)^2 := by
  rw [frobInner_eq_sum, sq, dotProduct, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [vecMulVec_apply]
  ring

theorem frobInner_vecMulVec_same_eq_quadratic (X : Mat d) (z : Fin d  →  ℝ) :
    frobInner X (vecMulVec z z) = z ⬝ᵥ (X *ᵥ z) := by
  simp only [frobInner_eq_sum, vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- An explicit integrable domination for the future Gaussian probe. -/
theorem truncatedTraceFreeIdentity_quadratic_abs_le
    (v : Fin m  →  Fin d  →  ℝ) (z : Fin d  →  ℝ) :
    |z ⬝ᵥ (truncatedTraceFreeIdentity v *ᵥ z)|  ≤  64*(z ⬝ᵥ z) := by
  have hz : 0  ≤  z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  have hcs := CompressedLiftGram.frobInner_sq_le_self_mul_self
    (truncatedTraceFreeIdentity v) (vecMulVec z z)
  rw [frobInner_vecMulVec_same_eq_quadratic, frobInner_vecMulVec_self_same] at hcs
  have hm := mul_le_mul_of_nonneg_right (truncatedTraceFreeIdentity_frob_le v)
    (sq_nonneg (z ⬝ᵥ z))
  have hs : |z ⬝ᵥ (truncatedTraceFreeIdentity v *ᵥ z)|^2  ≤  (64*(z ⬝ᵥ z))^2 := by
    rw [sq_abs]
    nlinarith only [hcs, hm]
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) hz)).mp hs

end EllipsoidFitting.Graph.ProjectedIdentityRotation

end
