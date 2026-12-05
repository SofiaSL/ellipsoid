import linalg.operators
import linalg.psd

/-!
# Gram positive rank one decomposition

This module collects the following parts, each in its own section:

- `woodbury_algebra`: The centered Gram matrix of the sample
- `gram_positive_rank_one_decomposition`: The actual Gram matrix has one positive rank-one update of its trace-free part
-/

/-! ## `woodbury_algebra` -/

section

/-!
# The centered Gram matrix of the sample

With `xᵢ = vᵢ vᵢᵀ − I/d`, the centered Gram
matrix `A = (⟨xᵢ, xⱼ⟩)ᵢⱼ` (which equals the paper's `(1 + 1/d) I + M_α + M_β + M_D`) satisfies

  `M = A + (1/d) (J + η 𝟙ᵀ + 𝟙 ηᵀ)`,

where `J` is the all-ones matrix and `ηᵢ = ⟨xᵢ, I⟩ = ‖vᵢ‖² − 1`.

## Main statements

* `gramMatrix_eq_centeredGram_add`: the decomposition above (eq. (2)).
* `centeredGram_isSymm`: `A` is symmetric.
-/

open Matrix
open scoped BigOperators

namespace EllipsoidFitting

variable {d m : ℕ}

/-! Frobenius-inner-product helpers. -/

private theorem frobInner_smul_right (c : ℝ) (A B : Mat d) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm B A]

private theorem constraintMap_one_apply (v : Fin m → Fin d → ℝ) (i : Fin m) :
    constraintMap v 1 i = v i ⬝ᵥ v i := by
  rw [constraintMap_apply, one_mulVec]

/-- The centered Gram matrix `Aᵢⱼ = ⟨vᵢ vᵢᵀ − I/d, vⱼ vⱼᵀ − I/d⟩`. -/
noncomputable def centeredGram (v : Fin m → Fin d → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    frobInner (vecMulVec (v i) (v i) - (d : ℝ)⁻¹ • (1 : Mat d))
      (vecMulVec (v j) (v j) - (d : ℝ)⁻¹ • (1 : Mat d))

/-- `⟨vᵢ vᵢᵀ − I/d, I⟩ = ηᵢ` (for `d ≠ 0`). -/
theorem frobInner_centered_one (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (i : Fin m) :
    frobInner (vecMulVec (v i) (v i) - (d : ℝ)⁻¹ • (1 : Mat d)) 1 = eta v i := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [frobInner_one_right, trace_sub, trace_vecMulVec, trace_smul, trace_one, Fintype.card_fin,
    smul_eq_mul, inv_mul_cancel₀ hd']
  simp [eta, constraintMap_one_apply]

/-- `⟨x xᵀ, y yᵀ⟩ = ⟨x, y⟩²`. -/
private theorem frobInner_vecMulVec_self (x y : Fin d → ℝ) :
    frobInner (vecMulVec x x) (vecMulVec y y) = (x ⬝ᵥ y) ^ 2 := by
  rw [frobInner_eq_sum, sq, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [vecMulVec_apply]
  ring

/-- `M = A + (1/d) (J + η 𝟙ᵀ + 𝟙 ηᵀ)`. -/
theorem gramMatrix_eq_centeredGram_add (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    gramMatrix v = centeredGram v + (d : ℝ)⁻¹ • (Matrix.of (fun _ _ => (1 : ℝ))
      + vecMulVec (eta v) (fun _ => 1) + vecMulVec (fun _ => 1) (eta v)) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  ext i j
  set c : ℝ := (d : ℝ)⁻¹
  -- write `vₖ vₖᵀ = xₖ + c I` and expand `⟨xᵢ + c I, xⱼ + c I⟩` bilinearly
  set X : Fin m → Mat d := fun k => vecMulVec (v k) (v k) - c • (1 : Mat d) with hX
  have hv : ∀ k, vecMulVec (v k) (v k) = X k + c • (1 : Mat d) := fun k => by simp [hX]
  have hXi : frobInner (X i) 1 = eta v i := frobInner_centered_one hd v i
  have hXj : frobInner 1 (X j) = eta v j := by
    rw [frobInner_comm]; exact frobInner_centered_one hd v j
  have hcd : c * c * (d : ℝ) = c := by
    simp only [c]; field_simp
  rw [gramMatrix_apply, ← frobInner_vecMulVec_self, hv i, hv j, frobInner_add_left,
    frobInner_add_right, frobInner_add_right, frobInner_smul_left, frobInner_smul_left,
    frobInner_smul_right, frobInner_smul_right, hXi, hXj, frobInner_one_one]
  simp only [centeredGram, Matrix.add_apply, Matrix.smul_apply, of_apply, vecMulVec_apply,
    smul_eq_mul]
  change _ = frobInner (X i) (X j) + _
  linear_combination hcd

/-- `A` is symmetric. -/
theorem centeredGram_isSymm (v : Fin m → Fin d → ℝ) : (centeredGram v).IsSymm :=
  IsSymm.ext fun i j => by simp only [centeredGram, of_apply, frobInner_comm]

/-! ### The explicit inverse of `M` (Lemma 2.18) -/

end EllipsoidFitting

end

/-! ## `gram_positive_rank_one_decomposition` -/

section

/-! # The actual Gram matrix has one positive rank-one update of its trace-free part

The matrix B below removes the sample-norm fluctuation direction from the
already centered Gram matrix. The identity for the original Gram matrix is
exact. No spectral confinement or positive lower bound for B is asserted.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GramRankOne

variable {d m : ℕ}

noncomputable def traceFreeGram (v : Fin m → Fin d → ℝ) : Mat m :=
  centeredGram v-(d : ℝ)⁻¹ • vecMulVec (eta v) (eta v)

noncomputable def sampleNormVector (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  (fun _ => 1)+eta v

theorem sampleNormVector_eq_constraint_one (v : Fin m → Fin d → ℝ) :
    sampleNormVector v=constraintMap v 1 := by
  ext i
  simp only [sampleNormVector,eta,Pi.add_apply,Pi.sub_apply,Pi.one_apply]
  ring

/-- The original Gram differs from B by a single positive rank-one term,
not by the indefinite three-term update from centeredGram. -/
theorem gramMatrix_eq_traceFreeGram_add_rankOne (hd : d≠0) (v : Fin m → Fin d → ℝ) :
    gramMatrix v=traceFreeGram v+(d : ℝ)⁻¹ •
      vecMulVec (sampleNormVector v) (sampleNormVector v) := by
  rw [gramMatrix_eq_centeredGram_add hd]
  ext i j
  simp only [traceFreeGram,sampleNormVector,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Matrix.of_apply,Pi.add_apply]
  ring

theorem traceFreeGram_isSymm (v : Fin m → Fin d → ℝ) : (traceFreeGram v).IsSymm := by
  apply (centeredGram_isSymm v).sub
  apply Matrix.IsSymm.smul
  exact Matrix.IsSymm.ext (fun i j => by simp [vecMulVec,mul_comm])

end EllipsoidFitting.Graph.GramRankOne

end
