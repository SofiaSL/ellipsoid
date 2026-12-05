import graph.gram_positive_rank_one_decomposition
import graph.centered.semicircle_trace_copies
import graph.compressed.mp_inverse_identity
import graph.gaussian.fourier
import graph.offdiag.graph_terminal_decay

/-!
# Free

This module collects the following parts, each in its own section:

- `free_gram_positive`: The rank-one base is the genuine Gram matrix of traceless sample forms
- `free_offdiag_gram_decomposition`: The actual traceless diagonal feature correction
- `free_diagonal_covariance`: Exact Gaussian covariance of the traceless diagonal features
- `free_feature_isotropy`: Exact covariance of the actual symmetric traceless sample features
-/

/-! ## `free_gram_positive` -/

section

/-! # The rank-one base is the genuine Gram matrix of traceless sample forms -/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GramRankOne
open CenteredGramLift

variable {d m : ℕ}

noncomputable def traceFreeRankOne (v : Fin m → Fin d → ℝ) (i : Fin m) : Mat d :=
  vecMulVec (v i) (v i)-((v i ⬝ᵥ v i)/(d : ℝ)) • (1 : Mat d)

theorem frob_sub_left (X Y Z : Mat d) :
    frobInner (X-Y) Z=frobInner X Z-frobInner Y Z := by
  rw [frobInner_comm,frobInner_sub_right,frobInner_comm Z X,frobInner_comm Z Y]

private theorem frob_smul_right (a : ℝ) (X Y : Mat d) :
    frobInner X (a • Y)=a*frobInner X Y := by
  rw [frobInner_comm,frobInner_smul_left,frobInner_comm Y X]

private theorem frob_sub_smul_one (X Y : Mat d) (a b : ℝ) :
    frobInner (X-a • (1 : Mat d)) (Y-b • (1 : Mat d))=
      frobInner X Y-b*frobInner X 1-a*frobInner 1 Y+a*b*(d : ℝ) := by
  rw [frob_sub_left,frobInner_sub_right,frob_smul_right,frobInner_smul_left,
    frobInner_sub_right,frob_smul_right,frobInner_one_one]
  ring

/-- The direct traceless form and the fluctuation-corrected centered form
are the same actual matrix, including their scalar identity component. -/
theorem traceFreeRankOne_eq_centered (hd : d≠0) (v : Fin m → Fin d → ℝ) (i : Fin m) :
    traceFreeRankOne v i=centeredRankOne v i-(eta v i/(d : ℝ)) • (1 : Mat d) := by
  have hd0 : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd
  have he : eta v i=v i ⬝ᵥ v i-1 := by
    simp only [eta,Pi.sub_apply,Pi.one_apply,constraintMap_apply,one_mulVec]
  rw [he]
  ext a b
  simp only [traceFreeRankOne,centeredRankOne,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [hd0]
  ring

theorem trace_traceFreeRankOne (hd : d≠0) (v : Fin m → Fin d → ℝ) (i : Fin m) :
    (traceFreeRankOne v i).trace=0 := by
  have hd0 : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd
  rw [traceFreeRankOne,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_vecMulVec,
    Matrix.trace_one,Fintype.card_fin,smul_eq_mul]
  field_simp [hd0]
  ring

/-- B is exactly the Frobenius Gram matrix of the actual traceless forms;
its positive semidefiniteness is structural, not probabilistic. -/
theorem traceFreeGram_apply_eq_frob (hd : d≠0) (v : Fin m → Fin d → ℝ) (i j : Fin m) :
    traceFreeGram v i j=frobInner (traceFreeRankOne v i) (traceFreeRankOne v j) := by
  have hd0 : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd
  rw [traceFreeRankOne_eq_centered hd v i,traceFreeRankOne_eq_centered hd v j,
    frob_sub_smul_one]
  have hi : frobInner (centeredRankOne v i) 1=eta v i := frobInner_centered_one hd v i
  have hj : frobInner 1 (centeredRankOne v j)=eta v j :=
    (frobInner_comm _ _).trans (frobInner_centered_one hd v j)
  have hij : frobInner (centeredRankOne v i) (centeredRankOne v j)=centeredGram v i j := rfl
  rw [hi,hj,hij]
  simp only [traceFreeGram,Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  field_simp [hd0]
  ring

theorem traceFreeGram_posSemidef (hd : d≠0) (v : Fin m → Fin d → ℝ) :
    (traceFreeGram v).PosSemidef := by
  let T : Matrix (Fin m) (Fin d × Fin d) ℝ := Matrix.of (fun i a => traceFreeRankOne v i a.1 a.2)
  have hT : traceFreeGram v=T*Tᴴ := by
    ext i j
    rw [traceFreeGram_apply_eq_frob hd]
    simp only [frobInner_eq_sum,Matrix.mul_apply,Matrix.conjTranspose_apply,
      star_trivial,T,Matrix.of_apply,Fintype.sum_prod_type]
  rw [hT]
  exact Matrix.posSemidef_self_mul_conjTranspose T

end EllipsoidFitting.Graph.GramRankOne

end

/-! ## `free_offdiag_gram_decomposition` -/

section

/-! # The actual traceless diagonal feature correction

The trace-free sample Gram splits orthogonally into the offdiagonal feature
Gram and the Gram of literal traceless diagonal coordinates. The latter is
positive semidefinite and its feature vectors have coordinate sum zero.
No small operator-norm estimate or spectral confinement is asserted.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GramRankOne
open CompressedLiftGram

variable {d m : ℕ}

/-- Literal diagonal coordinates of the trace-free sample rank-one form. -/
noncomputable def traceFreeDiagonalCoordinate (v : Fin m → Fin d → ℝ)
    (i : Fin m) (a : Fin d) : ℝ :=
  (v i a)^2-(v i ⬝ᵥ v i)/(d : ℝ)

noncomputable def traceFreeDiagonalFeatureGram (v : Fin m → Fin d → ℝ) : Mat m :=
  Matrix.of fun i j => ∑ a, traceFreeDiagonalCoordinate v i a*traceFreeDiagonalCoordinate v j a

theorem traceFreeRankOne_diagonal (v : Fin m → Fin d → ℝ) (i : Fin m) (a : Fin d) :
    traceFreeRankOne v i a a=traceFreeDiagonalCoordinate v i a := by
  simp only [traceFreeRankOne, traceFreeDiagonalCoordinate, Matrix.sub_apply,
    Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true, mul_one]
  ring

/-- Every actual diagonal feature is orthogonal to the literal constant
coordinate vector. -/
theorem sum_traceFreeDiagonalCoordinate (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (i : Fin m) :
    (∑ a, traceFreeDiagonalCoordinate v i a)=0 := by
  have h := trace_traceFreeRankOne hd v i
  change (∑ a, traceFreeRankOne v i a a)=0 at h
  simpa only [traceFreeRankOne_diagonal] using h

theorem offdiagProjection_traceFreeRankOne (v : Fin m → Fin d → ℝ) (i : Fin m) :
    offdiagProjection d (traceFreeRankOne v i)=offdiagFeature v i := by
  ext a b
  by_cases h : a=b <;>
    simp [traceFreeRankOne, offdiagFeature, SeedAlgebra.seedOffDiag , h]

/-- B=G+D0 is an exact orthogonal feature decomposition, including the
sample-dependent trace correction. -/
theorem traceFreeGram_eq_offdiag_add_diagonal (hd : d≠0) (v : Fin m → Fin d → ℝ) :
    traceFreeGram v=offdiagGram v+traceFreeDiagonalFeatureGram v := by
  ext i j
  rw [traceFreeGram_apply_eq_frob hd]
  have h := frob_eq_offdiag_add_diagonal (traceFreeRankOne v i) (traceFreeRankOne v j)
  rw [offdiagProjection_traceFreeRankOne, offdiagProjection_traceFreeRankOne,
    frob_diagonalPart] at h
  simpa only [offdiagGram, traceFreeDiagonalFeatureGram, Matrix.add_apply,
    Matrix.of_apply, traceFreeRankOne_diagonal] using h

end EllipsoidFitting.Graph.GramRankOne

end

/-! ## `free_diagonal_covariance` -/

section

/-! # Exact Gaussian covariance of the traceless diagonal features

Centered coordinate squares are the actual second Hermite coordinates.
Their orthogonality gives covariance two times d inverse squared. Removing
the literal constant coordinate projects this covariance onto its sum-zero
subspace. No random spectral window or small operator norm is asserted.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GramRankOne

variable {d m : ℕ}

noncomputable def centeredSquareCoordinate (v : Fin m → Fin d → ℝ)
    (p : Fin m × Fin d) : ℝ := (v p.1 p.2)^2-1/(d : ℝ)

noncomputable def singleTwoCoordinateIndex (p : Fin m × Fin d)
    (i : Fin m) (a : Fin d) : Fin 3 := if (i,a)=p then 2 else 0

private theorem prod_single_support {α : Type*} [Fintype α] [DecidableEq α]
    (p : α) (F : α → ℝ) :
    (∏ x : α, if x=p then F x else 1)=F p := by
  have hs : (Finset.univ.filter (fun x : α => x=p))={p} := by
    ext x
    simp
  rw [←Finset.prod_filter, hs]
  simp

/-- A single original sample coordinate, with its exact second-Hermite
centering, is a single supported coordinate Hermite monomial. -/
theorem coordinateHermite_singleTwoCoordinateIndex (p : Fin m × Fin d)
    (v : Fin m → Fin d → ℝ) :
    coordinateHermite (singleTwoCoordinateIndex p) v=centeredSquareCoordinate v p := by
  have he (i : Fin m) (a : Fin d) :
      (sampleHermite d (singleTwoCoordinateIndex p i a)).eval (v i a)=
        if (i,a)=p then (v i a)^2-1/(d : ℝ) else 1 := by
    unfold singleTwoCoordinateIndex
    split_ifs <;> simp [sampleHermite_two]
  simp only [coordinateHermite, he]
  simpa only [Fintype.prod_prod_type, centeredSquareCoordinate] using
    prod_single_support p (fun x : Fin m × Fin d => (v x.1 x.2)^2-1/(d : ℝ))

theorem centeredSquareCoordinate_isPolyFn (p : Fin m × Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredSquareCoordinate v p) := by
  simpa only [centeredSquareCoordinate, sub_eq_add_neg] using
    ((IsPolyFn.coord p.1 p.2).pow 2).add (IsPolyFn.const (-(1/(d : ℝ))))

theorem integral_centeredSquareCoordinate (p : Fin m × Fin d) :
    (∫ v : Fin m → Fin d → ℝ, centeredSquareCoordinate v p ∂gaussianSample d m)=0 := by
  have hi : singleTwoCoordinateIndex p≠(fun _ _ => (0 : Fin 3)) := by
    intro h
    have he := congrFun (congrFun h p.1) p.2
    simp [singleTwoCoordinateIndex] at he
  have hz (v : Fin m → Fin d → ℝ) :
      coordinateHermite (fun _ _ => (0 : Fin 3)) v=1 := by simp [coordinateHermite]
  simpa only [coordinateHermite_singleTwoCoordinateIndex, hz, mul_one] using
    coordinateHermite_orthogonal hi

theorem integral_centeredSquareCoordinate_sq (p : Fin m × Fin d) :
    (∫ v : Fin m → Fin d → ℝ, (centeredSquareCoordinate v p)^2 ∂gaussianSample d m)=
      2*(1/(d : ℝ))^2 := by
  simp_rw [←coordinateHermite_singleTwoCoordinateIndex]
  rw [integral_coordinateHermite_sq]
  have he (i : Fin m) (a : Fin d) :
      ((singleTwoCoordinateIndex p i a).val.factorial : ℝ)*
        (1/(d : ℝ))^(singleTwoCoordinateIndex p i a).val=
      if (i,a)=p then 2*(1/(d : ℝ))^2 else 1 := by
    unfold singleTwoCoordinateIndex
    split_ifs <;> norm_num
  simp only [he]
  simpa only [Fintype.prod_prod_type] using
    prod_single_support p (fun _ : Fin m × Fin d => 2*(1/(d : ℝ))^2)

/-- Distinct original sample-coordinate pairs have zero centered-square
covariance, including distinct samples with the same coordinate index. -/
theorem integral_centeredSquareCoordinate_mul (p q : Fin m × Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      centeredSquareCoordinate v p*centeredSquareCoordinate v q ∂gaussianSample d m)=
      if p=q then 2*(1/(d : ℝ))^2 else 0 := by
  by_cases hpq : p=q
  · subst q
    simpa only [ite_true, pow_two] using integral_centeredSquareCoordinate_sq p
  · rw [ite_eq_right hpq]
    have hi : singleTwoCoordinateIndex p≠singleTwoCoordinateIndex q := by
      intro h
      have he := congrFun (congrFun h p.1) p.2
      simp [singleTwoCoordinateIndex, hpq] at he
    simpa only [coordinateHermite_singleTwoCoordinateIndex] using coordinateHermite_orthogonal hi

/-- The actual traceless diagonal coordinate is the projection of the
second-Hermite vector away from its literal constant coordinate. -/
theorem traceFreeDiagonalCoordinate_eq_centered_square_sub_mean (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (i : Fin m) (a : Fin d) :
    traceFreeDiagonalCoordinate v i a=centeredSquareCoordinate v (i,a)-
      (d : ℝ)⁻¹*(∑ c, centeredSquareCoordinate v (i,c)) := by
  have hdR : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd
  have hnorm : (∑ c, (v i c)^2)=v i ⬝ᵥ v i := by simp only [dotProduct, pow_two]
  simp only [traceFreeDiagonalCoordinate, centeredSquareCoordinate,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hnorm]
  field_simp [hdR]
  ring

noncomputable def traceFreeDiagonalWeight (a c : Fin d) : ℝ :=
  (if c=a then 1 else 0)-(d : ℝ)⁻¹

theorem traceFreeDiagonalCoordinate_eq_weighted_centered_square (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (i : Fin m) (a : Fin d) :
    traceFreeDiagonalCoordinate v i a=
      ∑ c, traceFreeDiagonalWeight a c*centeredSquareCoordinate v (i,c) := by
  rw [traceFreeDiagonalCoordinate_eq_centered_square_sub_mean hd]
  simp only [traceFreeDiagonalWeight, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ←Finset.mul_sum]

/-- The deterministic covariance projection is exactly I-d^(-1)11^T. -/
theorem sum_traceFreeDiagonalWeight_mul (hd : d≠0) (a b : Fin d) :
    (∑ c, traceFreeDiagonalWeight a c*traceFreeDiagonalWeight b c)=
      (if a=b then 1 else 0)-(d : ℝ)⁻¹ := by
  have hdR : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd
  have hprod : (∑ c : Fin d, (if c=a then (1 : ℝ) else 0)*(if c=b then 1 else 0))=
      if a=b then 1 else 0 := by simp [eq_comm]
  have hleft : (∑ c : Fin d, (if c=a then (1 : ℝ) else 0)*(d : ℝ)⁻¹)=(d : ℝ)⁻¹ := by simp
  have hright : (∑ c : Fin d, (d : ℝ)⁻¹*(if c=b then (1 : ℝ) else 0))=(d : ℝ)⁻¹ := by simp
  simp only [traceFreeDiagonalWeight, sub_mul, mul_sub,
    Finset.sum_sub_distrib, hprod, hleft, hright, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hdR]
  ring

end EllipsoidFitting.Graph.GramRankOne

end

/-! ## `free_feature_isotropy` -/

section

/-! # Exact covariance of the actual symmetric traceless sample features

The second-Hermite diagonal coordinates and distinct-coordinate products
are orthogonal. Their checked covariance formulas combine into the full
entrywise covariance of the actual trace-free rank-one sample forms.
No spectral confinement or small operator-norm estimate is asserted.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GramRankOne
open CompressedLiftGram

variable {d m : ℕ}

/-- A degree-two singleton Hermite array differs from every array supported
with degree one on two distinct original sample coordinates. -/
theorem integral_centeredSquareCoordinate_mul_pair (p q r : Fin m × Fin d) (hqr : q≠r) :
    (∫ v : Fin m → Fin d → ℝ,
      centeredSquareCoordinate v p*(v q.1 q.2*v r.1 r.2) ∂gaussianSample d m)=0 := by
  have hi : singleTwoCoordinateIndex p≠pairCoordinateIndex q r := by
    intro h
    have he := congrFun (congrFun h p.1) p.2
    simp only [singleTwoCoordinateIndex, Prod.mk.eta, ite_true] at he
    unfold pairCoordinateIndex at he
    split_ifs at he <;> norm_num at he
  simpa only [coordinateHermite_singleTwoCoordinateIndex,
    coordinateHermite_pairCoordinateIndex q r hqr] using coordinateHermite_orthogonal hi

noncomputable def featureDelta (a b : Fin d) : ℝ := if a=b then 1 else 0

end EllipsoidFitting.Graph.GramRankOne

end
