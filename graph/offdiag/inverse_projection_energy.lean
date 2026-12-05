import graph.mp.inverse
import graph.trace.free
import linalg.psd
import graph.offdiag.graph_terminal_decay

/-!
# Inverse projection energy

This module collects the following parts, each in its own section:

- `window_inverse_lower_bound`: The actual full inverse is controlled by the offdiagonal lower edge
- `full_inverse_projection_identity`: The exact full-inverse correction to the offdiagonal inverse lift
- `inverse_projection_energy`
-/

/-! ## `window_inverse_lower_bound` -/

section

/-! # The actual full inverse is controlled by the offdiagonal lower edge

The exact diagonal feature corrections are positive semidefinite. Thus
the genuine offdiagonal MP event gives a uniform lower bound and inverse
norm for all three actual Gram matrices. No upper window for the full,
centered or trace-free Gram is inferred.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInverse

theorem spectrum_lower_of_LoewnerLB {n : ℕ} {A : Mat n} {c : ℝ}
    (hA : LoewnerLB A c) {x : ℝ} (hx : x∈spectrum ℝ A) : c ≤ x := by
  rw [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not,
    ←Matrix.exists_mulVec_eq_zero_iff] at hx
  obtain ⟨u,hu0,hu⟩:=hx
  have hAu : A*ᵥu=x • u:=by
    rw [Matrix.sub_mulVec,Algebra.algebraMap_eq_smul_one,Matrix.smul_mulVec,
      Matrix.one_mulVec,sub_eq_zero] at hu
    exact hu.symm
  have hquad:=hA.2 u
  rw [hAu,dotProduct_smul,smul_eq_mul] at hquad
  have hpos : 0 < u ⬝ᵥu:=
    lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg u)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hu0))
  exact le_of_mul_le_mul_right hquad hpos

theorem LoewnerLB_add_posSemidef {n : ℕ} {A P : Mat n} {c : ℝ}
    (hA : LoewnerLB A c) (hP : P.PosSemidef) : LoewnerLB (A+P) c := by
  obtain ⟨hs,hq⟩:=posSemidef_iff_real.mp hP
  refine ⟨hA.1.add hs,fun x=>?_⟩
  rw [Matrix.add_mulVec,dotProduct_add]
  exact (hA.2 x).trans (le_add_of_nonneg_right (hq x))

theorem isUnit_det_of_LoewnerLB {n : ℕ} {A : Mat n} {c : ℝ}
    (hA : LoewnerLB A c) (hc : 0 < c) : IsUnit A.det:=
  isUnit_det_of_spectrum_lower_bound hc (fun _ hx=>spectrum_lower_of_LoewnerLB hA hx)

theorem norm_inverse_le_of_LoewnerLB {n : ℕ} {A : Mat n} {c : ℝ}
    (hA : LoewnerLB A c) (hc : 0 < c) : ‖A⁻¹‖ ≤ c⁻¹ := by
  have hu:=isUnit_det_of_LoewnerLB hA hc
  have h:=norm_polynomial_sub_inverse_le hA.1 hu (0 : ℝ[X]) (inv_nonneg.mpr hc.le)
    (fun x hx=>by
      have hcx:=spectrum_lower_of_LoewnerLB hA hx
      have hx0 : 0 < x:=hc.trans_le hcx
      simpa only [Polynomial.eval_zero,zero_sub,abs_neg,abs_of_pos (inv_pos.mpr hx0)] using
        inv_anti₀ hc hcx)
  simpa only [map_zero,zero_sub,norm_neg] using h

end EllipsoidFitting.Graph.MPInverse
namespace EllipsoidFitting.Graph.GramRankOne
open CompressedLiftGram MPInverse

variable {d m : ℕ}

theorem offdiagGram_loewnerLB_of_mp_window (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) : LoewnerLB (offdiagGram v) (1/100) := by
  let R:=2*Real.sqrt γ*(1001/1000 : ℝ)
  have hR : 0 ≤ R:=by dsimp [R];positivity
  have hgap : (1/100 : ℝ) ≤ 1+γ-R:=
    mp_window_lower_bound hγ hγ1 (by
      rw [show 1+γ-R-(1+γ) = -R by ring,abs_neg,abs_of_nonneg hR])
  refine ⟨offdiagGram_isSymm v,fun x=>?_⟩
  have hquad : -((R : ℝ)*(x ⬝ᵥx)) ≤ x ⬝ᵥ((offdiagGram v-(1+γ) • (1 : Mat m))*ᵥx):=
    (abs_le.mp (hG.2 x)).1
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul] at hquad
  have hx : 0 ≤ x ⬝ᵥx:=by simpa using dotProduct_star_self_nonneg x
  have hh:=mul_le_mul_of_nonneg_right hgap hx
  nlinarith only [hquad,hh]

theorem diagonalFeatureGram_posSemidef (v : Fin m → Fin d → ℝ) :
    (diagonalFeatureGram v).PosSemidef := by
  let F : Matrix (Fin m) (Fin d) ℝ:=fun i a=>(v i a)^2
  have hF : diagonalFeatureGram v=F*Fᴴ:=by
    ext i j
    change (∑ a,(v i a)^2*(v j a)^2)=∑ a,(v i a)^2*star ((v j a)^2)
    simp only [star_trivial]
  rw [hF]
  exact Matrix.posSemidef_self_mul_conjTranspose F

theorem gramMatrix_loewnerLB_of_offdiag_window
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) : LoewnerLB (gramMatrix v) (1/100) := by
  rw [←offdiagGram_add_diagonalFeatureGram]
  exact LoewnerLB_add_posSemidef (offdiagGram_loewnerLB_of_mp_window v hγ hγ1 hG)
    (diagonalFeatureGram_posSemidef v)

theorem gramMatrix_inverse_of_offdiag_window
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    IsUnit (gramMatrix v).det ∧ ‖(gramMatrix v)⁻¹‖ ≤ 100 := by
  have h:=gramMatrix_loewnerLB_of_offdiag_window v hγ hγ1 hG
  exact ⟨isUnit_det_of_LoewnerLB h (by norm_num),by
    simpa using norm_inverse_le_of_LoewnerLB h (by norm_num)⟩

end EllipsoidFitting.Graph.GramRankOne

end

/-! ## `full_inverse_projection_identity` -/

section

/-! # The exact full-inverse correction to the offdiagonal inverse lift

The discrepancy is the projection of one literal diagonal lift through
projPerp. This identity requires only the actual two inverses; on the
true offdiagonal MP event both are justified by the lower-edge bridge.
No full or trace-free upper window or small diagonal error is asserted.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse

variable {d m : ℕ}

noncomputable def offdiagInverseProjection (v : Fin m → Fin d → ℝ) : Mat d →ₗ[ℝ] Mat d:=
  (offdiagLift v).comp ((Matrix.mulVecLin (offdiagGram v)⁻¹).comp (constraintMap v))

noncomputable def offdiagInverseLiftDiagonal (v : Fin m → Fin d → ℝ) (H : Mat d) : Mat d:=
  diagonalPart (liftMap v ((offdiagGram v)⁻¹*ᵥconstraintMap v H))

theorem offdiagInverseProjection_constraintMap (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (H : Mat d) :
    constraintMap v (offdiagInverseProjection v H)=constraintMap v H := by
  change constraintMap v (offdiagLift v ((offdiagGram v)⁻¹*ᵥconstraintMap v H))=_
  rw [constraintMap_offdiagLift,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hG,
    Matrix.one_mulVec]

theorem offdiagInverseProjection_full_projection (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (H : Mat d) :
    projS v (offdiagInverseProjection v H)=projS v H := by
  rw [projS_apply,offdiagInverseProjection_constraintMap v hG,projS_apply]

theorem offdiagInverseProjection_add_diagonal (v : Fin m → Fin d → ℝ) (H : Mat d) :
    offdiagInverseProjection v H+offdiagInverseLiftDiagonal v H=
      liftMap v ((offdiagGram v)⁻¹*ᵥconstraintMap v H) := by
  change offdiagProjection d (liftMap v ((offdiagGram v)⁻¹*ᵥconstraintMap v H))+
    (liftMap v ((offdiagGram v)⁻¹*ᵥconstraintMap v H)-
      offdiagProjection d (liftMap v ((offdiagGram v)⁻¹*ᵥconstraintMap v H)))=_
  abel

theorem projS_sub_offdiagInverseProjection (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det) (H : Mat d) :
    projS v H-offdiagInverseProjection v H=projPerp v (offdiagInverseLiftDiagonal v H) := by
  have h:=congrArg (projS v) (offdiagInverseProjection_add_diagonal v H)
  rw [map_add,offdiagInverseProjection_full_projection v hG,projS_liftMap v hM] at h
  rw [←offdiagInverseProjection_add_diagonal v H] at h
  have heq : projS v H=offdiagInverseProjection v H+offdiagInverseLiftDiagonal v H-
      projS v (offdiagInverseLiftDiagonal v H):=eq_sub_iff_add_eq.mpr h
  rw [heq,projPerp_apply]
  abel

theorem corrPrimal_eq_offdiag_inverse_and_diagonal (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (γ : ℝ) (H : Mat d) :
    corrPrimal v γ H=(1-γ)⁻¹ • (γ • H-offdiagInverseProjection v H-
      projPerp v (offdiagInverseLiftDiagonal v H)) := by
  have h:=projS_sub_offdiagInverseProjection v hG hM H
  have heq : projS v H=offdiagInverseProjection v H+
      projPerp v (offdiagInverseLiftDiagonal v H):=by
    rw [←h]
    abel
  simp only [corrPrimal,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply]
  rw [heq]
  module

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `inverse_projection_energy` -/

section

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne
variable {d m : ℕ}

/-- The true inverse lift on a zero-diagonal input is an orthogonal
projection for Frobenius energy. This does not assert operator-norm contraction. -/
theorem offdiagInverseProjection_frob_le (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (H : Mat d)
    (hH : offdiagProjection d H=H) :
    frobInner (offdiagInverseProjection v H) (offdiagInverseProjection v H) ≤
      frobInner H H := by
  let w := (offdiagGram v)⁻¹*ᵥconstraintMap v H
  have ha : frobInner (offdiagLift v w) H=w ⬝ᵥconstraintMap v H := by
    calc
      _ = frobInner (liftMap v w) (offdiagProjection d H) := frob_offdiagProjection _ _
      _ = frobInner (liftMap v w) H := congrArg (frobInner (liftMap v w)) hH
      _ = _ := frobInner_liftMap_left v w H
  have hs : frobInner (offdiagLift v w) (offdiagLift v w)=
      frobInner (offdiagLift v w) H := by
    rw [frobInner_offdiagLift_self,ha]
    dsimp only [w]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec]
  have hc := frobInner_sq_le_self_mul_self (offdiagLift v w) H
  rw [←hs] at hc
  have hn := frobInner_self_nonneg (offdiagLift v w)
  change frobInner (offdiagLift v w) (offdiagLift v w) ≤ frobInner H H
  by_cases hz : frobInner (offdiagLift v w) (offdiagLift v w)=0
  · rw [hz]
    exact frobInner_self_nonneg H
  · have hp := lt_of_le_of_ne hn (Ne.symm hz)
    exact le_of_mul_le_mul_left (by simpa only [pow_two] using hc) hp

end EllipsoidFitting.Graph.CompressedLiftGram

end
