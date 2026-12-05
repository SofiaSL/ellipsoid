import graph.vertical.initial.derivative.source_moment
import graph.horizontal.initial_collision_decomposition

/-!
# Divergence

This module collects the following parts, each in its own section:

- `divergence_moment`
- `divergence_source`
- `divergence_source_high`
-/

/-! ## `divergence_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  HomogeneousSourceSlices HorizontalSpaceSupport UsedBoundaryMoments CompressedLiftGram
variable {d m Dv T : ℕ}

/-- Contract the complete source gradient before applying the row divergence.
The two original matrix-boundary orientations both remain. -/
noncomputable def initialBoundaryGradient
    (K : Fin d×Fin d→ SamplePoly d m) (r : Fin m) (i : Fin d) : SamplePoly d m :=
  ∑j : Fin d, (MvPolynomial.pderiv (r,j) (K (i,j))+
    MvPolynomial.pderiv (r,j) (K (j,i)))

noncomputable def initialDerivativeDivergenceField (K : Fin d×Fin d→ SamplePoly d m) :
    (Fin m×Fin d) → (Fin m×PUnit.{1}) → SamplePoly d m :=
  rowField (fun r i _ => initialBoundaryGradient K r i)

theorem initialDerivativeCoordinatesPolynomial_eq_divergence
    (K : Fin d×Fin d→ SamplePoly d m) (r : Fin m) :
    initialDerivativeCoordinatesPolynomial K r =
      (d : ℝ)⁻¹ • divergencePolynomial d (initialDerivativeDivergenceField K) (r,PUnit.unit) := by
  simp only [initialDerivativeCoordinatesPolynomial,initialDerivativeDivergenceField,
    rowField_divergence,initialBoundaryGradient,map_sum,map_add,Fintype.sum_prod_type,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j : Fin d =>
    creationOperator d (r,i) (MvPolynomial.pderiv (r,j) (K (j,i))))]

private theorem selected_gradient_energy_le (K : Fin d×Fin d→ SamplePoly d m)
    (pick : Fin d×Fin d→ Fin d) (v : Fin m→ Fin d→ℝ) :
    (∑r : Fin m,∑i : Fin d,∑j : Fin d,
      (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,pick (i,j)) (K (i,j))))^2) ≤
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) (gradientEnergyPolynomial K) := by
  calc
    _ = ∑i : Fin d,∑j : Fin d,∑r : Fin m,
        (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,pick (i,j)) (K (i,j))))^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑i : Fin d,∑j : Fin d,∑r : Fin m,∑a : Fin d,
        (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,a) (K (i,j))))^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro r _
      exact Finset.single_le_sum (fun a _ => sq_nonneg
        (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,a) (K (i,j)))))
        (Finset.mem_univ (pick (i,j)))
    _ = _ := by simp only [gradientEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type]

/-- A single physical-index contraction costs d. No copy of the source
is introduced for every receiver row. -/
theorem initialDerivativeDivergenceField_energy_le
    (K : Fin d×Fin d→ SamplePoly d m) (v : Fin m→ Fin d→ℝ) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (fieldEnergyPolynomial (initialDerivativeDivergenceField K)) ≤
      4*(d : ℝ)*MvPolynomial.eval (fun rc=>v rc.1 rc.2) (gradientEnergyPolynomial K) := by
  let a (r : Fin m) (i j : Fin d) : ℝ :=
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,j) (K (i,j)))
  let b (r : Fin m) (i j : Fin d) : ℝ :=
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,j) (K (j,i)))
  have hpoint (r : Fin m) (i : Fin d) :
      (∑j : Fin d,(a r i j+b r i j))^2 ≤
        2*(d : ℝ)*(∑j : Fin d,((a r i j)^2+(b r i j)^2)) := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun j => a r i j+b r i j) (fun _ => (1 : ℝ))
    have hh : (∑j : Fin d,(a r i j+b r i j)^2) ≤
        2*(∑j : Fin d,((a r i j)^2+(b r i j)^2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_nonneg (a r i j-b r i j)]
    have hc' : (∑j : Fin d,(a r i j+b r i j))^2 ≤
        (d : ℝ)*(∑j : Fin d,(a r i j+b r i j)^2) := by
      simpa only [mul_one,one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_comm] using hc
    exact hc'.trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)).trans_eq (by ring))
  have ha := selected_gradient_energy_le K Prod.snd v
  have hb := selected_gradient_energy_le K Prod.fst v
  have hb' : (∑r : Fin m,∑i : Fin d,∑j : Fin d,(b r i j)^2) ≤
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) (gradientEnergyPolynomial K) := by
    calc
      _ = ∑r : Fin m,∑i : Fin d,∑j : Fin d,
          (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,i) (K (i,j))))^2 := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]
      _ ≤ _ := hb
  simp only [initialDerivativeDivergenceField,rowField_energy,map_sum,map_pow,
    Fintype.sum_unique,initialBoundaryGradient,map_add]
  change (∑r : Fin m,∑i : Fin d,(∑j : Fin d,(a r i j+b r i j))^2) ≤ _
  calc
    _ ≤ ∑r : Fin m,∑i : Fin d,2*(d : ℝ)*(∑j : Fin d,((a r i j)^2+(b r i j)^2)) :=
      Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ => hpoint r i))
    _ = 2*(d : ℝ)*((∑r : Fin m,∑i : Fin d,∑j : Fin d,(a r i j)^2)+
        (∑r : Fin m,∑i : Fin d,∑j : Fin d,(b r i j)^2)) := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    _ ≤ 2*(d : ℝ)*(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (gradientEnergyPolynomial K)+
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) (gradientEnergyPolynomial K)) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hb') (by positivity)
    _ = _ := by ring

/-- The actual derivative-coordinate vector is a row divergence. Its
moment loses one inverse dimension relative to the source Hilbert moment,
with no factor in the number of sample rows. -/
theorem initialDerivativeCoordinatesPolynomial_moment_le_divergence
    (hd : 0< d) (D : ℕ) (K : Fin d×Fin d→ SamplePoly d m)
    (hK : ∀ij,K ij∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (initialDerivativeCoordinatesPolynomial K)^q) ≤
      (128*(q : ℝ)*(D+1 : ℝ)^2/d)^q *
        expectation d m (hilbertEnergyPolynomial K^q) := by
  let F := initialDerivativeDivergenceField K
  have hF : ∀p rb,F p rb∈chaosSubmodule d (D-1) := by
    apply rowField_mem_chaos
    intro r i u
    apply Submodule.sum_mem
    intro j _
    exact Submodule.add_mem _ (pderiv_mem_chaosSubmodule d D _ (hK (i,j)) _)
      (pderiv_mem_chaosSubmodule d D _ (hK (j,i)) _)
  have he : expectation d m (fieldEnergyPolynomial F^q) ≤
      (4*(d : ℝ))^q*expectation d m (gradientEnergyPolynomial K^q) := by
    calc
      _ ≤ expectation d m ((4*(d : ℝ))^q • (gradientEnergyPolynomial K^q)) := by
        apply integral_mono (integrable_eval _) (integrable_eval _)
        intro v
        simp only [map_pow,MvPolynomial.smul_eval,←mul_pow]
        exact pow_le_pow_left₀ (by simp only [fieldEnergyPolynomial,map_sum,map_pow]; positivity)
          (initialDerivativeDivergenceField_energy_le K v) q
      _ = _ := by rw [map_smul]; rfl
  have hg := he.trans (mul_le_mul_of_nonneg_left
    (gradient_chaos_moment_le hd D K hK q) (by positivity))
  have hc := divergence_chaos_moment_le (D-1) F hF q
  have hdegree : (D-1+1 : ℕ) ≤ D+1 := by omega
  have hn : 0≤ expectation d m (fieldEnergyPolynomial F^q) := by
    apply expectation_nonneg
    intro v
    simp only [map_pow,fieldEnergyPolynomial,map_sum,map_pow]
    positivity
  have hc' : expectation d m (divergenceEnergyPolynomial d F^q) ≤
      (8*(q : ℝ)*(D+1 : ℝ)/d)^q*expectation d m (fieldEnergyPolynomial F^q) := by
    apply hc.trans
    apply mul_le_mul_of_nonneg_right _ hn
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdegree) (by positivity)
  have hh := hc'.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hidentity : hilbertEnergyPolynomial (initialDerivativeCoordinatesPolynomial K)=
      ((d : ℝ)⁻¹)^2 • divergenceEnergyPolynomial d F := by
    simp only [hilbertEnergyPolynomial,initialDerivativeCoordinatesPolynomial_eq_divergence,
      divergenceEnergyPolynomial,Fintype.sum_prod_type,Fintype.sum_unique,
      ←Finset.smul_sum,_root_.smul_pow]
    rfl
  rw [hidentity]
  have hscale : expectation d m ((((d : ℝ)⁻¹)^2 • divergenceEnergyPolynomial d F)^q)=
      (((d : ℝ)⁻¹)^2)^q*expectation d m (divergenceEnergyPolynomial d F^q) := by
    simp only [_root_.smul_pow,map_smul,smul_eq_mul]
  rw [hscale]
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq
  have hdR : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [←mul_assoc,←mul_assoc,←mul_assoc,←mul_pow,←mul_pow,←mul_pow]
  congr 2
  field_simp [hdR]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
