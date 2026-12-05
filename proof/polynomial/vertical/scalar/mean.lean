import graph.polynomial.vertical.wrap_hessian
import proof.polynomial.vertical.derivative
import graph.vertical.initial.boundary.gradient
import proof.polynomial.vertical.projected.split
import proof.polynomial.vertical.feedback
import proof.polynomial.vertical.column.response

/-!
# Mean

This module collects the following parts, each in its own section:

- `hessian`: Orthogonality of the terminal row Hessians of quartic graph fields
- `mean`: The nonconstant MP part of the direct scalar receiver
-/

/-! ## `hessian` -/

section

/-! # Orthogonality of the terminal row Hessians of quartic graph fields -/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP
  RemainingScaffold.VerticalLong.SingleHitDefect
variable {d m : ℕ}

/-- A derivative in another sample row commutes with the row number operator. -/
theorem pderiv_other_rowNumber (r s : Fin m) (hrs : r≠s) (a : Fin d) (P : SamplePoly d m) :
    MvPolynomial.pderiv (s,a) (rowNumberOperator r P)=
      rowNumberOperator r (MvPolynomial.pderiv (s,a) P) := by
  unfold rowNumberOperator
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hba : (r,b)≠(s,a) := fun h => hrs (congrArg Prod.fst h)
  rw [map_sub,Derivation.map_smul,MvPolynomial.pderiv_mul,
    pderiv_comm (s,a) (r,b) P,pderiv_comm (s,a) (r,b) (MvPolynomial.pderiv (r,b) P),
    pderiv_comm (s,a) (r,b) P,MvPolynomial.pderiv_X]
  simp [hba]

private theorem framed_rowNumber_twice (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (r : Fin m) (a b : Fin d) :
    rowNumberOperator r (rowNumberOperator r (framedPolynomial d m H a b))=
      (4:ℝ) • rowNumberOperator r (framedPolynomial d m H a b) := by
  have h := signedOccupiedSourceMatrix_row_degree H hrow r a b
  rw [signedOccupiedSourceMatrix_eq_quarter_rowNumber H hrow r] at h
  simp only [Matrix.smul_apply,rowNumberPolyMatrix_apply,rowNumberOperator_smul] at h
  linear_combination (norm:=module) (4:ℝ) • h

private theorem framed_self_hessian_degree (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (r : Fin m) :
    rowNumberOperator r (sourceDoubleDerivativeRow r (framedPolynomial d m H))=
      (2:ℝ) • sourceDoubleDerivativeRow r (framedPolynomial d m H) := by
  have ha (a b : Fin d) :
      rowNumberOperator r (MvPolynomial.pderiv (r,b) (framedPolynomial d m H a b))=
        (3:ℝ) • MvPolynomial.pderiv (r,b) (framedPolynomial d m H a b) := by
    have hz := freshSourceLinear_framed_derivative_zero (d:=d) H hrow r b a b
    rw [freshSourceLinear_framed_eq_source_sub_occupied H hrow r,Matrix.sub_apply,map_sub] at hz
    rw [sub_eq_zero.mp hz]
    simpa only [show (4:ℝ)-1=3 by norm_num] using
      rowNumber_pderiv_eigenvector r _ 4 (signedOccupiedSourceMatrix_row_degree H hrow r a b) b
  simp only [sourceDoubleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk,rowNumberOperator_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simpa only [show (3:ℝ)-1=2 by norm_num] using
    rowNumber_pderiv_eigenvector r _ 3 (ha a b) a

private theorem framed_other_hessian_degrees (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (r s : Fin m) (hrs : r≠s) :
    let Y := sourceDoubleDerivativeRow s (framedPolynomial d m H)
    rowNumberOperator r (rowNumberOperator r Y)=(4:ℝ) • rowNumberOperator r Y := by
  intro Y
  simp only [Y,sourceDoubleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk,rowNumberOperator_sum,
    ←pderiv_other_rowNumber r s hrs,framed_rowNumber_twice H hrow,Derivation.map_smul,Finset.smul_sum]

/-- Different terminal Hessians have Gaussian inner product zero. In the
first receiver row the first field has degree two and the second has degrees zero and four. -/
theorem framed_hessian_orthogonal (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (r s : Fin m) (hrs : r≠s) :
    expectation d m (sourceDoubleDerivativeRow r (framedPolynomial d m H)*
      sourceDoubleDerivativeRow s (framedPolynomial d m H))=0 := by
  let X := sourceDoubleDerivativeRow r (framedPolynomial d m H)
  let Y := sourceDoubleDerivativeRow s (framedPolynomial d m H)
  have hx : rowNumberOperator r X=(2:ℝ) • X := framed_self_hessian_degree H hrow r
  have hy : rowNumberOperator r (rowNumberOperator r Y)=(4:ℝ) • rowNumberOperator r Y :=
    framed_other_hessian_degrees H hrow r s hrs
  have h1 := expectation_rowNumber_mul r X Y
  have h2 := expectation_rowNumber_mul r X (rowNumberOperator r Y)
  rw [hx,smul_mul_assoc,map_smul] at h1
  rw [hx,smul_mul_assoc,map_smul,hy,mul_smul_comm,map_smul] at h2
  simp only [smul_eq_mul] at h1 h2
  change expectation d m (X*Y)=0
  linarith only [h1,h2]

theorem framed_hessian_sum_energy (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows) :
    expectation d m ((∑r,sourceDoubleDerivativeRow r (framedPolynomial d m H))^2)=
      ∑r,expectation d m ((sourceDoubleDerivativeRow r (framedPolynomial d m H))^2) := by
  let X (r : Fin m) := sourceDoubleDerivativeRow r (framedPolynomial d m H)
  change expectation d m ((∑r,X r)^2)=∑r,expectation d m ((X r)^2)
  rw [pow_two,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum,map_sum,pow_two]
  exact Finset.sum_eq_single r (fun s _ hsr => framed_hessian_orthogonal H hrow r s hsr.symm) (by simp)

private theorem compressed_hessians_le (K : PolyMat (Fin m × Fin d) d) (v : Fin m → Fin d → ℝ) :
    let F := fun ij : Fin d × Fin d => K ij.1 ij.2
    let ev := MvPolynomial.eval (fun rc : Fin m × Fin d => v rc.1 rc.2)
    (∑r, (ev (sourceDoubleDerivativeRow r K))^2) ≤
      (d:ℝ)^2*ev (hilbertEnergyPolynomial (gradientFamily (gradientFamily F))) := by
  intro F ev
  let g (z : Fin m × (Fin d × Fin d)) := ev (MvPolynomial.pderiv (z.1,z.2.1)
    (MvPolynomial.pderiv (z.1,z.2.2) (F z.2)))
  have hcs (r : Fin m) : (ev (sourceDoubleDerivativeRow r K))^2 ≤
      (d:ℝ)^2*∑ij : Fin d × Fin d,(g (r,ij))^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d)) (fun ij => g (r,ij)) (fun _ => (1:ℝ))
    rw [mul_comm ((d:ℝ)^2)]
    simpa only [g,F,ev,sourceDoubleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk,map_sum,
      mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,mul_one,pow_two,Fintype.sum_prod_type] using h
  let emb : (Fin m × (Fin d × Fin d)) ↪ ((Fin m × Fin d) × ((Fin m × Fin d) × (Fin d × Fin d))) :=
    ⟨fun z => ((z.1,z.2.1),((z.1,z.2.2),z.2)),fun _ _ h => by
      exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.2) h)⟩
  let f := fun z => (ev (gradientFamily (gradientFamily F) z))^2
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map emb))
    (f:=f) (fun z _ _ => sq_nonneg _)
  rw [Finset.sum_map] at hh
  change (∑z : Fin m × (Fin d × Fin d),g z ^ 2) ≤ ∑z, f z at hh
  apply (Finset.sum_le_sum (fun r _ => hcs r)).trans
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [f,ev,hilbertEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type] using hh

/-- Summed terminal Hessians cost two global gradients and the two physical
coordinate sums. Orthogonality removes the otherwise spurious sample-count factor. -/
theorem framed_hessian_energy_le (hd : 0< d) (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (D : ℕ)
    (hK : ∀a b : Fin d,framedPolynomial d m H a b∈chaosSubmodule d D) :
    let K := framedPolynomial d m H
    let F := fun ij : Fin d × Fin d => K ij.1 ij.2
    expectation d m ((∑r,sourceDoubleDerivativeRow r K)^2) ≤
      (d:ℝ)^2*(4*(d:ℝ)*(D+1:ℝ))^2*expectation d m (hilbertEnergyPolynomial F) := by
  intro K F
  let G := gradientFamily F
  have hF (ij : Fin d × Fin d) : F ij∈chaosSubmodule d D := hK _ _
  have hG := gradientFamily_mem_chaos D F hF
  have hg := gradient_chaos_moment_le hd D F hF 1
  have hh := gradient_chaos_moment_le hd (D-1) G hG 1
  simp only [pow_one] at hg hh
  rw [←hilbertEnergy_gradientFamily] at hg hh
  have he : ∑r : Fin m,expectation d m ((sourceDoubleDerivativeRow r K)^2) ≤
      (d:ℝ)^2*expectation d m (hilbertEnergyPolynomial (gradientFamily G)) := by
    rw [←map_sum,←smul_eq_mul,←map_smul]
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    simpa only [map_sum,map_pow,MvPolynomial.smul_eval,smul_eq_mul] using compressed_hessians_le K v
  have hi : 0≤ expectation d m (hilbertEnergyPolynomial G) := by
    apply expectation_nonneg
    intro v
    simp only [hilbertEnergyPolynomial,map_sum,map_pow]
    positivity
  have hc : 4*(d:ℝ)*((D-1:ℕ)+1:ℝ) ≤ 4*(d:ℝ)*(D+1:ℝ) := by gcongr;omega
  have hgg : expectation d m (hilbertEnergyPolynomial (gradientFamily G)) ≤
      (4*(d:ℝ)*(D+1:ℝ))^2*expectation d m (hilbertEnergyPolynomial F) := by
    apply (hh.trans (mul_le_mul_of_nonneg_right hc hi)).trans
    exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by ring)
  change expectation d m ((∑r,sourceDoubleDerivativeRow r (framedPolynomial d m H))^2) ≤ _
  rw [framed_hessian_sum_energy H hrow]
  exact he.trans ((mul_le_mul_of_nonneg_left hgg (sq_nonneg _)).trans_eq (by ring))

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `mean` -/

section

/-! # The nonconstant MP part of the direct scalar receiver -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram PolynomialDiagonal
  VerticalLongNormalOccupied HorizontalSpaceSupport GaussianPolynomialEnergy MPInsertion.GaussianIBP
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.InitialUsedColumn GaussianCreationMoment
  GramRankOne ProjectedIdentityRotation RemainingScaffold MPInverse

noncomputable def sampleAverage {d m : ℕ} (w : Fin m → ℝ) : ℝ := ((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)

theorem mean_abs_le_energy {d m : ℕ} (hd : 0< d) (hm : m≤ d^2) (x : Fin m → ℝ) :
    |sampleAverage (d:=d) x|≤ euclidean x := by
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hm' : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm
  have hcs : ((1 : Fin m → ℝ) ⬝ᵥ x)^2≤(m:ℝ)*(x ⬝ᵥ x) := by
    simpa only [dotProduct,Pi.one_apply,one_mul,mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (1 : Fin m → ℝ) x
  have hx : 0≤ x ⬝ᵥ x := by rw [←euclidean_sq];positivity
  apply (sq_le_sq₀ (abs_nonneg _) (euclidean_nonneg _)).mp
  rw [sq_abs,sampleAverage,div_pow,euclidean_sq,div_le_iff₀ (sq_pos_of_pos hd0),mul_comm]
  exact hcs.trans (mul_le_mul_of_nonneg_right hm' hx)

end EllipsoidFitting.Quantitative.polynomialWitness

end
