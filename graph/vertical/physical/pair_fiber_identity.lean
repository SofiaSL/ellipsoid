import graph.vertical.angular.matrix_insertion
import graph.positive.rank_one_inverse_error
import graph.offdiag.inverse_projection_energy
import Mathlib.LinearAlgebra.Matrix.Rank
import graph.vertical.gaussian.gradient_moment
import graph.vertical.gaussian.linear_hilbert_moment
import Mathlib.Probability.ProductMeasure
import graph.vertical.pair_refresh
import graph.vertical.gaussian.pair_collision_probability

/-!
# Pair fiber identity

This module collects the following parts, each in its own section:

- `column_pair_gram`
- `column_sample_bridge`
- `column_conditional_probability`
- `pair_fiber_identity`
-/

/-! ## `column_pair_gram` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open CompressedLiftGram MPInsertion.GaussianIBP
variable {d m : ℕ}

noncomputable def erasePhysicalPair (v : Fin m → Fin d → ℝ) (a b : Fin d) :
    Fin m → Fin d → ℝ :=fun r c=>if c=a ∨ c=b then 0 else v r c

theorem offdiagGram_entry_inner_square (v : Fin m → Fin d → ℝ) (r s : Fin m) :
    offdiagGram v r s=(v r ⬝ᵥ v s)^2-∑c : Fin d,(v r c*v s c)^2 := by
  have h:=congrArg (MvPolynomial.eval (fun rc=>v rc.1 rc.2))
    (offdiagGramPolynomial_eq_inner_sq_sub_diagonal (d:=d) r s)
  have he:=congrArg (fun K : Mat m=>K r s) (offdiagGramPolynomial_eval v)
  change MvPolynomial.eval (fun rc=>v rc.1 rc.2) (offdiagGramPolynomial d m r s)=offdiagGram v r s at he
  rw [he] at h
  simp only [map_sub,map_pow,innerProductPolynomial,map_sum,map_mul,MvPolynomial.eval_X,
    diagonalGramPolynomial,squareCoordinatePolynomial] at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  ring

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_sample_bridge` -/

section

open MeasureTheory ProbabilityTheory
open scoped Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianMehler GaussianLinearHilbertMoment

noncomputable def gaussianColumnSample (d m : ℕ) : Measure (Fin d→ Fin m→ℝ) :=
  Measure.pi (fun _ : Fin d=>iidGaussian (Fin m) (d : ℝ≥0)⁻¹)

instance gaussianColumnSample_probability (d m : ℕ) : IsProbabilityMeasure (gaussianColumnSample d m) := by
  unfold gaussianColumnSample
  infer_instance

/-- The actual physical columns, with sample labels as their coordinates. -/
def sampleColumnTranspose (d m : ℕ) : (Fin m→ Fin d→ℝ) ≃ᵐ (Fin d→ Fin m→ℝ) where
  toFun v a r:=v r a
  invFun w r a:=w a r
  left_inv _:=rfl
  right_inv _:=rfl
  measurable_toFun:=by
    change Measurable (fun v : Fin m→ Fin d→ℝ=>fun a r=>v r a)
    fun_prop
  measurable_invFun:=by
    change Measurable (fun w : Fin d→ Fin m→ℝ=>fun r a=>w a r)
    fun_prop

/-- Transposing the actual normalized Gaussian sample gives independent
physical columns, each with the unchanged coordinate variance 1/d. -/
theorem measurePreserving_sampleColumnTranspose (d m : ℕ) :
    MeasurePreserving (sampleColumnTranspose d m) (gaussianSample d m) (gaussianColumnSample d m) := by
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin d) (Fin m) ℝ)
      (iidGaussian (Fin d×Fin m) (d : ℝ≥0)⁻¹) (gaussianColumnSample d m) := by
    refine ⟨(MeasurableEquiv.curry (Fin d) (Fin m) ℝ).measurable,?_⟩
    have hh:=Measure.infinitePi_map_curry
      (fun (_ : Fin d) (_ : Fin m)=>gaussianReal 0 (d : ℝ≥0)⁻¹)
    simpa only [Measure.infinitePi_eq_pi,iidGaussian,gaussianColumnSample,iidGaussian] using hh
  have hs:=measurePreserving_piCongrLeft
    (fun _ : Fin d×Fin m=>gaussianReal 0 (d : ℝ≥0)⁻¹) (Equiv.prodComm (Fin m) (Fin d))
  change MeasurePreserving _ (iidGaussian (Fin m×Fin d) (d : ℝ≥0)⁻¹)
    (iidGaussian (Fin d×Fin m) (d : ℝ≥0)⁻¹) at hs
  convert hc.comp (hs.comp (measurePreserving_uncurry d m)) using 1
  rfl

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_conditional_probability` -/

section

open MeasureTheory
open scoped Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianLinearHilbertMoment
variable {d m : ℕ}

/-- Refresh the two literal coordinate columns of the original sample. -/
def refreshPhysicalPair (v : Fin m→ Fin d→ℝ) (a b : Fin d) (x y : Fin m→ℝ) :
    Fin m→ Fin d→ℝ:=fun r=>Function.update (Function.update (v r) a (x r)) b (y r)

theorem transpose_refreshPair (w : Fin d→ Fin m→ℝ) (a b : Fin d) (x y : Fin m→ℝ) :
    (sampleColumnTranspose d m).symm (refreshPair w a b x y)=
      refreshPhysicalPair ((sampleColumnTranspose d m).symm w) a b x y := by
  funext r c
  change (Function.update (Function.update w a x) b y c) r=
    Function.update (Function.update (fun c=>w c r) a (x r)) b (y r) c
  by_cases hb : c=b
  · subst c
    simp only [Function.update_self]
  · by_cases ha : c=a
    · subst c
      simp only [Function.update_of_ne hb,Function.update_self]
    · simp only [Function.update_of_ne hb,Function.update_of_ne ha]

theorem erasePhysicalPair_refresh (v : Fin m→ Fin d→ℝ) (a b : Fin d) (x y : Fin m→ℝ) :
    erasePhysicalPair (refreshPhysicalPair v a b x y) a b=erasePhysicalPair v a b := by
  funext r c
  by_cases hb : c=b <;> by_cases ha : c=a <;>
    simp [erasePhysicalPair,refreshPhysicalPair,ha,hb]

/-- A conditional two-fresh-physical-column tail transfers to the original
sample, paying the expectation of its retained-column bound. -/
theorem gaussianSample_probability_le_integral_of_columnPair_fiber
    {B : Set (Fin m→ Fin d→ℝ)} (hB : MeasurableSet B) (a b : Fin d)
    (g : (Fin d→ Fin m→ℝ)→ℝ) (hg : Integrable g (gaussianColumnSample d m))
    (hgn : ∀w,0≤ g w)
    (hfiber : ∀w,
      ((iidGaussian (Fin m) (d : ℝ≥0)⁻¹).prod (iidGaussian (Fin m) (d : ℝ≥0)⁻¹))
        {p : (Fin m→ℝ)×(Fin m→ℝ)|
          refreshPhysicalPair ((sampleColumnTranspose d m).symm w) a b p.1 p.2∈B}≤
            ENNReal.ofReal (g w)) :
    gaussianSample d m B≤ ENNReal.ofReal (∫w,g w ∂gaussianColumnSample d m) := by
  let S : Set (Fin d→ Fin m→ℝ):=(sampleColumnTranspose d m).symm ⁻¹' B
  have hS : MeasurableSet S:=hB.preimage (sampleColumnTranspose d m).symm.measurable
  have hp : ∀w,
      ((iidGaussian (Fin m) (d : ℝ≥0)⁻¹).prod (iidGaussian (Fin m) (d : ℝ≥0)⁻¹))
        {p : (Fin m→ℝ)×(Fin m→ℝ)|refreshPair w a b p.1 p.2∈S}≤ ENNReal.ofReal (g w) := by
    intro w
    simpa only [S,Set.mem_preimage,transpose_refreshPair] using hfiber w
  have hh:=pi_probability_le_integral_of_refreshPair_fiber hS a b g hg hgn hp
  have he : gaussianColumnSample d m S=gaussianSample d m B:=
    (measurePreserving_sampleColumnTranspose d m).symm.measure_preimage_equiv B
  change gaussianColumnSample d m S≤ ENNReal.ofReal (∫w,g w ∂gaussianColumnSample d m) at hh
  rw [he] at hh
  exact hh

/-- Constant conditional tail bounds require no integration of unbounded
statistics and no additional aspect or spectral event. -/
theorem gaussianSample_probability_le_of_columnPair_fiber
    {B : Set (Fin m→ Fin d→ℝ)} (hB : MeasurableSet B) (a b : Fin d)
    {C : ℝ} (hC : 0≤ C)
    (hfiber : ∀w,
      ((iidGaussian (Fin m) (d : ℝ≥0)⁻¹).prod (iidGaussian (Fin m) (d : ℝ≥0)⁻¹))
        {p : (Fin m→ℝ)×(Fin m→ℝ)|
          refreshPhysicalPair ((sampleColumnTranspose d m).symm w) a b p.1 p.2∈B}≤
            ENNReal.ofReal C) :
    gaussianSample d m B≤ ENNReal.ofReal C := by
  simpa only [integral_const,probReal_univ,one_smul] using
    gaussianSample_probability_le_integral_of_columnPair_fiber hB a b (fun _=>C)
      (integrable_const _) (fun _=>hC) hfiber

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
