import graph.mp.divided_difference_mixed_nodes
import graph.mp.rescaled_tail_coefficient_bessel
import graph.offdiag.gram.ordered.gap_mp_series
import Mathlib.Algebra.Ring.GeomSum
import graph.vertical.root.pair.raw.coupled_source_response
import graph.mp.series_coefficient_support
import graph.horizontal.mp_whole_terminal_bound
import graph.mp.graph
import graph.mp.weighted_binomial_bound
import graph.very_long_seed_tail

/-!
# Graph gamma window envelope

Exact scalar centering of a rescaled ORDINARY MP inverse polynomial. This is the local-tree MP moment functional, distinct from the shifted independent-gap tail. No leading-family identification for t
-/

/-! ## `finite_feature_inverse_center` -/

section

/-! Exact scalar centering of a rescaled ORDINARY MP inverse polynomial.
This is the local-tree MP moment functional, distinct from the shifted
independent-gap tail. No leading-family identification for the actual
Schur kernel or moment concentration is assumed or asserted. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

theorem mpMomentFunctional_inversePolynomial (γ : ℝ) (L : ℕ) :
    mpMomentFunctional γ (mpInversePolynomial γ L)=∑k∈Finset.range (L+1),γ^k:=by
  rw [mpInversePolynomial,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hc : (-1 : ℝ[X])^k=C ((-1 : ℝ)^k):=by simp
  rw [hc,mpMomentFunctional_C_mul,mpMomentFunctional_propagator,←mul_pow]
  congr 1
  ring

noncomputable def mpRescaledInversePolynomial (a γ : ℝ) (L : ℕ) : ℝ[X]:=
  C a⁻¹*(mpInversePolynomial (γ/a) L).comp (C a⁻¹*X)

theorem mpRescaledInversePolynomial_comp_scale {a : ℝ} (ha : a≠0) (γ : ℝ) (L : ℕ) :
    (mpRescaledInversePolynomial a γ L).comp (C a*X)=
      C a⁻¹*mpInversePolynomial (γ/a) L:=by
  have hl : (C a⁻¹*X).comp (C a*X)=X:=by
    rw [mul_comp,C_comp,X_comp,←mul_assoc,←map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  rw [mpRescaledInversePolynomial,mul_comp,C_comp,comp_assoc,hl,comp_X]

theorem mpSeriesCoefficientFunctional_rescaled_ordinary {a γ : ℝ} {M : ℕ→ℝ}
    (ha : a≠0) (hM : IsMPMomentRecurrence (γ/a) M) (p : ℝ[X]) :
    mpSeriesCoefficientFunctional p (PowerSeries.rescale a (mpRecurrenceSeries M))=
      mpMomentFunctional (γ/a) (p.comp (C a*X)):=by
  rw [mpSeriesCoefficientFunctional_rescale p _ ha]
  simpa only [pow_zero,one_mul,mpMonicOrthogonal_zero,mul_one] using
    mpSeriesCoefficientFunctional_core_monic hM (p.comp (C a*X)) 0

theorem mpRescaledInversePolynomial_ordinary_center {a γ : ℝ} {M : ℕ→ℝ}
    (ha : a≠0) (hM : IsMPMomentRecurrence (γ/a) M) (L : ℕ) :
    mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
      (PowerSeries.rescale a (mpRecurrenceSeries M))=
        a⁻¹*(∑k∈Finset.range (L+1),(γ/a)^k):=by
  rw [mpSeriesCoefficientFunctional_rescaled_ordinary ha hM,
    mpRescaledInversePolynomial_comp_scale ha,mpMomentFunctional_C_mul,
    mpMomentFunctional_inversePolynomial]

theorem mpRescaledInversePolynomial_ordinary_center_error {a γ : ℝ} {M : ℕ→ℝ}
    (ha : 0< a) (hγa : γ< a) (hM : IsMPMomentRecurrence (γ/a) M) (L : ℕ) :
    mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
      (PowerSeries.rescale a (mpRecurrenceSeries M))-(a-γ)⁻¹=
        -(γ/a)^(L+1)/(a-γ):=by
  rw [mpRescaledInversePolynomial_ordinary_center ha.ne' hM]
  have hν : γ/a<1:=(div_lt_one ha).mpr hγa
  have h1 : 1-γ/a≠0:=(sub_pos.mpr hν).ne'
  have hS : (∑k∈Finset.range (L+1),(γ/a)^k)=(1-(γ/a)^(L+1))/(1-γ/a):=
    (eq_div_iff h1).mpr (geom_sum_mul_neg (γ/a) (L+1))
  have hs : 1-γ/a=(a-γ)/a:=by field_simp [ha.ne']
  rw [hS,hs]
  generalize (γ/a)^(L+1)=z
  field_simp [ha.ne',(sub_pos.mpr hγa).ne']
  ring

/-- A finite coordinate scale changes the ordinary inverse center by
only the actual scalar1-a. No polynomial coefficient norm is used. -/
theorem inverse_center_shift_le {a γ : ℝ} (ha : 7/8≤ a) (ha1 : a≤1)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) :
    0≤γ/(a-γ)-γ/(1-γ) ∧ γ/(a-γ)-γ/(1-γ)≤32*(1-a):=by
  have haγ : 0< a-γ:=by linarith
  have h1γ : 0<1-γ:=by linarith
  have hd : 0<(a-γ)*(1-γ):=mul_pos haγ h1γ
  have hd1 : (1/32 : ℝ)≤(a-γ)*(1-γ):=by
    have h:=mul_le_mul (show (1/8 : ℝ)≤ a-γ by linarith)
      (show (1/4 : ℝ)≤1-γ by linarith) (by norm_num : (0 : ℝ)≤1/4) haγ.le
    norm_num at h ⊢
    exact h
  have he : γ/(a-γ)-γ/(1-γ)=γ*(1-a)/((a-γ)*(1-γ)):=by
    field_simp [haγ.ne',h1γ.ne']
    ring
  rw [he]
  refine ⟨div_nonneg (mul_nonneg hγ (by linarith)) hd.le,?_⟩
  apply (div_le_iff₀ hd).mpr
  have hmul:=mul_le_mul_of_nonneg_left hd1 (show 0≤1-a by linarith)
  have hnum : γ*(1-a)≤1-a:=by
    have h:=mul_le_mul_of_nonneg_right (show γ≤1 by linarith) (show 0≤1-a by linarith)
    simpa only [one_mul] using h
  nlinarith only [hmul,hnum]

theorem gramFiniteFeatureScale_lower {d : ℕ} (hd : 8≤ d) :
    (7/8 : ℝ)≤ CompressedLiftGram.gramFiniteFeatureScale d ∧
      CompressedLiftGram.gramFiniteFeatureScale d≤1:=by
  have hdR : (8 : ℝ)≤ d:=by exact_mod_cast hd
  have hi : (d : ℝ)⁻¹≤1/8:=by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<8) hdR
  have hp : 0≤(d : ℝ)⁻¹:=inv_nonneg.mpr (Nat.cast_nonneg d)
  unfold CompressedLiftGram.gramFiniteFeatureScale
  constructor <;> linarith

theorem finiteFeature_inverse_center_shift {d : ℕ} {γ : ℝ}
    (hd : 8≤ d) (hγ : 0≤γ) (hγ1 : γ≤3/4) :
    |γ/(CompressedLiftGram.gramFiniteFeatureScale d-γ)-γ/(1-γ)|≤32*(d : ℝ)⁻¹:=by
  have ha:=gramFiniteFeatureScale_lower hd
  have h:=inverse_center_shift_le ha.1 ha.2 hγ hγ1
  rw [abs_of_nonneg h.1]
  have he : 1-CompressedLiftGram.gramFiniteFeatureScale d=(d : ℝ)⁻¹:=by
    unfold CompressedLiftGram.gramFiniteFeatureScale
    ring
  simpa only [he] using h.2

theorem finiteFeature_rescaled_inverse_center_bound {d : ℕ} {γ : ℝ} {M : ℕ→ℝ}
    (hd : 8≤ d) (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (hM : IsMPMomentRecurrence (γ/CompressedLiftGram.gramFiniteFeatureScale d) M) (L : ℕ) :
    |γ*mpSeriesCoefficientFunctional
      (mpRescaledInversePolynomial (CompressedLiftGram.gramFiniteFeatureScale d) γ L)
      (PowerSeries.rescale (CompressedLiftGram.gramFiniteFeatureScale d) (mpRecurrenceSeries M))-
      γ/(1-γ)|≤6*(6/7 : ℝ)^(L+1)+32*(d : ℝ)⁻¹:=by
  let a:=CompressedLiftGram.gramFiniteFeatureScale d
  have ha:=gramFiniteFeatureScale_lower hd
  have ha0 : 0< a:=by change 0< CompressedLiftGram.gramFiniteFeatureScale d;linarith [ha.1]
  have hγa : γ< a:=by change γ< CompressedLiftGram.gramFiniteFeatureScale d;linarith [ha.1]
  have haγ : 0< a-γ:=sub_pos.mpr hγa
  have hν0 : 0≤γ/a:=div_nonneg hγ ha0.le
  have hν : γ/a≤6/7:=by
    apply (div_le_iff₀ ha0).mpr
    change γ≤(6/7 : ℝ)*CompressedLiftGram.gramFiniteFeatureScale d
    linarith [ha.1]
  have hfac : γ/(a-γ)≤6:=by
    apply (div_le_iff₀ haγ).mpr
    change γ≤6*(CompressedLiftGram.gramFiniteFeatureScale d-γ)
    linarith [ha.1]
  have herr : |γ*(mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
      (PowerSeries.rescale a (mpRecurrenceSeries M))-(a-γ)⁻¹)|≤6*(6/7 : ℝ)^(L+1):=by
    rw [mpRescaledInversePolynomial_ordinary_center_error ha0 hγa hM,
      abs_mul,abs_div,abs_neg,abs_pow,abs_of_nonneg hγ,abs_of_nonneg hν0,abs_of_pos haγ]
    have hp : (γ/a)^(L+1)≤(6/7 : ℝ)^(L+1):=pow_le_pow_left₀ hν0 hν _
    calc
      γ*((γ/a)^(L+1)/(a-γ))=(γ/(a-γ))*(γ/a)^(L+1):=by ring
      _≤6*(6/7 : ℝ)^(L+1):=
        mul_le_mul hfac hp (pow_nonneg hν0 _) (by norm_num)
  have hshift:=finiteFeature_inverse_center_shift hd hγ hγ1
  calc
    _≤|γ*(mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
        (PowerSeries.rescale a (mpRecurrenceSeries M))-(a-γ)⁻¹)|+
        |γ/(a-γ)-γ/(1-γ)|:=by
      have h:=abs_add_le
        (γ*(mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
          (PowerSeries.rescale a (mpRecurrenceSeries M))-(a-γ)⁻¹))
        (γ/(a-γ)-γ/(1-γ))
      have he :
          γ*(mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
            (PowerSeries.rescale a (mpRecurrenceSeries M))-(a-γ)⁻¹)+
            (γ/(a-γ)-γ/(1-γ))=
          γ*mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
            (PowerSeries.rescale a (mpRecurrenceSeries M))-γ/(1-γ):=by
        simp only [div_eq_mul_inv]
        ring
      rw [he] at h
      exact h
    _≤6*(6/7 : ℝ)^(L+1)+32*(d : ℝ)⁻¹:=add_le_add herr hshift
end EllipsoidFitting.Graph.MPInverse

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteNoncrossing

/-- This center belongs to the genuine finite local-tree series. It does
not identify that series with the independent-gap tail or with any
uncounted Schur endpoint family. -/
theorem gramLocalTreeWeightSeries_rescaled_inverse_center_bound {d m : ℕ}
    (hd : 8 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 0≤γ) (hγ1 : γ≤3/4) (L : ℕ) :
    |γ*mpSeriesCoefficientFunctional
      (mpRescaledInversePolynomial (gramFiniteFeatureScale d) γ L)
      (gramLocalTreeWeightSeries d m)-γ/(1-γ)|≤
        6*(6/7 : ℝ)^(L+1)+32*(d : ℝ)⁻¹:=by
  have hν : gramFiniteFeatureAspect d m=γ/gramFiniteFeatureScale d:=by
    dsimp only [gramFiniteFeatureAspect]
    rw [hcal]
  rw [gramLocalTreeWeightSeries_eq_rescale (by omega) hm,hν]
  exact finiteFeature_rescaled_inverse_center_bound hd hγ hγ1 (ncMPMoment_isMPRecurrence _) L
end EllipsoidFitting.Graph.CompressedLiftGram

end
