import graph.offdiag.schur.tensor_bessel_norm
import graph.mp.rescaled_tail_coefficient_bessel
import graph.mp.series_coefficient_support

/-!
# Rescaled root coefficient bessel

The protected-endpoint ordinary response has ROOT prefactor T, not TAIL prefactor G. Its exact finite-feature rescaling retains the original polynomial/aspect and the genuine clean-pair weight a*gamma
-/

/-! ## `rescaled_root_coefficient_bessel` -/

section

/-! The protected-endpoint ordinary response has ROOT prefactor T, not
TAIL prefactor G. Its exact finite-feature rescaling retains the original
polynomial/aspect and the genuine clean-pair weight a*gamma. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

theorem mpSeriesCoefficientFunctional_rescaled_root_mode (p : ℝ[X]) (M : ℕ → ℝ)
    {a : ℝ} (ha : a≠0) (k : ℕ) :
    a^k*mpSeriesCoefficientFunctional p
      (PowerSeries.rescale a (mpRecurrenceSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^k)=
      mpSeriesCoefficientFunctional (p.comp (C a*X))
        (mpRecurrenceSeries M*(mpCoreTreeSeries M)^k):=by
  have he : PowerSeries.rescale a (mpRecurrenceSeries M*(mpCoreTreeSeries M)^k)=
      PowerSeries.C (a^k)*(PowerSeries.rescale a (mpRecurrenceSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^k):=by
    simp only [map_mul,map_pow,mpCoreTreeSeries,PowerSeries.rescale_X,mul_pow]
    rw [←map_pow]
    ring
  rw [←mpSeriesCoefficientFunctional_C_mul,←he,mpSeriesCoefficientFunctional_rescale p _ ha]

theorem mpSeriesCoefficientFunctional_rescaled_root_bessel {a γ : ℝ} {M : ℕ → ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hM : IsMPMomentRecurrence (γ/a) M)
    (p : ℝ[X]) (S : Finset ℕ) :
    (∑k∈S,(a*γ)^k*(mpSeriesCoefficientFunctional p
      (PowerSeries.rescale a (mpRecurrenceSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^k))^2)≤
      mpMomentFunctional (γ/a) ((p.comp (C a*X))^2):=by
  have hterm (k : ℕ) :
      (a*γ)^k*(mpSeriesCoefficientFunctional p
        (PowerSeries.rescale a (mpRecurrenceSeries M)*
          (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^k))^2=
      (γ/a)^k*(mpSeriesCoefficientFunctional (p.comp (C a*X))
        (mpRecurrenceSeries M*(mpCoreTreeSeries M)^k))^2:=by
    rw [←mpSeriesCoefficientFunctional_rescaled_root_mode p M ha.ne' k]
    have hw : a*γ=(γ/a)*a^2:=by field_simp [ha.ne']
    rw [hw,mul_pow,mul_pow]
    ring
  simp_rw [hterm]
  exact mpSeriesCoefficientFunctional_core_bessel (div_pos hγ ha) hM _ S

theorem mpSeriesCoefficientFunctional_rescaled_root_window_bessel {a γ B : ℝ}
    {M : ℕ → ℝ} (ha : 0 < a) (ha1 : a≤1) (hdef : 1-a≤1/2000)
    (hγ : 1/4≤γ) (hν1 : γ/a≤1) (hM : IsMPMomentRecurrence (γ/a) M)
    (hB0 : 0≤ B) (p : ℝ[X]) (S : Finset ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑k∈S,(a*γ)^k*(mpSeriesCoefficientFunctional p
      (PowerSeries.rescale a (mpRecurrenceSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^k))^2)≤ B^2:=
  (mpSeriesCoefficientFunctional_rescaled_root_bessel ha (by linarith) hM p S).trans
    (mpMomentFunctional_rescaled_square_le ha ha1 hdef hγ hν1 hB0 p hB)

end EllipsoidFitting.Graph.MPInverse

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteNoncrossing

theorem gramLocalTreeWeightSeries_root_window_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ B : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB0 : 0≤ B) (p : ℝ[X]) (S : Finset ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑k∈S,(gramFiniteFeatureScale d*γ)^k*(mpSeriesCoefficientFunctional p
      (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k))^2)≤
        B^2:=by
  have hd1 : 1 < d:=by omega
  have he:=gramFiniteFeatureScale_eq_one_sub_inv hd1
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,ha1,hdef,hν0,hν1⟩
  rw [←he] at ha ha1 hdef hν0 hν1
  have hν : gramFiniteFeatureAspect d m=γ/gramFiniteFeatureScale d:=by
    dsimp only [gramFiniteFeatureAspect]
    rw [hcal]
  simp_rw [gramLocalTreeWeightSeries_eq_rescale hd1 hm,
    gramIndependentGapWeightSeries_eq_finite_MP_tail hd1 hm,hν]
  exact mpSeriesCoefficientFunctional_rescaled_root_window_bessel ha ha1 hdef hγ
    (hν1.trans (by norm_num)) (ncMPMoment_isMPRecurrence _) hB0 p S hB

end EllipsoidFitting.Graph.CompressedLiftGram

end
