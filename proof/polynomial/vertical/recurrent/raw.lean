import proof.polynomial.vertical.recurrent.prefix_probability
import proof.polynomial.vertical.projected.hessian_energy
import proof.polynomial.vertical.projected.split
import proof.polynomial.vertical.feedback

/-!
# Raw

This module collects the following parts, each in its own section:

- `raw_energy`: Raw newest-root forcing before MP propagation
- `raw`: Uniform Hilbert–Schmidt gate for every raw newest-root input
-/

/-! ## `raw_energy` -/

section

/-! # Raw newest-root forcing before MP propagation -/
open Filter Topology Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSourceMoments
  VerticalLongFiniteCoefficients CompressedLiftGram MPInverse HorizontalMPEvolution
  MPInsertion.GaussianIBP RemainingScaffold.InitialInsertion RemainingScaffold.InitialUsedColumn
  RemainingScaffold.FreshQuadraticGate VerticalTailVariance HorizontalSpaceSupport
  RadialGaussianStein RemainingScaffold.RadialCoefficientTransfer RemainingScaffold.VerticalLong.SingleHitDefect
variable {d m n : ℕ}

noncomputable def rootCoefficientEnergy (H : FramedCombination) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑r,(actualFreshCoefficient (initialRootWeightedSource d H) v r)^2

private theorem rooted_symm (H : FramedCombination) (hH : H∈horizontalSpace)
    (t : Option ℕ) (v : Fin m → Fin d → ℝ) :
    (evaluateFramed v (initialRootWeightedSource d (sourceMap H t))).IsSymm := by
  rw [show initialRootWeightedSource d (sourceMap H t)=weightedSourceCombination (initialRootExclusionWeight d) (sourceMap H t) from rfl,
    evaluate_weightedSourceCombination]
  cases t with
  | none =>
    rw [sourceMap_none]
    exact weightedHorizontalEvaluation_isSymm v _ (initialRootExclusionWeight_transposeIso d) H hH
  | some n =>
    unfold weightedHorizontalEvaluation sourceMap
    rw [Finsupp.linearCombination_mapDomain]
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,sourceShape,Function.comp_def]
    change (∑τ∈H.support,H τ • (initialRootExclusionWeight d (FramedShape.stem n τ.wrap) •
      (FramedShape.stem n τ.wrap).toShape.matrix v)).IsSymm
    show (∑τ∈H.support,_)ᵀ=_
    rw [Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [Matrix.transpose_smul]
    rw [(BipartiteShape.matrix_isSymm _ ((FramedShape.stem n τ.wrap).transposeIso
      (FramedShape.stem_boundarySymmetric n (FramedShape.wrap_boundarySymmetric τ))) v).eq]

private theorem actual_coefficient_poly (P : FramedCombination) (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => actualFreshCoefficient P v r) := by
  apply IsPolyFn.sum
  intro τ _
  exact (VerticalRootPairWick.OriginalSourceOpening.rootPairFreshSampleWeight_isPolyFn τ r).smul _

/-- The fresh quadratic coefficient has aggregate squared energy O(d), even
though the deleted matrix fields have aggregate squared Frobenius energy O(d³). -/
theorem newest_root_coefficient_energy {D : ℕ} (hd : 0< d) (hn : n+1≤ d^2) {γ B : ℝ} (hg : 0≤γ)
    (hu : γ≤1) (hcal : (n:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (j : ℕ) :
    let H := sourceMap (properHorizontalPolynomial b D f) (newestRootDepth j)
    Integrable (rootCoefficientEnergy (d:=d) (m:=n+1) H) (gaussianSample d (n+1)) ∧
    (∫v,rootCoefficientEnergy H v ∂gaussianSample d (n+1)) ≤ 16*(D+1:ℝ)^2*B^2*d := by
  intro H
  let P := initialRootWeightedSource d H
  let Y := fun t : Fin n → Fin d → ℝ => evaluateFramed t P
  let μ := gaussianSample d (n+1)
  have hpoly (r : Fin (n+1)) := (actual_coefficient_poly (d:=d) P r).pow 2
  refine ⟨integrable_finsetSum _ (fun r _ => (hpoly r).integrable),?_⟩
  have hi := (frob_pow_integrable _ (evaluateFramed_isPolyFn (d:=d) (m:=n) P) 1)
  simp only [pow_one] at hi
  have he (r : Fin (n+1)) : (∫v,(actualFreshCoefficient P v r)^2 ∂μ)=
      (2/(d:ℝ)^2)*(∫v,frobInner (Y (deleteRow r v)) (Y (deleteRow r v)) ∂μ) := by
    have hz (v : Fin (n+1) → Fin d → ℝ) : actualFreshCoefficient P v r=freshQuadratic Y r v :=
      signedRootPairFresh_eq_deleted_quadratic _ v r
    have hm := gaussianSample_select_measurePreserving (d:=d) r.succAboveEmb
    have hmap := integral_map (μ:=μ) hm.measurable.aemeasurable (by rw [hm.map_eq];exact hi.aestronglyMeasurable)
    rw [hm.map_eq] at hmap
    change (∫t,frobInner (Y t) (Y t) ∂gaussianSample d n)=∫v,frobInner (Y (deleteRow r v)) (Y (deleteRow r v)) ∂μ at hmap
    rw [←hmap]
    simp_rw [hz]
    apply deleted_quadratic_energy Y (evaluateFramed_measurable _) (rooted_symm _ (properHorizontalPolynomial_mem_horizontalSpace b D f hf) _)
    · intro t
      simp [Y,Matrix.trace, Matrix.diag,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,FramedShape.matrix_diag_eq_zero]
    · simpa only [←hz] using (hpoly r).integrable
  have h := deleted_radial_energy (D:=D) hd hg hcal f hf hm b hb j
  have hI (r : Fin (n+1)) : Integrable (fun v => frobInner (Y (deleteRow r v)) (Y (deleteRow r v))) μ :=
    (gaussianSample_select_measurePreserving (d:=d) r.succAboveEmb).integrable_comp_of_integrable hi
  change (∫v,∑r,(actualFreshCoefficient P v r)^2 ∂μ)≤_
  rw [integral_finsetSum _ (fun r _ => (hpoly r).integrable)]
  rw [Finset.sum_congr rfl (fun r _ => he r)]
  rw [←Finset.mul_sum,←integral_finsetSum _ (fun r _ => hI r)]
  apply (mul_le_mul_of_nonneg_left h.2 (by positivity : (0:ℝ)≤2/(d:ℝ)^2)).trans
  have hm' : (n+1:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hn
  have hγ : γ^j≤1 := pow_le_one₀ hg hu
  calc
    _ ≤ (2/(d:ℝ)^2)*((d:ℝ)^2*(8*(D+1:ℝ)^2*B^2*d*1)) := by gcongr
    _ = _ := by field_simp;ring

theorem newest_root_coefficient_energy_all {D : ℕ} (hd : 0< d) (hn : m≤ d^2) {γ B : ℝ} (hg : 0≤γ)
    (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (j : ℕ) :
    let H := sourceMap (properHorizontalPolynomial b D f) (newestRootDepth j)
    Integrable (rootCoefficientEnergy (d:=d) (m:=m) H) (gaussianSample d m) ∧
    (∫v,rootCoefficientEnergy H v ∂gaussianSample d m) ≤ 16*(D+1:ℝ)^2*B^2*d := by
  cases m with
  | zero =>
    simp only [rootCoefficientEnergy,Finset.univ_eq_empty,Finset.sum_empty,integral_zero]
    exact ⟨integrable_const _,by positivity⟩
  | succ n => exact newest_root_coefficient_energy hd hn hg hu ((div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_succ n) (sq_nonneg _)).trans hcal) f hf hm b hb j

/-- A deterministic bound on the original MP window with an explicit maximum
row-radius fluctuation, applicable at each forcing index separately. -/
theorem newest_root_frob_on_window (hd : d≠0) (H : FramedCombination) (v : Fin m → Fin d → ℝ) (j : ℕ) {γ t : ℝ}
    (hg : 1/4≤γ) (hu : γ≤3/4) (hw : QFBound (offdiagGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (hr : ∀r,|sqRadius (v r)-1|≤ t) :
    let S := sourceMap H (newestRootDepth j)
    let X := rootSingleCombinedForcing H v j
    frobInner X X ≤ 8*(t^2*rootCoefficientEnergy S v+∑r,(initialUsedColumnCoordinates S v r)^2) := by
  intro S X₀
  dsimp only [X₀]
  rw [root_forcing_depth,rootSingleCombinedInitial_eq_offdiagLift,root_coordinates_eq_sub hd]
  have hn (A : Mat d) : frobInner (-A) (-A)=frobInner A A := by simp only [frobInner_eq_sum,Matrix.neg_apply,neg_mul_neg]
  rw [hn]
  apply (offdiagLift_frob_le_of_mp_window v hg hu hw _).trans
  change 4*(∑r : Fin m,(rootRadialCoordinates S v r-initialUsedColumnCoordinates S v r)*(rootRadialCoordinates S v r-initialUsedColumnCoordinates S v r))≤_
  have h (r : Fin m) : (rootRadialCoordinates S v r-initialUsedColumnCoordinates S v r)^2 ≤
      2*(t^2*(actualFreshCoefficient (initialRootWeightedSource d S) v r)^2+(initialUsedColumnCoordinates S v r)^2) := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hr r) 2
    rw [sq_abs] at hs
    let a := actualFreshCoefficient (initialRootWeightedSource d S) v r
    let b := initialUsedColumnCoordinates S v r
    change ((sqRadius (v r)-1)*a-b)^2 ≤ 2*(t^2*a^2+b^2)
    nlinarith only [sq_nonneg ((sqRadius (v r)-1)*a+b),mul_le_mul_of_nonneg_right hs (sq_nonneg a)]
  simp only [←pow_two]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => h r)) (by norm_num : (0:ℝ)≤4)).trans_eq
  simp only [rootCoefficientEnergy,←Finset.mul_sum,Finset.sum_add_distrib]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `raw` -/

section

/-! # Uniform Hilbert–Schmidt gate for every raw newest-root input -/
open Filter Topology Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  RemainingScaffold.FreshQuadraticGate RemainingScaffold.InitialUsedColumn RemainingScaffold.InitialInsertion MPInsertion.GaussianIBP
  CompressedLiftGram VerticalTailVariance RadialGaussianStein
local notation "Horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private theorem cube_dimension {d : ℕ} (_hd : 0< d) :
    ((d:ℝ)^(1/3:ℝ))^3=d := by
  rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

theorem tight_radius_good {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀r,|sqRadius (v r)-1|≤((d:ℝ)^(1/3:ℝ))⁻¹) := by
  let C := (48:ℝ)^24
  have hr := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp tendsto_natCast_atTop_atTop).const_mul C
  simp only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,mul_zero] at hr
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr)
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd
  let u := (d:ℝ)^(1/3:ℝ)
  have hu : 0< u := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  have hd' : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hu3 : u^3=d := cube_dimension hd
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=aspect d (m d) := by unfold aspect;ring
  have hmd : (m d:ℝ)≤(d:ℝ)^2 := (div_le_one (sq_pos_of_pos hd')).mp (by linarith only [hcal,hg.2])
  let μ := gaussianSample d (m d)
  have hrow (r : Fin (m d)) : μ {v | u⁻¹ < |sqRadius (v r)-1| }≤ ENNReal.ofReal (C/(d:ℝ)^4) := by
    have h := H2RowNorm.fluctuation_tail_le (d:=d) (m:=m d) 12 hd r (inv_pos.mpr hu)
    simpa only [H2RowNorm.fluctuation_eq_norm_sub_one hd,←sqRadius_eq_dot] using h.trans_eq (by
      congr 1
      change (48:ℝ)^24*(d:ℝ)⁻¹^12/(u⁻¹)^24=C/(d:ℝ)^4
      rw [inv_pow,inv_pow,div_inv_eq_mul,show u^24=(d:ℝ)^8 by rw [←hu3,←pow_mul]]
      dsimp only [C]
      field_simp)
  apply (measure_mono (t:=⋃r : Fin (m d),{v : Fin (m d) → Fin d → ℝ | u⁻¹ < |sqRadius (v r)-1| }) ?_).trans
  · apply (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun r _ => hrow r)).trans ?_)
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by dsimp [C];positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hmd (by dsimp [C];positivity)).trans_eq
    field_simp
  intro v hv
  change ¬∀r,|sqRadius (v r)-1|≤ u⁻¹ at hv
  simpa only [Set.mem_iUnion,Set.mem_ofPred_eq,not_forall,not_le] using hv

private theorem one_term_le_prefix {f : ℕ → ℝ} (hf : ∀i,0≤ f i) {j L : ℕ} (hj : j≤ L) :
    f j≤∑i : Fin (L+1),f i.val :=
  Finset.single_le_sum (f:=fun i : Fin (L+1) => f i.val) (fun i _ => hf i.val) (Finset.mem_univ ⟨j,by omega⟩)

end EllipsoidFitting.Quantitative.polynomialWitness

end
