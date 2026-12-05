import window.ridge
import proof.polynomial.vertical.initial_hilbert
import window.angular_projection_gap
import window.projection_gap_reduction
import proof.seed.trace_bound
import window.angular
import window.critical_fresh_diagonal
import proof.seed.tracefree_lift

/-!
# Seed pattern moment

This module collects the following parts, each in its own section:

- `seed_identity`: The inverse lift of the identity at square-root scale
- `seed_pattern_moment`: Fixed-pattern projected moments for the angular seed variance
-/

/-! ## `seed_identity` -/

section

/-! # The inverse lift of the identity at square-root scale

The exact identity for the off-diagonal inverse lift separates the full projected identity and
its trace-free diagonal. The projection and diagonal tail bounds enter at the same scale. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.SeedIdentity
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof RemainingScaffold GramRankOne MPInverse
  CompressedLiftGram ProductVariance ProjectedIdentityRotation ProjectedIdentityFeedback
  Quantitative.polynomialWitness AngularProjection
open private t11_diag_sub_sum from proof.seed.identity_lift

/-- On both Gram windows the projected identity and the Euclidean length of its centered
diagonal control the identity lift. The factor of dimension is the reciprocal normalized trace. -/
theorem identityLift_of_projection {d s : ℕ} (hd : 0 < d) (v : Fin s → Fin d → ℝ)
    {z : ℝ} (hz : 1/4 ≤ z) (hu : z ≤ 3/4) (hs : (d : ℝ)^2/8 ≤ s) (hs' : s ≤ d^2)
    (hT : spectralGate v z) (hG : OffdiagWindowGood z v)
    (hrow : ∀ i, |v i ⬝ᵥ v i - 1| ≤ 1/2)
    {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hY : QFBound (projPerp v 1) R)
    (hdiag : Real.sqrt ((fun i => projPerp v (1 : Mat d) i i - (projPerp v 1).trace / d) ⬝ᵥ
      (fun i => projPerp v (1 : Mat d) i i - (projPerp v 1).trace / d)) ≤ D) :
    QFBound (offdiagInverseProjection v (1 : Mat d)) (226*d*(2*R+19*D)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hM := isUnit_det_of_LoewnerLB
    (ridge_fullGram_loewnerLB_of_traceFree_window hd.ne' v hz hu hT) (by norm_num)
  have hGu := isUnit_det_of_LoewnerLB (offdiagGram_loewnerLB_of_mp_window v hz hu hG) (by norm_num)
  have htr := (trace_projPerp_one_bounds hd v hz hu hs (by exact_mod_cast hs') hT hrow).1
  have htrpos : 0 < (projPerp v (1 : Mat d)).trace := lt_of_lt_of_le (by norm_num) htr
  rw [offdiagInverseProjection_one_eq v hGu hM htrpos.ne']
  let y := fun i => projPerp v (1 : Mat d) i i - (projPerp v 1).trace / d
  have hfree := offdiagInverseProjection_diagonal_qfBound v hz hu hT hG y
    (t11_diag_sub_sum hd (projPerp v 1))
  have hoff : QFBound (offdiagProjection d (projPerp v 1)) (2 * R) := qfBound_seedOffDiag hY
  have hfree' := hfree.mono (mul_le_mul_of_nonneg_left hdiag (by norm_num))
  apply ((hoff.add hfree').smul (-((d : ℝ)/(projPerp v 1).trace))).mono
  rw [abs_neg, abs_of_pos (div_pos hdR htrpos)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ htrpos]
  nlinarith [mul_le_mul_of_nonneg_left htr hdR.le]

/-- The quantitative seed estimate follows from the polynomial path moment, the projected
diagonal energy, and the row-norm tail. -/
theorem seed_identity_lift {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (h : AdmissibleFamily ε a m γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℕ in atTop,
    gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
      ¬QFBound (offdiagInverseProjection v (1 : Mat d)) (B*(d : ℝ)^(1/2+θ))} ≤
      (1/4 : ENNReal)*smallFailure d := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    refine ⟨by norm_num, by norm_num, Eventually.of_forall (fun _ => rfl), ?_⟩
    filter_upwards [h.calibrated,h.aspect_range] with d hcal hz
    rwa [← hcal]
  have hhalf := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15/32)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  refine ⟨226*(2*12288+19*1024), by norm_num, ?_⟩
  filter_upwards [h.calibrated, h.aspect_range, feedback_dimensions ha, hhalf,
    centeredPath_failure_le ha hθ 3 (by norm_num), path_sub_response_qf,
    ProjectionGapReduction.diagonal_length_sharp_rate h hθ, eventually_rowNorm_gate_failure_le,
    eventually_ge_atTop (64 : ℕ)] with d hcal hz hm hhalf hp herr hdiag hrow hd
  have hdN : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdN
  have hd64 : (64 : ℝ) ≤ d := by exact_mod_cast hd
  let r := (d : ℝ)^(1/2+θ)
  let t := (d : ℝ)^(-(1/2)+θ)
  have hr : 1 ≤ r := Real.one_le_rpow (by linarith) (by linarith)
  have ht : 0 ≤ t := Real.rpow_nonneg hdR.le _
  have hrt : r / d = t := by
    dsimp [r,t]
    rw [show -(1/2 : ℝ)+θ = (1/2+θ)-1 by ring, Real.rpow_sub hdR, Real.rpow_one]
  let G : Set (Fin (m d) → Fin d → ℝ) := {v | ∃ i, (d : ℝ)^(-15/32 : ℝ) < |v i ⬝ᵥ v i - 1|}
  let P : Set (Fin (m d) → Fin d → ℝ) := {v | ¬(spectralGate v (γ d) →
    QFBound (centeredPath v (γ d) (mpLongInverseCap 1280 d 0)) r)}
  let D : Set (Fin (m d) → Fin d → ℝ) := {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
    ¬Real.sqrt ((fun i => projPerp v (1 : Mat d) i i - (projPerp v 1).trace / d) ⬝ᵥ
      (fun i => projPerp v (1 : Mat d) i i - (projPerp v 1).trace / d)) ≤ 1024*t}
  let W : Set (Fin (m d) → Fin d → ℝ) := {v | 4096 < WishartProjection.wishartStatistic v}
  have hsub : {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧ ¬QFBound
      (offdiagInverseProjection v (1 : Mat d)) (226*(2*12288+19*1024)*r)} ⊆ G ∪ P ∪ D ∪ W := by
    rintro v ⟨hg, ho, hbad⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨hG,hP⟩,hD⟩,hW⟩ := hnot
    have hrows : ∀ i, |v i ⬝ᵥ v i - 1| ≤ 1/2 := by
      intro i
      by_contra hlarge
      apply hG
      exact ⟨i, lt_of_le_of_lt (by simpa only [Function.comp_apply, neg_div] using hhalf)
        (not_le.mp hlarge)⟩
    have hgap := herr (m d) (by exact_mod_cast hm.2.1) v (γ d) hz.1 hz.2 hg.1
    have hpath : spectralGate v (γ d) →
        QFBound (centeredPath v (γ d) (mpLongInverseCap 1280 d 0)) r := not_not.mp hP
    have hresp := (hpath hg.1).sub hgap
    rw [sub_sub_cancel] at hresp
    have hy := projectedIdentity_bound hdN.ne' hm.2.2.ne' v (isUnit_det_of_mp_window hz.1 hz.2 hg.1)
      (not_lt.mp hW) (by linarith) hresp
    have hy' : QFBound (projPerp v 1) (12288*t) := by
      apply hy.mono
      rw [← hrt]
      calc _ ≤ 4096/(d : ℝ)*(3*r) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
           _ = _ := by ring
    have hdg := not_not.mp (fun hn => hD ⟨hg,ho,hn⟩)
    have hf := identityLift_of_projection hdN v hz.1 hz.2 hm.1 hm.2.1 hg.1 ho hrows
      (mul_nonneg (by norm_num) ht) (mul_nonneg (by norm_num) ht) hy' hdg
    apply hbad
    convert hf using 1
    rw [← hrt]
    field_simp
  let μ := gaussianSample d (m d)
  have hPμ : μ P ≤ ENNReal.ofReal ((d : ℝ)^(-(3 : ℝ))) := by
    simpa only [P,r,hcal] using hp
  have hGμ : μ G ≤ (1/64 : ENNReal)*smallFailure d := hrow _ hm.2.1
  have hDμ : μ D ≤ ENNReal.ofReal (1/(64*(d : ℝ)^2)) := hdiag
  have hWμ : μ W ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) :=
    WishartProjection.wishartStatistic_tail_le hdN hm.1
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl).trans
      ((add_le_add (add_le_add (add_le_add hGμ hPμ) hDμ) hWμ).trans ?_)))
  have h64 : (1/64 : ENNReal) = ENNReal.ofReal (1/64 : ℝ) := by simp
  have h4 : (1/4 : ENNReal) = ENNReal.ofReal (1/4 : ℝ) := by simp
  unfold smallFailure
  rw [h64, h4, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [Real.rpow_neg hdR.le, Real.rpow_ofNat]
  field_simp
  nlinarith

end EllipsoidFitting.Window.SeedIdentity

end

/-! ## `seed_pattern_moment` -/

section

/-! # Fixed-pattern projected moments for the angular seed variance

Inside the spectral window, interpolation at zero expresses the projection of a two-valued
diagonal pattern as a finite sum of capped ridge residuals and a small operator error.
The uncensored ridge terms have the same law for every permutation of the pattern. -/

open Filter Topology Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.SeedTracefree
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof RemainingScaffold GramRankOne
  CompressedLiftGram ProductVariance ProjectedIdentityRotation MPInverse Quantitative.polynomialWitness
  AngularProjection RidgeExtrapolation RidgeMoment
open private trace_le_of_sum from window.angular
open private traceFreeGram_poly from window.angular
open private u14_integral_perm u14_integrable_trace_pow from proof.seed.tracefree_lift

private def patternGate {d m : ℕ} (γ : ℝ) : Set (Fin m → Fin d → ℝ) :=
  {v | SeedWindowGood γ v ∧ OffdiagWindowGood γ v ∧ (∀ c, |v c ⬝ᵥ v c - 1| ≤ 1/2)}

private theorem patternGate_measurable {d m : ℕ} (hd : 0 < d) (γ : ℝ) :
    MeasurableSet (patternGate (d:=d) (m:=m) γ) := by
  have h1 : MeasurableSet {v : Fin m → Fin d → ℝ | spectralGate v γ} := by
    apply RemainingScaffold.measurableSet_qfBound
    intro i j
    exact (isPolyFn_measurable (traceFreeGram_poly hd i j)).sub measurable_const
  have h2 : MeasurableSet {v : Fin m → Fin d → ℝ | VerticalInverse.sampleSquaredNormSum v ≤ 4*(d:ℝ)^4} := by
    unfold VerticalInverse.sampleSquaredNormSum
    apply measurableSet_le _ measurable_const
    simp only [dotProduct]
    fun_prop
  have h3 : MeasurableSet {v : Fin m → Fin d → ℝ | OffdiagWindowGood γ v} := by
    apply RemainingScaffold.measurableSet_qfBound
    intro i j
    exact (isPolyFn_measurable (offdiagGram_isPolyFn i j)).sub measurable_const
  have h4 : MeasurableSet {v : Fin m → Fin d → ℝ | ∀ c, |v c ⬝ᵥ v c - 1| ≤ 1/2} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter fun c => measurableSet_le _ measurable_const
    simp only [dotProduct]
    fun_prop
  exact (h1.inter h2).inter (h3.inter h4)

private theorem projected_pattern_measurable {d m : ℕ} (X : Mat d) (k : ℕ) :
    Measurable (fun v : Fin m → Fin d → ℝ => (projPerp v X^k).trace) := by
  have hE : ∀ i j, Measurable (fun v : Fin m → Fin d → ℝ => projPerp v X i j) := by
    intro i j
    simp only [projPerp_apply, Matrix.sub_apply, projS_apply, liftMap_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, constraintMap_apply, Matrix.mulVec, dotProduct]
    apply Measurable.fun_sub measurable_const
    apply Finset.measurable_fun_sum
    intro r _
    apply Measurable.fun_mul _ (by fun_prop)
    apply Finset.measurable_fun_sum
    intro l _
    apply (measurable_gramMatrix_inv_entry d m r l).fun_mul
    fun_prop
  exact Finset.measurable_fun_sum _ fun a _ => measurable_matrix_power_entries _ hE k a a

private theorem projperm_compare {d m n : ℕ} (hd : 2 ≤ d) (hs : (d:ℝ)^2/8 ≤ m)
    (hm : (m:ℝ) ≤ (d:ℝ)^2) {z a : ℝ} (hz : 1/4 ≤ z) (hu : z ≤ 3/4)
    (ha : 0 < a) (hn : 0< n) (hna : 6 < a*n) (hbig : (n:ℝ) ≤ (d:ℝ)^a)
    (k : ℕ) (π : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ) :
    let q := dyadic k
    let t := (d:ℝ)^(-a)
    let r := (d:ℝ)^(-(1/2)+a)
    let X := Matrix.diagonal (twoValuedPattern d ∘ π)
    let w := ∑ i : Fin n, |weight i|
    let M := ((n+1:ℕ):ℝ)^(q-1)
    let A := 8*errorConstant n
    let C := M*(A^q + (2*w)^q)
    (patternGate z).indicator (fun v => ((projPerp v X)^q).trace) v ≤
      C*r^q*((d:ℝ)+∑ i : Fin n, (scaledDiag v (t*node i) (twoValuedPattern d ∘ π)^q).trace) := by
  dsimp only
  let q := dyadic k
  let t := (d:ℝ)^(-a)
  let r := (d:ℝ)^(-(1/2)+a)
  let x := twoValuedPattern d ∘ π
  let X := Matrix.diagonal x
  let w := ∑ i : Fin n, |weight i|
  let M := ((n+1:ℕ):ℝ)^(q-1)
  let A := 8*errorConstant n
  let B (i : Fin n) := scaledDiag v (t*node i) x
  let E := ∑ i : Fin n, ((B i)^q).trace
  have hX : QFBound X 1 := by
    apply CompressedLiftGram.PolynomialDiagonal.diagonal_qf_of_coords
    intro i
    have h := twoValuedPattern_sq_le hd (π i)
    have : 2/(d:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (by omega : 0 < d))).mpr (by exact_mod_cast hd)
    exact (sq_le_one_iff_abs_le_one _).mp (h.trans this)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 := zero_lt_one.trans_le hd1
  have ht : 0< t := Real.rpow_pos_of_pos hd0 _
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  have hE : 0≤ E := Finset.sum_nonneg fun i _ => by
    dsimp only [q]
    rw [dyadic_eq_two_mul]
    exact trace_pow_two_mul_nonneg ((cappedDiagResidual_isSymm _ _ _).smul _) _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 ≤ A := by dsimp [A,errorConstant,node]; positivity
  have hw : 0 ≤ w := Finset.sum_nonneg fun i _ => abs_nonneg _
  change (patternGate z).indicator (fun v => ((projPerp v X)^q).trace) v ≤
    M*(A^q+(2*w)^q)*r^q*((d:ℝ)+E)
  by_cases hg : v ∈ patternGate z
  swap
  · rw [Set.indicator_of_notMem hg]; positivity
  rw [Set.indicator_of_mem hg]
  have hgT : spectralGate v z := hg.1.1
  have hτ (i : Fin n) : 0 < t*node i := mul_pos ht (by unfold node; positivity)
  have hru (i : Fin n) : t*node i ≤ 1 := by
    dsimp only [t]; rw [Real.rpow_neg hd0.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hd0 _),mul_one]
    exact (show node i ≤ n by unfold node; exact_mod_cast i.isLt).trans hbig
  have hscale : 1/(t*Real.sqrt (d:ℝ)) = r := by
    dsimp [r,t]; rw [Real.sqrt_eq_rpow,←Real.rpow_add hd0,one_div,←Real.rpow_neg hd0.le]
    congr 1; ring
  have hrr (i : Fin n) : 1/(t*node i*Real.sqrt (d:ℝ)) ≤ r := by
    rw [←hscale]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht.le (by unfold node; linarith only [Nat.cast_nonneg (α:=ℝ) i.val])) (by positivity)
  let c := fun i : Fin n => (8192+ridgeTrace v (t*node i))/8192
  let b := fun i : Fin n => weight i * c i / (t*node i*Real.sqrt (d:ℝ))
  have hc (i : Fin n) : 0< c i ∧ c i≤2 := by
    have h := gate_ridgeTrace (by omega) hs v hz hu hgT (hτ i) (hru i)
    have h0 := ridgeTrace_nonneg v (hτ i)
    dsimp [c]; constructor <;> linarith
  have hb (i : Fin n) : |b i| ≤ (2*w)*r := by
    have hw' : |weight i| ≤ w := Finset.single_le_sum (fun j _ => abs_nonneg (weight j)) (Finset.mem_univ i)
    have hden := mul_pos (hτ i) (Real.sqrt_pos_of_pos hd0)
    rw [show b i = (weight i*c i)*(1/(t*node i*Real.sqrt (d:ℝ))) by dsimp [b]; ring,
      abs_mul,abs_mul,abs_of_pos (hc i).1,abs_of_pos (one_div_pos.mpr hden)]
    exact mul_le_mul ((mul_le_mul hw' (hc i).2 (hc i).1.le hw).trans_eq (mul_comm _ _)) (hrr i)
      (one_div_pos.mpr hden).le (by positivity)
  have hsum : (∑ i : Fin n, b i • B i) = ∑ i : Fin n, weight i • ridgeMap v (t*node i) X := by
    apply Finset.sum_congr rfl fun i _ => ?_
    have hden := mul_pos (hτ i) (Real.sqrt_pos_of_pos hd0)
    have hpos : 8192+ridgeTrace v (t*node i) ≠ 0 := by linarith [ridgeTrace_nonneg v (hτ i)]
    dsimp only [b,B,scaledDiag,cappedDiagResidual,c,X]
    rw [smul_smul,smul_smul]
    have hi : node i ≠ 0 := ne_of_gt (by unfold node; positivity)
    congr 1; field_simp [hi]
  have hmult := gate_row_sum_sq hd hm v hu hgT
  have herr := projected_matrix_error hn v (ridge_fullGram_loewnerLB_of_traceFree_window (by omega) v hz hu hgT)
    ht.le hX
  have htiny : t^n*(d:ℝ)^4 ≤ (d:ℝ)^(-(1/2)+a) := by
    rw [show t^n = (d:ℝ)^((-a)*n) by rw [Real.rpow_mul hd0.le,Real.rpow_natCast],
      ←Real.rpow_ofNat (d:ℝ) 4,←Real.rpow_add hd0]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have hge : 0 ≤ errorConstant n := by dsimp [errorConstant,node]; positivity
  have hrest : QFBound (projPerp v X - ∑ i : Fin n, b i • B i) (A*r) := by
    rw [hsum,←neg_sub]
    apply herr.neg.mono
    calc _ ≤ (errorConstant n*t^n)*(8*(d:ℝ)^4) :=
               mul_le_mul_of_nonneg_left hmult (by positivity)
         _ = A*(t^n*(d:ℝ)^4) := by dsimp [A]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left htiny hA
  have hh := trace_le_of_sum k (projPerp v X) B b (fun i => (cappedDiagResidual_isSymm _ _ _).smul _)
    hb hrest
  change _ ≤ M*((d:ℝ)*(A*r)^q+((2*w)*r)^q*E) at hh
  apply hh.trans
  change M*((d:ℝ)*(A*r)^q+((2*w)*r)^q*E) ≤ M*(A^q+(2*w)^q)*r^q*((d:ℝ)+E)
  rw [mul_pow A r,mul_pow (2*w) r]
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hM (pow_nonneg hA q)) (pow_nonneg hr.le q)) hE,
    mul_nonneg (mul_nonneg (mul_nonneg hM (pow_nonneg (by positivity : 0≤2*w) q)) (pow_nonneg hr.le q)) hd0.le]

/-- Every permuted two-valued diagonal has the square-root spectral scale for its projected
moments on the seed and off-diagonal windows. The constants are uniform in the permutation. -/
theorem gated_projperm_moment {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) (k : ℕ) {u : ℝ} (hu : 0< u) :
    ∀ᶠ d : ℕ in atTop, ∀ π : Equiv.Perm (Fin d),
      let G := {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        (∀ c, |v c ⬝ᵥ v c-1| ≤ 1/2)}
      let F := fun v : Fin (m d) → Fin d → ℝ =>
        ((projPerp v (Matrix.diagonal (twoValuedPattern d ∘ π)))^(2*2^k)).trace
      Integrable (G.indicator F) (gaussianSample d (m d)) ∧
      (∫ v, G.indicator F v ∂gaussianSample d (m d)) ≤ (d:ℝ)*((d:ℝ)^(-(1/2)+u))^(2*2^k) := by
  let b := u/2
  have hb : 0 < b := half_pos hu
  obtain ⟨n,hn⟩ := exists_nat_gt (6/b)
  have hnb := (div_lt_iff₀ hb).mp hn
  have hn0 : 0< n := by by_contra! h; have h := Nat.eq_zero_of_le_zero h; subst n; norm_num at hnb
  let q := dyadic k
  have hq : 0<(q:ℝ) := by exact_mod_cast dyadic_pos k
  obtain ⟨V,hV,hscaled⟩ := integral_scaled_diag_even (2^k) (by positivity)
  let w := ∑ i : Fin n, |weight i|
  let A := 8*errorConstant n
  let C := ((n+1:ℕ):ℝ)^(q-1)*(A^q+(2*w)^q)
  have hw : 0 ≤ w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA : 0 ≤ A := by dsimp [A,errorConstant,node]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hbig := ((tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (n:ℝ)
  have hslack : 0<(u-b)*(q:ℝ) := mul_pos (by dsimp [b]; linarith) hq
  have hconst := ((tendsto_rpow_atTop hslack).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (C*(1+n*V))
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    refine ⟨by norm_num, by norm_num, Filter.Eventually.of_forall (fun _ => rfl), ?_⟩
    filter_upwards [h.calibrated,h.aspect_range] with d hc hh
    rwa [←hc]
  filter_upwards [feedback_dimensions ha,h.aspect_range,hbig,hconst,eventually_ge_atTop (2:ℕ)]
    with d hdim hz hbig hconst hd
  intro π
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (by omega : 0< d)
  let t := (d:ℝ)^(-b)
  let r := (d:ℝ)^(-(1/2)+b)
  have ht : 0< t := Real.rpow_pos_of_pos hd0 _
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  let μ := gaussianSample d (m d)
  let G := patternGate (d:=d) (m:=m d) (γ d)
  let x := twoValuedPattern d ∘ π
  let F := fun v : Fin (m d) → Fin d → ℝ => ((projPerp v (Matrix.diagonal x))^q).trace
  let f := fun (i : Fin n) (v : Fin (m d) → Fin d → ℝ) => (scaledDiag v (t*node i) x^q).trace
  have hl (i : Fin n) : 0 < t*node i := mul_pos ht (by unfold node; positivity)
  have hl1 (i : Fin n) : t*node i ≤ 1 := by
    dsimp [t]; rw [Real.rpow_neg hd0.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hd0 _),mul_one]
    exact (show node i ≤ n by unfold node; exact_mod_cast i.isLt).trans hbig
  have hI (i : Fin n) : Integrable (f i) μ := by
    simpa only [f,scaledDiag,_root_.smul_pow,Matrix.trace_smul,smul_eq_mul] using
      (u14_integrable_trace_pow (m:=m d) hd (hl i) π q).const_mul ((t*node i*Real.sqrt d)^q)
  have hFint (i : Fin n) : (∫ v, f i v ∂μ) ≤ V*d := by
    have hh := hscaled hd (by exact_mod_cast hdim.2.1 : (m d:ℝ) ≤ (d:ℝ)^2) (hl i) (hl1 i)
    rw [←dyadic_eq_two_mul k] at hh
    simp only [f,μ,scaledDiag,_root_.smul_pow,Matrix.trace_smul,smul_eq_mul,integral_const_mul] at hh ⊢
    dsimp only [x]
    rw [u14_integral_perm]
    exact hh
  have hgm := patternGate_measurable (m:=m d) (by omega : 0< d) (γ d)
  have hFm : Measurable (G.indicator F) := (projected_pattern_measurable _ q).indicator hgm
  have hF0 (v) : 0 ≤ G.indicator F v := by
    apply Set.indicator_nonneg fun v _ => ?_
    dsimp only [F,q]; rw [dyadic_eq_two_mul]
    apply trace_pow_two_mul_nonneg
    rw [projPerp_apply]
    exact (Matrix.isSymm_diagonal _).sub (projS_isSymm v _)
  have hcmp (v : Fin (m d) → Fin d → ℝ) : G.indicator F v ≤ C*r^q*((d:ℝ)+∑ i, f i v) :=
    projperm_compare hd hdim.1 (by exact_mod_cast hdim.2.1) hz.1 hz.2 hb hn0
      (by linarith only [hnb]) hbig k π v
  have hSum := integrable_finsetSum Finset.univ (fun i _ => hI i)
  have hR := ((integrable_const (d:ℝ)).add hSum).const_mul (C*r^q)
  have hLeft : Integrable (G.indicator F) μ :=
    hR.mono' hFm.aestronglyMeasurable (.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 v)]; exact hcmp v)
  rw [←dyadic_eq_two_mul k]
  refine ⟨hLeft,(integral_mono hLeft hR hcmp).trans ?_⟩
  change (∫ v, C*r^q*((d:ℝ)+∑ i, f i v) ∂μ) ≤ _
  rw [integral_const_mul,integral_add (integrable_const _) hSum,integral_const,
    integral_finsetSum _ (fun i _ => hI i)]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hFint i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hh : C*(1+n*V) ≤ (d:ℝ)^((u-b)*(q:ℝ)) := hconst
  have he : r^q * (d:ℝ)^((u-b)*(q:ℝ)) = ((d:ℝ)^(-(1/2)+u))^q := by
    dsimp only [r]
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,←Real.rpow_mul_natCast hd0.le]
    congr 1; ring
  simp only [probReal_univ,one_smul]
  calc
    _ ≤ C*r^q*((d:ℝ)+(n:ℝ)*(V*d)) := mul_le_mul_of_nonneg_left (add_le_add_right hsum _) (by positivity)
    _ = ((d:ℝ)*r^q)*(C*(1+n*V)) := by ring
    _ ≤ ((d:ℝ)*r^q)*(d:ℝ)^((u-b)*(q:ℝ)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [mul_assoc,he]

end EllipsoidFitting.Window.SeedTracefree

end
