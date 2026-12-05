import proof.polynomial.vertical.deleted.active_fourth
import proof.polynomial.vertical.fresh.pin_transfer
import proof.initial.ridge_receiver_moment

/-!
# Two blocks

Centered active-row lift of a random independent passive source
-/

/-! ## `selected` -/

section

/-! # Centered active-row lift of a random independent passive source -/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Progress.InitialInsertion OriginalEstimatesProof FreshQuadraticGate CompressedLiftGram
variable {d m n k : ℕ}

noncomputable def centeredMeasuredSum (A : Mat d) (v : RowStat d k) : Mat d :=
  ∑r : Fin k,activeSummand A (v r)

private theorem centered_sum_poly (A : Mat d) : polyEntries (centeredMeasuredSum (k:=k) A) := by
  intro i j
  simp only [centeredMeasuredSum,Matrix.sum_apply]
  exact IsPolyFn.sum _ (fun r _ => activeSummand_poly A r i j)

theorem centered_sum_squared (hd : 0< d) (hk : k≤ d^2) (A : Mat d)
    (hs : A.IsSymm) (hz : ∀i,A i i=0) :
    (∫v : RowStat d k,‖centeredMeasuredSum A v‖^2 ∂gaussianSample d k)≤
      Real.sqrt (2^45/(d:ℝ))*frobInner A A := by
  let Z := centeredMeasuredSum (k:=k) A
  have hp : polyEntries Z := centered_sum_poly A
  have hc := continuous_polynomial_matrix Z hp
  have hsZ (v) : (Z v).IsSymm := by
    change (∑r : Fin k,activeSummand A (v r))ᵀ=_
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl (fun r _ => ((measuredRow_symm A (v r)).sub (hs.smul _)).eq)
  have h4 := centered_measured_rows_fourth hd A hs hz (Finset.univ : Finset (Fin k)) (by simpa)
  have hm := (integral_mono (integrable_polynomial_matrix_norm_pow Z hp 4) (IsPolyFn.trace_pow hp 4).integrable
    (fun v => norm_even_le_symmetric_trace (hsZ v) (by decide : 0<2))).trans h4
  let B := Real.sqrt (2^45/(d:ℝ))*frobInner A A
  have hb : 0≤ B := mul_nonneg (Real.sqrt_nonneg _) (frobInner_self_nonneg _)
  have hb2 : B^2=(2^45/(d:ℝ))*(frobInner A A)^2 := by
    dsimp only [B]; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h := integral_mul_le_of_square_integral_le (gaussianSample d k)
    (f:=fun _ => (1:ℝ)) (g:=fun v => ‖Z v‖^2) (A:=1) (B:=B)
    aestronglyMeasurable_const (hc.norm.pow 2).aestronglyMeasurable (fun _ => zero_le_one)
    (fun _ => sq_nonneg _) (integrable_const _) (by simpa only [←pow_mul] using integrable_polynomial_matrix_norm_pow Z hp 4)
    zero_le_one hb (by simp) (by rw [hb2];simpa only [←pow_mul] using hm)
  simpa only [one_mul] using h

theorem selected_centered_measured_energy (hd : 0< d) (hk : k≤ d^2) (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m)
    (hef : ∀ a b,e a≠f b) (Y : RowStat d n → Mat d) (pY : polyEntries Y)
    (hs : ∀w,(Y w).IsSymm) (hz : ∀w i,Y w i i=0) :
    let X := fun v : RowStat d m => centeredMeasuredSum (Y (fun i => v (e i))) (fun j => v (f j))
    Integrable (fun v => ‖X v‖^2) (gaussianSample d m) ∧
    (∫v,‖X v‖^2 ∂gaussianSample d m)≤ Real.sqrt (2^45/(d:ℝ))*(∫w,frobInner (Y w) (Y w) ∂gaussianSample d n) := by
  intro X
  let hp := selected_blocks_preserving (d:=d) e f hef
  let Z := fun t : RowStat d n × RowStat d k => ‖centeredMeasuredSum (Y t.1) t.2‖^2
  have cY := continuous_polynomial_matrix Y pY
  have hZ : Continuous Z := by
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [centeredMeasuredSum,Matrix.sum_apply,activeSummand,measuredRow,offdiagRow,
      offdiagProjection_apply,SeedAlgebra.seedOffDiag,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
    apply continuous_finsetSum
    intro r _
    split <;> fun_prop
  have hB (t) := centered_sum_squared hd hk (Y t) (hs t) (hz t)
  have ht := ((poly_frob pY pY).integrable.const_mul (Real.sqrt (2^45/(d:ℝ)))).mono'
    hZ.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (.of_forall fun t => by rw [Real.norm_of_nonneg (integral_nonneg fun v => sq_nonneg _)];exact hB t)
  have hint : Integrable Z ((gaussianSample d n).prod (gaussianSample d k)) := by
    apply (integrable_prod_iff hZ.aestronglyMeasurable).mpr
    simpa only [Z,Real.norm_of_nonneg (sq_nonneg _)] using
      And.intro (Filter.Eventually.of_forall fun t => integrable_polynomial_matrix_norm_pow _ (centered_sum_poly (k:=k) (Y t)) 2) ht
  refine ⟨by simpa only [Function.comp_def] using hp.integrable_comp_of_integrable hint,?_⟩
  have he := integral_map (μ:=gaussianSample d m) (f:=Z) hp.measurable.aemeasurable hZ.aestronglyMeasurable
  rw [hp.map_eq,integral_prod Z hint] at he
  exact he.symm.le.trans ((integral_mono ht ((poly_frob pY pY).integrable.const_mul _) hB).trans_eq (integral_const_mul _ _))

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
