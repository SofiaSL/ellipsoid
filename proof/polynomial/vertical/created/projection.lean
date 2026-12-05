import proof.polynomial.vertical.secondary.free
import proof.polynomial.vertical.canonical_lift
import proof.polynomial.vertical.secondary.joint
import proof.vertical.long_single_created
import proof.polynomial.vertical.created.witness
import proof.polynomial.vertical.created.absolute
import proof.polynomial.vertical.projected.split
import graph.vertical.used.boundary_words
import proof.polynomial.vertical.fresh.pin_transfer
import proof.polynomial.vertical.feedback
import proof.polynomial.vertical.projected.hessian_energy
import proof.vertical.long_single_ward
import graph.vertical.universal_wrap_differential
import graph.vertical.occupied_receiver_transfer
import graph.vertical.source.boundary_derivatives
import graph.compressed.mp_inverse_identity
import graph.horizontal.mp_signed_graph_telescope
import proof.vertical.long_single_normal
import proof.vertical.long_single_defect_moment
import proof.polynomial.vertical.derivative
import graph.vertical.signed_normal_occupied_high_moment
import proof.polynomial.vertical.double
import proof.polynomial.vertical.column.pin_modes
import proof.vertical.long_single_initial_root_moment
import proof.polynomial.vertical.propagated_constraints

/-!
# Projection

Uniform energy of the free Jacobi sequence, including its positive-depth operator norms
-/

/-! ## `jacobi` -/

section

/-! # Uniform energy of the free Jacobi sequence, including its positive-depth operator norms -/
open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
open PatternExpansion ProperRecursion JacobiKernel OriginalEstimatesProof
variable {ι : Type*} [Fintype ι] {d m N : ℕ}

abbrev FreeJacobiIndex (L : ℕ) := (Option (Fin L) ⊕ Bool) ⊕ Fin L

noncomputable def freeJacobiTest (τ : ι→ FramedShape) (w : ι→ℝ) (γ : ℝ) (L : ℕ)
    (v : Fin m→ Fin d→ℝ) : FreeJacobiIndex L → ℝ :=
  let Y := familyWrap v τ w
  fun x=>match x with
  | .inl (.inl none) => frobInner (seedForcing v γ Y) (seedForcing v γ Y)
  | .inl (.inl (some j)) => frobInner (mpForcing v γ Y j) (mpForcing v γ Y j)
  | .inl (.inr false) => frobInner (Y L) (Y L)
  | .inl (.inr true) => frobInner (Y (L+1)) (Y (L+1))
  | .inr j => ‖Y (j.val+1)‖^2

theorem freeJacobiTest_nonneg (τ : ι→ FramedShape) (w : ι→ℝ) (γ : ℝ) (L : ℕ)
    (v : Fin m→ Fin d→ℝ) (x : FreeJacobiIndex L) :
    0≤ freeJacobiTest τ w γ L v x := by
  rcases x with ((_|j)|(_|_))|j <;> first | exact frobInner_self_nonneg _ | exact sq_nonneg _

theorem freeJacobiTest_integrable (τ : ι→ FramedShape) (w : ι→ℝ) (γ : ℝ) (L : ℕ)
    (hL : 0< L) (x : FreeJacobiIndex L) :
    Integrable (fun v : Fin m→ Fin d→ℝ=>freeJacobiTest τ w γ L v x) (gaussianSample d m) := by
  have hst (j : ℕ) (a b : Fin d) : IsPolyFn (fun v : Fin m→ Fin d→ℝ=>familyWrap v τ w (j+1) a b) :=
    base_polynomial (fun i=>(FramedShape.stem (j+1) (τ i)).toShape) w a b
  rcases x with ((_|j)|(_|_))|j
  · apply integrable_frob
    intro a b
    simp only [seedForcing_familyWrap,seedForcing_framedWrap_eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun i _=>(IsPolyFn.sum _ (fun u _=>((freeTermShape (τ i) u).matrix_isPolyFn a b).smul _)).smul _
  · apply integrable_frob
    intro a b
    simp only [mpForcing_familyWrap,mpForcing_framedWrap_eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun i _=>(IsPolyFn.sum _ (fun u _=>((wrapTermShape (τ i) j u).matrix_isPolyFn a b).smul _)).smul _
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    exact integrable_frob (hst s)
  · exact integrable_frob (hst L)
  · exact integrable_polynomial_matrix_norm_pow _ (hst j) 2

private theorem free_price {d N : ℝ} (hd : 1≤ d) (hN : 1≤ N) :
    let P := 2^60*(N+1)^6/Real.sqrt d
    2*(64^2*256*10^4*N^6/d)+2*(2*N/d^2)^2≤ P ∧
    2*(64^2*256*10^4*N^6/d)+4*(13*N/d)^2+4*(8*N/d)^2≤ P ∧
    Real.sqrt (2^45/d)*(32*(N+1)^3)^2≤ P ∧ 1/d≤ P := by
  intro P
  have hd0 := zero_lt_one.trans_le hd
  have he : Real.sqrt d≤ d := (Real.sqrt_le_iff.mpr ⟨hd0.le,le_self_pow₀ hd (by decide : 2≠0)⟩)
  have hs := Real.sqrt_pos.mpr hd0
  have hN0 := zero_le_one.trans hN
  have hpow : N^2≤ N^6 := pow_le_pow_right₀ hN (by decide)
  have hdiv : 1/d≤1/Real.sqrt d := one_div_le_one_div_of_le hs he
  have hNs : N^6≤(N+1)^6 := by gcongr;linarith
  have hrat (a : ℝ) : (a*N/d)^2≤ a^2*N^6/d := by
    rw [div_pow,mul_pow]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hd0 (le_self_pow₀ hd (by decide : 2≠0)))
  have htwo : (2*N/d^2)^2≤(2*N/d)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hd0 (le_self_pow₀ hd (by decide : 2≠0))
  have hprice : 2^60*N^6/d≤ P :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNs (by norm_num : (0:ℝ)≤2^60)) hd0.le).trans
      (div_le_div_of_nonneg_left (by positivity) hs he)
  have hsq : Real.sqrt (2^45/d)≤2^23/Real.sqrt d := by
    rw [Real.sqrt_div (by positivity)]
    apply div_le_div_of_nonneg_right _ hs.le
    apply (Real.sqrt_le_iff).mpr
    norm_num
  refine ⟨?_ , ?_, ?_, ?_⟩
  · apply le_trans _ hprice
    apply (add_le_add_right (mul_le_mul_of_nonneg_left (htwo.trans (hrat 2)) (by norm_num : (0:ℝ)≤2)) _).trans
    simp only [←mul_div_assoc,←add_div]
    apply div_le_div_of_nonneg_right _ hd0.le
    nlinarith only [pow_nonneg hN0 6]
  · apply le_trans _ hprice
    apply (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (hrat 13) (by norm_num : (0:ℝ)≤4)) _) (mul_le_mul_of_nonneg_left (hrat 8) (by norm_num : (0:ℝ)≤4))).trans
    simp only [←mul_div_assoc,←add_div]
    apply div_le_div_of_nonneg_right _ hd0.le
    nlinarith only [pow_nonneg hN0 6]
  · apply (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans
    dsimp only [P]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hs.le
    calc _ = (2^23*32^2)*(N+1)^6 := by ring
         _ ≤ _ := by gcongr; norm_num
  · apply hdiv.trans
    exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith only [hN]))) hs.le

theorem freeJacobiTest_energy (τ : ι→ FramedShape) (w : ι→ℝ) (γ : ℝ) (L : ℕ) (hL : 0< L)
    (ha : ∀i,GeometricWord.Admissible (τ i).toShape) (hf : ∀i,CreatedFree (τ i).toShape)
    (hi : ∀i u a,(τ i).toShape.index u a≤6)
    (hγ : 1/4≤γ) (hu : γ≤1) (hd : 1≤ d) (hN : 1≤ N) (hm : m≤ d^2)
    (hcal : γ=2*(m:ℝ)/(d:ℝ)^2) (hlarge : 300*(N:ℝ)≤ d) (htail : γ^L≤1/(d:ℝ))
    (hvol : ∀i,(τ i).squares+((τ i).interior+2)+2*L+6≤ N) (x : FreeJacobiIndex L) :
    let Z := baseField (d:=d) (m:=m) (fun i=>(τ i).toShape) (fun i=>|w i|)
    (∫v,freeJacobiTest τ w γ L v x ∂gaussianSample d m)≤
      (2^60*(N+1:ℝ)^6/Real.sqrt d)*(∫v,frobInner (Z v) (Z v) ∂gaussianSample d m) := by
  intro Z
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hcal' : (m:ℝ)=γ/2*(d:ℝ)^2 := by rw [hcal];field_simp
  have hp := free_price (Nat.one_le_cast.mpr hd) (Nat.one_le_cast.mpr hN)
  have hpos : 0≤∫v,frobInner (Z v) (Z v) ∂gaussianSample d m := integral_nonneg (fun v=>frobInner_self_nonneg (Z v))
  have hγ0 : 0≤γ := by linarith only [hγ]
  have hb i (j : ℕ) (hj : j≤ L) :
      (FramedShape.stem j (τ i)).squares+1≤ N ∧ (FramedShape.stem j (τ i)).interior+2+2≤ N := by
    rw [FramedShape.stem_squares,FramedShape.stem_interior]
    have h:=hvol i
    omega
  rcases x with ((_|j)|b)|j
  · exact (integral_free_forcing τ w γ ha hf hi hd hN hm hcal' (fun i=>(hb i 0 (Nat.zero_le _)).1)
      (fun i=>(hb i 0 (Nat.zero_le _)).2)).trans (mul_le_mul_of_nonneg_right hp.1 hpos)
  · exact (integral_later_forcing_unoriented τ w γ j ha hi hγ hu hd hN hm hcal' hlarge
      (fun i=>(hb i _ j.isLt).1) (fun i=>(hb i _ j.isLt).2)).trans (mul_le_mul_of_nonneg_right hp.2.1 hpos)
  · have ht (s : ℕ) (hs : L ≤ s) (hs0 : 0 < s) :
        (∫v : Fin m→ Fin d→ℝ,frobInner (familyWrap v τ w s) (familyWrap v τ w s) ∂gaussianSample d m) ≤ (2^60*(N+1:ℝ)^6/Real.sqrt d)*(∫v,frobInner (Z v) (Z v) ∂gaussianSample d m) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0.ne'
      exact (Canonical.integral_stem_base τ w hd hcal (j+1)).trans (mul_le_mul_of_nonneg_right
        (((pow_le_pow_of_le_one hγ0 hu hs).trans htail).trans hp.2.2.2) hpos)
    cases b
    · exact ht L le_rfl hL
    · exact ht (L+1) (Nat.le_succ _) (by omega)
  · have he := Canonical.stem_operator_energy hd hm τ w j N
      (fun i=>by have h:=(hb i j j.isLt.le).1;omega)
      (fun i=>by have h:=(hb i j j.isLt.le).2;omega)
    rw [←hcal] at he
    apply he.trans
    calc _ = (Real.sqrt (2^45/(d:ℝ))*(32*(N+1:ℝ)^3)^2)*γ^j.val*(∫v,frobInner (Z v) (Z v) ∂gaussianSample d m) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hγ0 hu)).trans hp.2.2.1) hpos

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

end
