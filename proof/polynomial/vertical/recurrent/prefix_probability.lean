import proof.polynomial.vertical.diagonal_response
import graph.polynomial.vertical.recurrent_normal
import proof.polynomial.vertical.recurrent.radial
import proof.polynomial.vertical.recurrent.prefix_bounds

/-!
# Prefix probability

The finite newest-root prefix errors at polynomial degree
-/

/-! ## `prefix_probability` -/

section

/-! # The finite newest-root prefix errors at polynomial degree -/

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSourceMoments
  VerticalLongFiniteCoefficients CompressedLiftGram MPInverse HorizontalMPEvolution
  MPInsertion.GaussianIBP RemainingScaffold.InitialInsertion RemainingScaffold.InitialUsedColumn
  RemainingScaffold.FreshQuadraticGate VerticalTailVariance HorizontalSpaceSupport
  RadialGaussianStein

noncomputable def rootPrefixErrors {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : ℝ :=
  ∑r : Fin (L+1), let U := aeval (offdiagGram v) (rawPrimitivePrefixPolynomial γ (L-r.val))
    let S := sourceMap H (newestRootDepth r.val)
    ‖offdiagLift v ((U-(offdiagGram v)⁻¹)*ᵥrootRadialCoordinates S v)‖ +
      ‖offdiagLift v (U*ᵥinitialUsedColumnCoordinates S v)‖

theorem root_response_norm_le {d m : ℕ} (hd : d≠0) (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    ‖rootSingleCombinedRawResponse H v γ (L+1)‖ ≤
      (∑r : Fin (L+1),‖∑i,(sqRadius (v i)-1) •
        initialFreshInverseRootCoefficient (sourceMap H (newestRootDepth r.val)) v i‖)+rootPrefixErrors H v γ L := by
  rw [root_response_eq_prefix]
  apply (norm_sum_le _ _).trans
  unfold rootPrefixErrors
  rw [←Finset.sum_add_distrib]
  rw [←Fin.sum_univ_eq_sum_range _ (L+1)]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul,Real.norm_eq_abs,abs_pow,abs_neg,abs_one,one_pow,one_mul,root_prefix_eq_inverse_add_errors hd]
  apply (norm_sub_le _ _).trans
  exact (add_le_add (norm_add_le _ _) le_rfl).trans_eq (add_assoc _ _ _)

theorem root_prefix_errors_failure {d n D S : ℕ} (hd : 0< d) {γ B δ : ℝ}
    (hg : 1/4≤γ) (hu : γ≤3/4) (hcal : ((n+1:ℕ):ℝ)/(d:ℝ)^2 ≤ γ/2) (hm' : n+1≤ d^2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (L : ℕ) (hδ : 0<δ) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1+L
    gaussianSample d (n+1) {v | QFBound (offdiagGram v-(1+γ) • (1:Mat (n+1)))
      (2*Real.sqrt γ*(1001/1000:ℝ)) ∧ (∀i,sqRadius (v i)∈Set.Icc (1/2:ℝ) 2) ∧ δ< rootPrefixErrors H v γ L} ≤
      ENNReal.ofReal ((2:ℝ)^136*100000^2*(L+1:ℝ)^8*(D+1:ℝ)^2*B^2*
        ((d:ℝ)^3*(15/16:ℝ)^(2*L)+(V+2:ℝ)^12/d)/δ^2) := by
  intro H V
  let μ := gaussianSample d (n+1)
  let ρ : ℝ := 15/16
  let C := 16*(100000:ℝ)^2*(L+1:ℝ)^6
  let G := fun j : Fin (L+1) => sourceMap H (newestRootDepth j.val)
  let E := fun (j : Fin (L+1)) (v : Fin (n+1) → Fin d → ℝ) => ∑i,(initialUsedColumnCoordinates (G j) v i)^2
  let Y := fun j (v : Fin (n+1) → Fin d → ℝ) => (ρ^(L-j.val))^2*deletedRadialEnergy (G j) v + E j v
  let M := (n+1:ℝ)*(8*(D+1:ℝ)^2*B^2*d)*ρ^(2*L) +
    (V+1:ℝ)^2*(2:ℝ)^131*(V+2:ℝ)^10*(D+1:ℝ)^2*B^2/d
  have hρ : 0≤ρ := by norm_num [ρ]
  have hC : 0≤ C := by dsimp [C]; positivity
  have hγ : 0≤γ := by linarith
  have hcn : (n:ℝ)/(d:ℝ)^2≤γ/2 := (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.le_succ n : (n:ℝ)≤((n+1:ℕ):ℝ)) (sq_nonneg _)).trans hcal
  have hZ (j : Fin (L+1)) := deleted_radial_energy (D:=D) hd hγ hcn f hf hm b hb j.val
  have hi (j : Fin (L+1)) : Integrable (E j) μ := used_source_integrable H
    (horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace _ _ _ hf)) _
  have hy (j : Fin (L+1)) : Integrable (Y j) μ := ((hZ j).1.const_mul _).add (hi j)
  have hyn (j) (v) : 0≤ Y j v := by
    apply add_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => frobInner_self_nonneg _))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hM (j : Fin (L+1)) : (∫v,Y j v ∂μ) ≤ M := by
    have hj : j.val≤ L := by omega
    have hc : (ρ^(L-j.val))^2*γ^j.val ≤ ρ^(2*L) := calc
      _ ≤ (ρ^(L-j.val))^2*(ρ^2)^j.val :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ (by dsimp [ρ]; linarith) _) (sq_nonneg _)
      _ = _ := by rw [←pow_mul,←pow_mul,←pow_add]; congr 1; omega
    have hu' := used_source_energy (D:=D) hd hγ (by linarith) hcal hm' f hf hs hm b hb (newestRootDepth j.val)
    simp only [newestRootDepth_cost] at hu'
    dsimp only [Y]
    rw [integral_add ((hZ j).1.const_mul _) (hi j),integral_const_mul]
    apply add_le_add
    · apply (mul_le_mul_of_nonneg_left (hZ j).2 (sq_nonneg _)).trans
      nlinarith only [mul_le_mul_of_nonneg_right hc (show 0≤(n+1:ℝ)*(8*(D+1:ℝ)^2*B^2*d) by positivity)]
    · apply hu'.trans
      have hdim : (3*(D*S)+1+j.val : ℕ)≤ V := Nat.add_le_add_left hj _
      gcongr
  have hdim1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hn : (n+1:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm'
  let W := fun v : Fin (n+1) → Fin d → ℝ => (2*(L+1:ℝ)*C)*∑j,Y j v
  have hW : Integrable W μ := (integrable_finsetSum _ fun j _ => hy j).const_mul _
  have hiW : (∫v,W v ∂μ) ≤ 2*(L+1:ℝ)^2*C*M := by
    dsimp only [W]
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => hy j)]
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hM j)) (by positivity)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  apply ((hW.div_const (δ^2)).measure_le_integral (.of_forall (fun v => div_nonneg
    (mul_nonneg (by positivity : 0≤2*(L+1:ℝ)*C) (Finset.sum_nonneg fun j _ => hyn j v)) (sq_nonneg δ)))
    (fun v hv => ?_)).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right (hiW.trans ?_) (sq_nonneg δ)
    have hv1 : (V+1:ℝ)≤ V+2 := by linarith
    have hup : (V+1:ℝ)^2*(V+2:ℝ)^10 ≤ (V+2:ℝ)^12 := calc
      _ ≤ (V+2:ℝ)^2*(V+2:ℝ)^10 := by gcongr
      _ = _ := by ring
    have hnum : M ≤ (2:ℝ)^131*(D+1:ℝ)^2*B^2*((d:ℝ)^3*ρ^(2*L)+(V+2:ℝ)^12/d) := by
      dsimp only [M]
      rw [mul_add]
      apply add_le_add
      · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)).trans
        nlinarith only [show 0 ≤ (d:ℝ)^3*ρ^(2*L)*(D+1:ℝ)^2*B^2 by positivity]
      · calc
          _ = ((2:ℝ)^131*(D+1:ℝ)^2*B^2)*((V+1:ℝ)^2*(V+2:ℝ)^10)/d := by ring
          _ ≤ ((2:ℝ)^131*(D+1:ℝ)^2*B^2)*(V+2:ℝ)^12/d := by gcongr
          _ = _ := by ring
    apply (mul_le_mul_of_nonneg_left hnum (by positivity : 0≤2*(L+1:ℝ)^2*C)).trans
    dsimp only [C,ρ]
    nlinarith only [show 0≤100000^2*(L+1:ℝ)^8*(D+1:ℝ)^2*B^2*
      ((d:ℝ)^3*(15/16:ℝ)^(2*L)+(V+2:ℝ)^12/d) by positivity]
  · apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
    rw [one_mul]
    have hpow := pow_le_pow_left₀ hδ.le hv.2.2.le 2
    apply hpow.trans
    let U := fun j : Fin (L+1) => aeval (offdiagGram v) (rawPrimitivePrefixPolynomial γ (L-j.val))
    let F := fun j => ‖offdiagLift v ((U j-(offdiagGram v)⁻¹)*ᵥrootRadialCoordinates (G j) v)‖
    let A := fun j => ‖offdiagLift v (U j*ᵥinitialUsedColumnCoordinates (G j) v)‖
    have hh (j) : (F j+A j)^2 ≤ 2*C*Y j v := by
      have hj : (L-j.val:ℕ)≤ L := Nat.sub_le _ _
      have hj' : (((L-j.val:ℕ):ℝ)+1)≤(L:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hj
      have hz := root_radial_coordinates_sq_annulus (G j) v hv.2.1
      have hP := root_prefix_error_norm hg hu hv.1 (L-j.val)
      have hP' := root_prefix_norm hg hu hv.1 (L-j.val)
      have he : (F j)^2 ≤ C*((ρ^(L-j.val))^2*deletedRadialEnergy (G j) v) := by
        apply (root_lift_norm_sq v hg hu hv.1 _ _).trans
        apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hP 2) (by norm_num))
          hz (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
        calc
          _ ≤ 4*(100000*((L:ℝ)+1)^3*ρ^(L-j.val))^2*(4*deletedRadialEnergy (G j) v) := by
            have hZ' : 0≤ deletedRadialEnergy (G j) v := Finset.sum_nonneg fun i _ => frobInner_self_nonneg _
            gcongr
          _ = _ := by dsimp only [C]; ring
      have hused : (A j)^2 ≤ C*E j v := by
        apply (root_lift_norm_sq v hg hu hv.1 _ _).trans
        have hN : ‖U j‖ ≤ 20000*(L+1:ℝ)^2 := hP'.trans (by gcongr)
        have hC' : 4*(20000*(L+1:ℝ)^2)^2 ≤ C := by
          have hp := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) L] : 1≤(L+1:ℝ)) (by decide : 4≤6)
          dsimp [C]
          nlinarith only [hp,pow_nonneg (by positivity : 0≤(L+1:ℝ)) 6]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN 2)
          (by norm_num)).trans hC') (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [Y]
      nlinarith only [he,hused,sq_nonneg (F j-A j)]
    change (∑j,(F j+A j))^2 ≤ _
    apply (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun j => F j+A j)).trans
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hh j)) (Nat.cast_nonneg _)).trans_eq
    simp only [←Finset.mul_sum,Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,W]
    ring

theorem root_prefix_errors_failure_pos {d m D S : ℕ} (hd : 0< d) (hmpos : 0 < m) {γ B δ : ℝ}
    (hg : 1/4≤γ) (hu : γ≤3/4) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hm' : m≤ d^2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (L : ℕ) (hδ : 0<δ) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1+L
    gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1:Mat m))
      (2*Real.sqrt γ*(1001/1000:ℝ)) ∧ (∀i,sqRadius (v i)∈Set.Icc (1/2:ℝ) 2) ∧ δ< rootPrefixErrors H v γ L} ≤
      ENNReal.ofReal ((2:ℝ)^136*100000^2*(L+1:ℝ)^8*(D+1:ℝ)^2*B^2*
        ((d:ℝ)^3*(15/16:ℝ)^(2*L)+(V+2:ℝ)^12/d)/δ^2) := by
  cases m with
  | zero => omega
  | succ n => exact root_prefix_errors_failure hd hg hu hcal hm' f hf hs hm b hb L hδ

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
