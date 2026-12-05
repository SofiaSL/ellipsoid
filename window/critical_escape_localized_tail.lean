import window.critical_escape_volume_prices
import window.critical_escape_minimum_stratum
import window.critical_escape_late_cost

/-! # Large deficits in the suffix-restricted fourth trace

Localizing each copy to its actual word volume controls the absolute sum of
all fourth-trace terms of deficit at least seven on the calibrated escape
horizon. The remaining signed sum has only deficits two through six. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins HorizontalTasks
open private eventually_scaled_power escape_length_decay from window.critical_escape_minimum_stratum
open private eventually_power_cap from window.critical_profile_escape_rate

private theorem sum_masked_strata {q r : ℕ} (hr : r ≤ q) {ι : Type*} [Fintype ι] (D : ι → ℕ) (P : ι → Prop)
    [DecidablePred P] (w : (Fin 4 → Bool) → ι → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ C z, q ≤ z → 16*(∑ x, if P x ∧ D x=z then w C x else 0) ≤ A*(1/2:ℝ)^(z-r)) :
    (∑ C, ∑ x, if P x ∧ q ≤ D x then w C x else 0) ≤ 2*A := by
  let Z := (Finset.univ.image D).filter (q ≤ ·)
  have hsum C : (∑ z ∈ Z, ∑ x, if P x ∧ D x=z then w C x else 0) =
      ∑ x, if P x ∧ q ≤ D x then w C x else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    have hZ : D x ∈ Z ↔ q ≤ D x := by simp [Z]
    by_cases hp : P x <;> simp [hp,hZ]
  have hper C : 16*(∑ x, if P x ∧ q ≤ D x then w C x else 0) ≤ 2*A := by
    rw [←hsum,Finset.mul_sum]
    exact finite_low_excess_mass_le hA r Z (fun _ hz => hr.trans (Finset.mem_filter.mp hz).2) _
      (fun z hz => h C z (Finset.mem_filter.mp hz).2)
  have hall := Finset.sum_le_sum (s:=Finset.univ) (fun C _ => hper C)
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hall
  have hc : Fintype.card (Fin 4 → Bool) = 16 := by simp
  rw [hc] at hall
  norm_num only [Nat.cast_ofNat] at hall
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<16)).mp hall

/-- Absolute sum of the realized-volume restricted native Wick terms at
deficits at or above the specified threshold. -/
noncomputable def volumeTailFourth (q d m n N : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if everyGroupVolume N (alternatingFlip 2) X.trees ∧ q ≤ (dimensionDeficit X.trees X.pattern).toNat
    then |collisionFourthTerm d m C X| else 0

/-- Realized-volume tail starting with deficit seven. -/
noncomputable abbrev volumeLargeFourth := volumeTailFourth 7

/-- Sum a geometrically decreasing sequence of sorted profile estimates
over all realized-volume Wick terms above the chosen threshold. -/
theorem volume_fourth_of_sorted_strata {q r d m n N S : ℕ} {A : ℝ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (hs : ∀t∈f.support,t.cost ≤ S) (hr : r ≤ q) (hA : 0 ≤ A)
    (hprice : ∀ z, q ≤ z → 16*16^(12*z+36)*(∑ Q : SortedSharedProfile z m d,
      sortedMaskedProfileMass N f n (groupVolumeMask N) Q) ≤ A*(1/2:ℝ)^(z-r)) :
    volumeTailFourth q d m n N f ≤ 2*A := by
  apply sum_masked_strata hr (fun X : SupportedOriginalWickInput f (4*(n+2)) => (dimensionDeficit X.trees X.pattern).toNat)
    (fun X => everyGroupVolume N (alternatingFlip 2) X.trees) (fun C X => |collisionFourthTerm d m C X|) hA
  intro C z hz
  have hw := volume_wick_stratum_le_sorted (n:=n) (N:=N) (z:=z) (m:=m) hd f hs C
  exact (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤16)).trans (by simpa only [mul_assoc] using hprice z hz)

/-- Finite large-deficit bound with the floor on the deficit already summed. -/
theorem volume_large_fourth_bound {d m n N S : ℕ} {γ : ℝ} (hd : 0 < d) (hN : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hcap : 2*recoveredProfileConstant*(N:ℝ)^4 ≤ d) :
    volumeLargeFourth d m n N f ≤ 64*recoveredProfileConstant^10*(N:ℝ)^30/(d:ℝ)^6 := by
  let A := 32*recoveredProfileConstant^10*(N:ℝ)^30/(d:ℝ)^6
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply (volume_fourth_of_sorted_strata (r:=2) hd f hs (by decide : 2 ≤ 7) hA
    (fun z hz => volume_sorted_geometric hd hN hm hmN hdN hγ hcal f hf hv hcap hz)).trans_eq
  dsimp only [A]; ring

/-- Large realized-volume deficits have a summable fourth-root budget on
the calibrated horizon at every positive endpoint parameter. -/
theorem calibrated_volume_large_fourth {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : exponent ε < p) (hp : p < 1/6) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, volumeLargeFourth d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  let N := fun d => suffixVolumeCap ε d ((witness hε hu).size d)
  let B := recoveredProfileConstant
  have hB : 0 ≤ B := by unfold B recoveredProfileConstant; positivity
  have hN := calibrated_suffix_volume_le_rpow hε hu hκ
  have hdim := eventually_power_cap (N:=N) 1 16 (by norm_num; linarith : (1:ℝ)*p<1) hN
  have hcap := eventually_power_cap (N:=N) 4 (2*B) (by linarith : (4:ℝ)*p<1) hN
  have hlarge := eventually_scaled_power (X:=N) (64*B^10) 30 6 (b:=-4*p) (by norm_num; linarith) hN
  filter_upwards [calibrated_profile_inputs hε hu fam,hdim,hcap,hlarge] with d hf hdN hc h n
  have hdim : 16*N d ≤ d := by rw [pow_one] at hdN; exact_mod_cast hdN
  have hnone : 1 ≤ N d := by
    apply Nat.one_le_ceil_iff.mpr
    unfold wordCostBudget
    positivity [witnessCutoff_pos]
  obtain ⟨hd,hm,hdm,hf,hs,hv,_⟩ := hf
  exact (volume_large_fourth_bound hd hnone hm (hdim.trans hdm) hdim (by unfold aspect; positivity)
    (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    _ hf hs hv hc).trans h

/-- Signed suffix-restricted fourth moment from deficit two up to the
chosen threshold (exclusive) at location `n+2`. -/
noncomputable def suffixBelowFourth (q : ℕ) (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
    if everySuffixFits ε d (alternatingFlip 2) X.trees ∧
      2 ≤ (dimensionDeficit X.trees X.pattern).toNat ∧ (dimensionDeficit X.trees X.pattern).toNat < q then collisionFourthTerm d m C X else 0

private theorem suffix_fourth_le_bounded_add_volume {q d m S n : ℕ} {ε : ℝ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (hs : ∀t∈f.support, t.cost ≤ S) (hn : n+2 < levels ε d) :
    (∫ v : Fin m → Fin d → ℝ, let A := suffixCostCollision ε f n v
      ((A*A.transpose)^2).trace ∂gaussianSample d m) ≤
      suffixBelowFourth q ε d m n f + volumeTailFourth q d m (n+1) (suffixVolumeCap ε d S) f := by
  rw [suffix_fourth_eq_wick,suffixBelowFourth,volumeTailFourth,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  by_cases hzero : collisionFourthTerm d m C X = 0
  · simp [hzero]
  have hz := collisionFourthTerm_deficit hd C X hzero
  by_cases hfit : everySuffixFits ε d (alternatingFlip 2) X.trees
  · by_cases hsmall : (dimensionDeficit X.trees X.pattern).toNat < q
    · simp [hfit,hsmall,show 2 ≤ (dimensionDeficit X.trees X.pattern).toNat by omega,
        show ¬q ≤ (dimensionDeficit X.trees X.pattern).toNat by omega]
    · have hvol := everySuffixFits_volume hs hn (alternatingFlip 2) X.1 hfit
      simpa [hfit,show everyGroupVolume (suffixVolumeCap ε d S) (alternatingFlip 2) X.trees from hvol,
        hsmall,show q ≤ (dimensionDeficit X.trees X.pattern).toNat by omega] using le_abs_self (collisionFourthTerm d m C X)
  · simp only [hfit,false_and,ite_false,zero_add]
    split_ifs <;> positivity

end EllipsoidFitting.Window.ProfileEscape
