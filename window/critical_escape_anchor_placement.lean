import window.critical_escape_sparse_volume
import window.critical_escape_anchor_price

/-! # Profile placements with prescribed exterior tail columns

When a tail's Fourier table has a column of degree one among its prescribed
pins, fixing that column as a word endpoint saves one placement power. The
sixteen possible sets of anchored tails have dimension-independent total cost.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalChainMoments HorizontalPins VerticalTailVariance
open private groupConstant placementConstant groupNumerator placement_of_volume_powers
  signed_volume_price_with_heads from window.critical_escape_sparse_volume

/-- Select the complete tail of each copy in the chosen set. -/
def tailAnchored (A : Finset (Fin 4)) (u : ProfileGroup) : Prop := u.2 = false ∧ u.1 ∈ A

/-- Effective pin power after pricing the cubic head and an exterior tail pin. -/
noncomputable def anchoredPinPower (A : Finset (Fin 4)) (u : ProfileGroup) (p : ℕ) : ℕ :=
  if tailAnchored A u then p-1 else groupIncidencePower 3 u p

private noncomputable def anchorKernel {r c d m : ℕ} (A : Finset (Fin 4)) (M : PinMembership r c)
    (cs : Fin c ↪ Fin d) (K : ProfileGroup → FourierIndex d m → ℝ) (u : ProfileGroup) (F : FourierIndex d m) : ℝ :=
  if tailAnchored A u → ∃ i, (∑ x, (F x ((M.colPin cs u) i)).val) = 1 then K u F else 0

open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

private theorem nested_ite (P Q : Prop) [Decidable P] [Decidable Q] (x : ℝ) :
    (if P then (if Q then x else 0) else 0) = if P ∧ Q then x else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

private theorem volume_kernel_square_le_price {d m n N : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (u : ProfileGroup) {a b : ℕ} (pr : Fin a ↪ Fin m) (pc : Fin b ↪ Fin d) :
    (8:ℝ)^(1+4*a+2*b)*(∑ F ∈ Finset.univ.filter (UsesPins pr pc), (maskedGroupKernel f n (groupVolumeMask N) u F)^2) ≤
      signedWordPrice d m a b (groupLength n u) γ f (maskedGroupAmplitude f n (groupVolumeMask N) u) := by
  have hr := Fintype.card_le_of_embedding pr
  have hc := Fintype.card_le_of_embedding pc
  simp only [Fintype.card_fin] at hr hc
  have hp : 0<(m.descFactorial a:ℝ)*(d.descFactorial b:ℝ) :=
    mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hr) (by exact_mod_cast Nat.descFactorial_pos.mpr hc)
  have raw := signed_pinned_word_kernel hd hγ hcal (groupLength_pos n u) f hf
    (maskedGroupAmplitude f n (groupVolumeMask N) u) pr pc
  unfold signedWordPrice
  apply (le_div_iff₀ hp).mpr
  rw [mul_assoc,mul_comm _ ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [maskedGroupKernel,sq_abs,Nat.cast_mul,mul_assoc] using raw

/-- The number of anchored tails equals the exact reduction in the exponent
provided each of them has at least one local pin. -/
theorem anchor_power_sum {r c : ℕ} (A : Finset (Fin 4)) (M : PinMembership r c)
    (hp : ∀ i∈A, 0 < rowCount M (i,false)+colCount M (i,false)) :
    (∑u,anchoredPinPower A u (rowCount M u+colCount M u)) + A.card = profileIncidencesWithHeads 3 M := by
  have hcount : (∑u : ProfileGroup, if tailAnchored A u then 1 else 0 : ℕ) = A.card := by
    rw [Fintype.sum_prod_type]
    simp [tailAnchored]
  rw [←hcount,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i,b⟩ _
  cases b
  · by_cases h : i∈A
    · have := hp i h
      simp only [anchoredPinPower,tailAnchored,h,groupIncidencePower,Bool.false_eq_true,ite_false,
        true_and,ite_true]
      omega
    · simp [anchoredPinPower,tailAnchored,h]
  · simp [anchoredPinPower,tailAnchored]

private theorem union_anchor_square {r c d m n N : ℕ} (A : Finset (Fin 4)) (M : PinMembership r c)
    (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (u : ProfileGroup) (ha : tailAnchored A u)
    (f : DerivationTree →₀ ℝ) :
    let P := groupVolumeMask (f:=f) (n:=n) N
    let K := maskedGroupKernel (m:=m) (d:=d) f n P
    let v := maskedGroupAmplitude f n P u
    let X := Finset.univ.filter (UsesPins (M.rowPin rs u) (M.colPin cs u))
    (∑ F ∈ X, (anchorKernel A M cs K u F)^2) ≤
      ∑ i,∑ F ∈ X,(exteriorPinnedKernel (groupLength_pos n u) f v ((M.colPin cs u) i) F)^2 := by
  intro P K v X
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro F _
  let p (i) := isExteriorColumn F ((M.colPin cs u) i)
  by_cases he : ∃i,p i
  · obtain ⟨i,hi⟩ := he
    have hA : tailAnchored A u → ∃i,(∑r,(F r ((M.colPin cs u) i)).val) = 1 := fun _ => ⟨i,hi⟩
    rw [anchorKernel,ite_eq_left hA]
    exact (le_of_eq (by rw [exteriorPinnedKernel,ite_eq_left hi]; rfl)).trans
      (Finset.single_le_sum (f:=fun i => (exteriorPinnedKernel (groupLength_pos n u) f v ((M.colPin cs u) i) F)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  · have hA : ¬(tailAnchored A u → ∃i,(∑r,(F r ((M.colPin cs u) i)).val) = 1) := fun h => he (h ha)
    rw [anchorKernel,ite_eq_right hA,zero_pow (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem anchored_group_square {r c d m n N S : ℕ} (hd : 0 < d) (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hsN : S ≤ N) (hv : orderedMass γ f ≤ 1)
    {Q : ℝ} (hQ : 1 ≤ Q) (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ Q)
    (A : Finset (Fin 4)) (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d)
    (u : ProfileGroup) (hab : rowCount M u+colCount M u ≤ 54) :
    let a := rowCount M u
    let b := colCount M u
    let K := maskedGroupKernel (d:=d) (m:=m) f n (groupVolumeMask N)
    8^(1+4*a+2*b)*(∑ F ∈ Finset.univ.filter (UsesPins (M.rowPin rs u) (M.colPin cs u)), (anchorKernel A M cs K u F)^2) ≤
      (groupConstant*Q)*(d:ℝ)*(N:ℝ)^(anchoredPinPower A u (a+b)) /
        ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
  intro a b K
  let P := groupVolumeMask (f:=f) (n:=n) N
  let v := maskedGroupAmplitude f n P u
  by_cases h : tailAnchored A u
  · have h0 (w) : 0 ≤ v w := by dsimp [v,maskedGroupAmplitude]; split <;> positivity
    have hvol (w) (hw : v w ≠ 0) : 2*(∑i,(w i).val.cost)+1 ≤ N := by
      by_contra hn
      exact hw (ite_eq_right (show ¬P u w from hn))
    have he (i) := anchored_word_volume_square hd hγ hcal (groupLength_pos n u) f hf hv v h0
      (maskedGroupAmplitude_sq_le P u) hvol (M.rowPin rs u) (M.colPin cs u) i
    have hu := mul_le_mul_of_nonneg_left (union_anchor_square (n:=n) (N:=N) A M rs cs u h f)
      (show 0 ≤ (8:ℝ)^(1+4*a+2*b) by positivity)
    apply hu.trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => he i).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h8 : (8:ℝ)^(1+4*a+2*b) ≤ 8^217 := by
      apply pow_le_pow_right₀ (by norm_num); dsimp only [a,b]; omega
    have hb : (b:ℝ) ≤ 54 := by exact_mod_cast (show b ≤ 54 by dsimp only [b]; omega)
    have hn : (b:ℝ)*8^(1+4*a+2*b)*8 ≤ groupConstant*Q := by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul hb h8 (by positivity) (by norm_num)) (by norm_num : (0:ℝ) ≤ 8)).trans
      have hg : (54:ℝ)*8^217*8 ≤ groupConstant := by unfold groupConstant; norm_num
      exact hg.trans (le_mul_of_one_le_right (by unfold groupConstant; positivity) hQ)
    rw [anchoredPinPower,ite_eq_left h]
    calc _ = ((b:ℝ)*8^(1+4*a+2*b)*8)*(d:ℝ)*(N:ℝ)^(a+b-1) := by dsimp only [a,b]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
  · simp only [anchorKernel,h,false_implies,ite_true,anchoredPinPower,ite_false]
    exact (volume_kernel_square_le_price (n:=n) (N:=N) hd hγ hcal f hf u (M.rowPin rs u) (M.colPin cs u)).trans
      (signed_volume_price_with_heads (h:=3) hN hγ f hs hv hQ (Or.inr ⟨le_refl _,hsN,hM⟩) u _ _ hab)

end EllipsoidFitting.Window.ProfileEscape
