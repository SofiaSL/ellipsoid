import proof.polynomial.vertical.scalar.transport
import proof.polynomial.vertical.fresh.pin_transfer
import proof.polynomial.vertical.projected.split
import proof.polynomial.vertical.feedback
import proof.polynomial.vertical.column.response

/-!
# Pin modes

Measured input energy before deleting a physical column
-/

/-! ## `input_energy` -/

section

/-! # Measured input energy before deleting a physical column -/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP DoubleHitMoments VerticalLongFiniteCoefficients
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.InitialUsedColumn HomogeneousSourceSlices HorizontalSpaceSupport
  VerticalTailVariance FreshBoundaryCovariance
variable {d m : ℕ}

private theorem creation_row_energy (hd : 0< d) (N : ℕ) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀a b,K a b∈chaosSubmodule d N) :
    fieldEnergy (fun r => doubleCreationRow r K) ≤
      (64*(N+2:ℝ)^2/(d:ℝ)^2)*(m:ℝ)*fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) := by
  let F := rowField (fun _r : Fin m => fun j i : Fin d => K i j)
  let J := rowField (fun (r : Fin m) (i : Fin d) (_ : PUnit.{1}) => divergencePolynomial d F (r,i))
  have hF := rowField_mem_chaos (d:=d) N (fun _r : Fin m => fun j i : Fin d => K i j) (fun _ _ _ => hK _ _)
  have hJ := rowField_mem_chaos (d:=d) (N+1) (fun (r : Fin m) (i : Fin d) (_ : PUnit.{1}) => divergencePolynomial d F (r,i))
    (fun r i _ => divergence_mem_chaos d N F hF (r,i))
  have h1 := divergence_chaos_moment_le N F hF 1
  have h2 := divergence_chaos_moment_le (N+1) J hJ 1
  have he (r : Fin m) : divergencePolynomial d J (r,PUnit.unit)=doubleCreationRow r K := by
    rw [rowField_divergence]
    simp only [F,rowField_divergence,map_sum,doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk]
    rfl
  have hJE : fieldEnergyPolynomial J=divergenceEnergyPolynomial d F := by
    simp only [J,rowField_energy,Fintype.sum_unique,divergenceEnergyPolynomial,Fintype.sum_prod_type]
  have hFE : fieldEnergyPolynomial F=(m:ℝ) • hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2) := by
    rw [show fieldEnergyPolynomial F=_ from rowField_energy _]
    simp only [hilbertEnergyPolynomial,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  simp only [pow_one,Nat.cast_one,mul_one,hFE,map_smul,smul_eq_mul,divergenceEnergyPolynomial,Fintype.sum_prod_type] at h1
  simp only [pow_one,Nat.cast_one,Nat.cast_add,mul_one,hJE,divergenceEnergyPolynomial,Fintype.sum_prod_type,Fintype.sum_unique,he] at h2
  let e := fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2)
  change fieldEnergy (fun r => doubleCreationRow r K) ≤ _ at h2
  have hc : 8*(N+1:ℝ)/d≤8*(N+2:ℝ)/d := by gcongr;linarith
  have hm : 0≤(m:ℝ)*e := mul_nonneg (Nat.cast_nonneg _) (fieldEnergy_nonneg _)
  apply h2.trans
  apply (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
  change (8*((N:ℝ)+1+1)/d)*(8*(N+1:ℝ)/d*((m:ℝ)*e))≤_
  rw [show (N:ℝ)+1+1=N+2 by ring]
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hm) (by positivity : 0≤8*(N+2:ℝ)/d)
  exact hh.trans_eq (by dsimp [e];ring)

noncomputable def measuredInputRow (H : FramedCombination) (r : Fin m) : SamplePoly d m :=
  sourceConstraintRow r (framedPolynomial d m H)

theorem measured_input_slice_derivatives (hd : 0< d) (hm : m≤ d^2) (H : FramedCombination)
    (hr : ∀τ∈H.support,τ.DegreeFourRows) (N : ℕ)
    (hK : ∀a b : Fin d,framedPolynomial d m H a b∈chaosSubmodule d N) :
    let e := fieldEnergy (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2)
    fieldEnergy (measuredInputRow (d:=d) (m:=m) H)≤1024*(N+2:ℝ)^2*e ∧
      fieldEnergy (gradientFamily (measuredInputRow (d:=d) (m:=m) H))≤4096*(d:ℝ)*(N+3:ℝ)^3*e ∧
      fieldEnergy (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m) H)))≤
        16384*(d:ℝ)^2*(N+3:ℝ)^4*e ∧
      fieldEnergy (gradientFamily (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m) H))))≤
        65536*(d:ℝ)^3*(N+3:ℝ)^5*e := by
  dsimp only
  let K := framedPolynomial d m H
  let F := fun ij : Fin d × Fin d => K ij.1 ij.2
  let X := fun r => doubleCreationRow r K
  let Y := fun r => sourceDoubleDerivativeRow r K
  let Z := fun r => mixedCoordinates K r
  let e := fieldEnergy F
  let a := (N+2:ℝ)^2
  let v := (d:ℝ)⁻¹
  have he : 0≤ e := fieldEnergy_nonneg _
  have hN : (N+1:ℝ)^2≤ a := by dsimp only [a];gcongr;linarith
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  have hm' : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm
  have hd'' : 1≤(d:ℝ) := by exact_mod_cast hd
  have hx : fieldEnergy X≤64*a*e := by
    apply (creation_row_energy hd N K hK).trans
    change _≤64*a*e
    apply mul_le_mul_of_nonneg_right _ he
    apply (mul_le_mul_of_nonneg_left hm' (by positivity)).trans_eq
    dsimp [a];field_simp
  have hy := framed_hessian_energy_le hd H hr N hK
  dsimp only at hy
  rw [framed_hessian_sum_energy H hr] at hy
  change (∑r,expectation d m (Y r^2)) ≤ (d:ℝ)^2*(4*(d:ℝ)*(N+1:ℝ))^2*e at hy
  have hy' : fieldEnergy (fun r => v^2 • Y r) ≤ 16*a*e := by
    rw [fieldEnergy_smul]
    have hh : fieldEnergy Y=∑r,expectation d m (Y r^2) := by simp only [fieldEnergy,hilbertEnergyPolynomial,map_sum]
    rw [hh]
    apply (mul_le_mul_of_nonneg_left hy (by positivity)).trans
    calc _ = 16*(N+1:ℝ)^2*e := by dsimp [v];field_simp;ring
         _ ≤ _ := by gcongr
  have hz : fieldEnergy Z≤128*a*e := by
    have h := initialDerivativeCoordinatesPolynomial_moment_le_divergence hd N F (fun ij => hK _ _) 1
    simp only [Nat.cast_one,pow_one,mul_one] at h
    change fieldEnergy Z ≤ 128*(N+1:ℝ)^2/d*e at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ he
    exact (div_le_self (by positivity) hd'').trans (mul_le_mul_of_nonneg_left hN (by norm_num))
  have hEq : measuredInputRow (d:=d) (m:=m) H=(fun r => (X r+v^2 • Y r)+Z r) := by
    ext r
    rw [measuredInputRow,constraint_row_eq_pure_add_mixed _ (framedPolynomial_diagonal_zero H)]
    rfl
  rw [hEq]
  have h1 := fieldEnergy_add (fun r => X r+v^2 • Y r) Z
  have h2 := fieldEnergy_add X (fun r => v^2 • Y r)
  have hpos : 0≤ a*e := mul_nonneg (sq_nonneg _) he
  constructor
  · change _≤1024*a*e
    linarith only [h1,h2,hx,hy',hz,hpos]
  let Y' := fun r => v^2 • Y r
  have hX (r : Fin m) : X r∈chaosSubmodule d (N+1+1) := by
    dsimp only [X,doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk]
    apply Submodule.sum_mem; intro a _
    apply Submodule.sum_mem; intro b _
    exact creation_mem_chaosSubmodule d (N+1) _ (creation_mem_chaosSubmodule d N _ (hK a b) _) _
  have hY (r : Fin m) : Y' r∈chaosSubmodule d (N-1-1) := by
    apply Submodule.smul_mem
    dsimp only [Y,sourceDoubleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk]
    apply Submodule.sum_mem;intro a _
    apply Submodule.sum_mem;intro b _
    exact pderiv_mem_chaosSubmodule d (N-1) _ (pderiv_mem_chaosSubmodule d N _ (hK _ _) _) _
  have hZ (r : Fin m) : Z r∈chaosSubmodule d (N-1+1) := by
    apply Submodule.smul_mem
    apply Submodule.sum_mem;intro ij _
    exact Submodule.add_mem _ (creation_mem_chaosSubmodule d (N-1) _ (pderiv_mem_chaosSubmodule d N _ (hK _ _) _) _)
      (creation_mem_chaosSubmodule d (N-1) _ (pderiv_mem_chaosSubmodule d N _ (hK _ _) _) _)
  let M := 4*(d:ℝ)*(N+3:ℝ)
  have hn : 0≤ M := by dsimp [M];positivity
  have hgrad {I : Type} [Fintype I] (P : I → SamplePoly d m) (k : ℕ) (hk : k+1≤ N+3) (hP : ∀r,P r∈chaosSubmodule d k) :
      fieldEnergy (gradientFamily P)≤ M*fieldEnergy P := by
    have h := gradient_chaos_moment_le hd k P hP 1
    simp only [pow_one,←hilbertEnergy_gradientFamily] at h
    apply h.trans (mul_le_mul_of_nonneg_right _ (fieldEnergy_nonneg P))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast hk
  have hgX := (hgrad X _ (by omega) hX).trans (mul_le_mul_of_nonneg_left hx hn)
  have hgY := (hgrad Y' _ (by omega) hY).trans (mul_le_mul_of_nonneg_left hy' hn)
  have hgZ := (hgrad Z _ (by omega) hZ).trans (mul_le_mul_of_nonneg_left hz hn)
  have hgA := fieldEnergy_add (gradientFamily X) (gradientFamily Y')
  have hgB := fieldEnergy_add (fun z => gradientFamily X z+gradientFamily Y' z) (gradientFamily Z)
  have hsum : gradientFamily (fun r => (X r+v^2 • Y r)+Z r)=fun z =>
      (gradientFamily X z+gradientFamily Y' z)+gradientFamily Z z := by ext z;simp only [gradientFamily,Y',map_add]
  constructor
  · rw [hsum]
    have hmulte : 0≤ M*(a*e) := mul_nonneg hn hpos
    apply le_trans (b:=1024*M*(a*e))
    · linarith only [hgB,hgA,hgX,hgY,hgZ,hmulte]
    · change 1024*(4*(d:ℝ)*(N+3:ℝ))*((N+2:ℝ)^2*e)≤4096*(d:ℝ)*(N+3:ℝ)^3*e
      have hh : (N+2:ℝ)^2≤(N+3:ℝ)^2 := by gcongr;linarith
      nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0≤(d:ℝ)*(N+3:ℝ)*e)]
  let G := fun W : Fin m → SamplePoly d m => gradientFamily (gradientFamily W)
  have hess (P : Fin m → SamplePoly d m) (k : ℕ) (hk : k+1≤ N+3) (hP : ∀r,P r∈chaosSubmodule d k)
      (u : ℝ) (h : fieldEnergy (gradientFamily P)≤ M*u) : fieldEnergy (G P)≤ M^2*u := by
    apply (hgrad (gradientFamily P) (k-1) (by omega) (gradientFamily_mem_chaos k P hP)).trans
    exact (mul_le_mul_of_nonneg_left h hn).trans_eq (by ring)
  have ghX := hess X _ (by omega) hX _ hgX
  have ghY := hess Y' _ (by omega) hY _ hgY
  have ghZ := hess Z _ (by omega) hZ _ hgZ
  have hhA := fieldEnergy_add (G X) (G Y')
  have hhB := fieldEnergy_add (fun z => G X z+G Y' z) (G Z)
  constructor
  · rw [hsum,show gradientFamily (fun z => gradientFamily X z+gradientFamily Y' z+gradientFamily Z z)=
        (fun z => G X z+G Y' z+G Z z) by funext z;simp only [G,gradientFamily,map_add]]
    apply le_trans (b:=1024*M^2*(a*e))
    · nlinarith only [hhB,hhA,ghX,ghY,ghZ,mul_nonneg (sq_nonneg M) hpos]
    · change 1024*(4*(d:ℝ)*(N+3:ℝ))^2*((N+2:ℝ)^2*e)≤16384*(d:ℝ)^2*(N+3:ℝ)^4*e
      have hh : (N+2:ℝ)^2≤(N+3:ℝ)^2 := by gcongr;linarith
      nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0≤(d:ℝ)^2*(N+3:ℝ)^2*e)]
  let J := fun W : Fin m → SamplePoly d m => gradientFamily (G W)
  have hthird (P : Fin m → SamplePoly d m) (k : ℕ) (hk : k+1≤ N+3) (hP : ∀r,P r∈chaosSubmodule d k)
      (u : ℝ) (h : fieldEnergy (G P)≤ M^2*u) : fieldEnergy (J P)≤ M^3*u := by
    apply (hgrad (G P) (k-1-1) (by omega) (gradientFamily_mem_chaos (k-1) _ (gradientFamily_mem_chaos k P hP))).trans
    exact (mul_le_mul_of_nonneg_left h hn).trans_eq (by ring)
  have gtX := hthird X _ (by omega) hX _ ghX
  have gtY := hthird Y' _ (by omega) hY _ ghY
  have gtZ := hthird Z _ (by omega) hZ _ ghZ
  have htA := fieldEnergy_add (J X) (J Y')
  have htB := fieldEnergy_add (fun z => J X z+J Y' z) (J Z)
  rw [show gradientFamily (gradientFamily (gradientFamily (fun r => X r+v^2 • Y r+Z r)))=
      (fun z => J X z+J Y' z+J Z z) by funext z;simp only [G,J,Y',gradientFamily,map_add]]
  apply le_trans (b:=1024*M^3*(a*e))
  · nlinarith only [htB,htA,gtX,gtY,gtZ,mul_nonneg (pow_nonneg hn 3) hpos]
  · change 1024*(4*(d:ℝ)*(N+3:ℝ))^3*((N+2:ℝ)^2*e)≤65536*(d:ℝ)^3*(N+3:ℝ)^5*e
    have hh : (N+2:ℝ)^2≤(N+3:ℝ)^2 := by gcongr;linarith
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0≤(d:ℝ)^3*(N+3:ℝ)^3*e)]

theorem measured_input_slice (hd : 0< d) (hm : m≤ d^2) (H : FramedCombination)
    (hr : ∀τ∈H.support,τ.DegreeFourRows) (N : ℕ)
    (hK : ∀a b : Fin d,framedPolynomial d m H a b∈chaosSubmodule d N) :
    let e := fieldEnergy (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2)
    fieldEnergy (measuredInputRow (d:=d) (m:=m) H)≤1024*(N+2:ℝ)^2*e ∧
      fieldEnergy (gradientFamily (measuredInputRow (d:=d) (m:=m) H))≤4096*(d:ℝ)*(N+3:ℝ)^3*e := by
  have h := measured_input_slice_derivatives hd hm H hr N hK
  exact ⟨h.1,h.2.1⟩

theorem measured_input_gradient_energy {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hm : orderedMass γ f≤1)
    (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (p : Option ℕ) (hp : sourceDepthCost p≤ T+1) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    fieldEnergy (gradientFamily (measuredInputRow (d:=d) (m:=m) (sourceMap H p))) ≤
      (V+1:ℝ)^2*(8192*(d:ℝ)^2*(4*(V+T+2:ℝ))^3*(D+1:ℝ)^2*B^2) := by
  intro H V
  let A := fun X : FramedCombination => gradientFamily (measuredInputRow (d:=d) (m:=m) (sourceMap X p))
  have hH := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
  have hsum : A H=fun x => ∑n : Fin (V+1),A (framedSquareSlice H n.val) x := by
    funext x
    have h := sum_framedSquareSlice H V (properHorizontalPolynomial_squares_le b f hs)
    rw [Fin.sum_univ_eq_sum_range (fun n => A (framedSquareSlice H n) x)]
    rw [←h] at ⊢
    conv_rhs => rw [h]
    simp only [A,gradientFamily,measuredInputRow,sourceMap,Finsupp.mapDomain_finsetSum,framedPolynomial,map_sum]
  change fieldEnergy (A H)≤_
  refine fieldEnergy_le_of_squareSlices H V A hsum fun n => ?_
  let Y := sourceMap (framedSquareSlice H n.val) p
  let N := 4*(n.val+sourceDepthCost p)
  have hsrc := properHorizontal_slice_source_energy (m:=m) (D:=D) hd hg hu hcal f hf hm b hb p n.val
  have hr := sourceMap_degreeFourRows (framedSquareSlice H n.val)
    (fun τ hτ => hH τ (framedSquareSlice_support_subset H n.val hτ)) p
  have hh := (measured_input_slice hd hm' Y hr N (sourceMap_squareSlice_chaos H hH n.val p)).2
  apply hh.trans ((mul_le_mul_of_nonneg_left hsrc (by positivity)).trans ?_)
  have hn : (N+3:ℝ)≤4*(V+T+2:ℝ) := by
    exact_mod_cast (show N+3≤4*(V+T+2) by dsimp only [N];omega)
  calc _ ≤ (4096*(d:ℝ)*(4*(V+T+2:ℝ))^3)*(2*(D+1:ℝ)^2*B^2*d) := by gcongr
       _ = 8192*(d:ℝ)^2*(4*(V+T+2:ℝ))^3*(D+1:ℝ)^2*B^2 := by ring

theorem measured_input_third_energy {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hm : orderedMass γ f≤1)
    (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (p : Option ℕ) (hp : sourceDepthCost p≤ T+1) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    fieldEnergy (gradientFamily (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m) (sourceMap H p))))) ≤
      (V+1:ℝ)^2*(131072*(d:ℝ)^4*(4*(V+T+2:ℝ))^5*(D+1:ℝ)^2*B^2) := by
  intro H V
  let A := fun X : FramedCombination => gradientFamily (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m) (sourceMap X p))))
  have hH := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
  have hsum : A H=fun x => ∑n : Fin (V+1),A (framedSquareSlice H n.val) x := by
    funext x
    have h := sum_framedSquareSlice H V (properHorizontalPolynomial_squares_le b f hs)
    rw [Fin.sum_univ_eq_sum_range (fun n => A (framedSquareSlice H n) x)]
    rw [←h] at ⊢
    conv_rhs => rw [h]
    simp only [A,gradientFamily,measuredInputRow,sourceMap,Finsupp.mapDomain_finsetSum,framedPolynomial,map_sum]
  change fieldEnergy (A H)≤_
  refine fieldEnergy_le_of_squareSlices H V A hsum fun n => ?_
  let Y := sourceMap (framedSquareSlice H n.val) p
  let N := 4*(n.val+sourceDepthCost p)
  have hsrc := properHorizontal_slice_source_energy (m:=m) (D:=D) hd hg hu hcal f hf hm b hb p n.val
  have hr := sourceMap_degreeFourRows (framedSquareSlice H n.val)
    (fun τ hτ => hH τ (framedSquareSlice_support_subset H n.val hτ)) p
  have hh := (measured_input_slice_derivatives hd hm' Y hr N (sourceMap_squareSlice_chaos H hH n.val p)).2.2.2
  apply hh.trans ((mul_le_mul_of_nonneg_left hsrc (by positivity)).trans ?_)
  have hn : (N+3:ℝ)≤4*(V+T+2:ℝ) := by
    exact_mod_cast (show N+3≤4*(V+T+2) by dsimp only [N];omega)
  calc _ ≤ (65536*(d:ℝ)^3*(4*(V+T+2:ℝ))^5)*(2*(D+1:ℝ)^2*B^2*d) := by gcongr
       _ = 131072*(d:ℝ)^4*(4*(V+T+2:ℝ))^5*(D+1:ℝ)^2*B^2 := by ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
