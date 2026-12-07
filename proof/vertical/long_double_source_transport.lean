import proof.vertical.long
import proof.vertical.long_double
import proof.vertical.long_double_decomposition
import graph.vertical.used.boundary_words
import graph.vertical.signed_normal_occupied_high_moment
import graph.vertical.used.boundary_source_transport

/-!
# Long double source transport

This module collects the following parts, each in its own section:

- `long_double_centered_moment`
- `long_double_response`
- `long_double_slice_influence`
- `long_double_source_transport`
-/

/-! ## `long_double_centered_moment` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.DoubleHitMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
open UsedBoundaryMoments RemainingScaffold.VerticalLong.DoubleHit
variable {d m : ℕ}

noncomputable def nativeDoubleCoefficient (K : PolyMat (Fin m × Fin d) d)
    (r : Fin m) (a b u v : Fin d) : SamplePoly d m :=
  doubleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2) (r,(a,(b,(u,v))))

theorem nativeDoubleCoefficient_apply (K : PolyMat (Fin m × Fin d) d)
    (r : Fin m) (a b u v : Fin d) :
    nativeDoubleCoefficient K r a b u v = doubleMaskLinear r a b (K u v) := by
  rw [nativeDoubleCoefficient, doubleHitCoefficientField_apply]
  rfl

theorem nativeDoubleCoefficient_mem (D : ℕ) (hD : 1 ≤ D)
    (K : PolyMat (Fin m × Fin d) d) (hK : ∀a b, K a b ∈ chaosSubmodule d D)
    (r : Fin m) (a b u v : Fin d) : nativeDoubleCoefficient K r a b u v ∈ chaosSubmodule d D := by
  change doubleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2)
    (r,(a,(b,(u,v)))) ∈ chaosSubmodule d D
  exact doubleHitCoefficientField_mem (d := d) (m := m) (B := Fin d × Fin d)
    D hD (fun ij : Fin d × Fin d => K ij.1 ij.2)
    (fun ij => hK ij.1 ij.2) (r,(a,(b,(u,v))))

theorem nativeDoubleCoefficient_energy (K : PolyMat (Fin m × Fin d) d) :
    (∑r : Fin m, ∑a : Fin d, ∑b : Fin d, ∑u : Fin d, ∑v : Fin d,
      nativeDoubleCoefficient K r a b u v^2) =
      hilbertEnergyPolynomial (doubleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2)) := by
  simp only [hilbertEnergyPolynomial, Fintype.sum_prod_type, nativeDoubleCoefficient]

theorem hs_offdiag_moment_le (P : Fin d × Fin d → SamplePoly d m) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (fun ij => if ij.1=ij.2 then 0 else P ij)^q) ≤
      expectation d m (hilbertEnergyPolynomial P^q) := by
  apply integral_mono (integrable_eval _) (integrable_eval _)
  intro v
  simp only [map_pow, hilbertEnergyPolynomial, map_sum]
  apply pow_le_pow_left₀ (by positivity)
  apply Finset.sum_le_sum
  intro ij _
  by_cases hij : ij.1=ij.2
  · simp only [ite_eq_left hij, map_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  · simp only [ite_eq_right hij, le_refl]

theorem fourthFieldPolynomial_eq_masked (K : PolyMat (Fin m × Fin d) d) (a b : Fin d) :
    fourthFieldPolynomial K a b = if a=b then 0 else
      divergencePolynomial d (sameRowFourthLastField (nativeDoubleCoefficient K)) (a,b) := by
  by_cases hab : a=b
  · simp only [fourthFieldPolynomial, fourthFull, ite_eq_left hab, LinearMap.zero_apply]
  · simp only [fourthFieldPolynomial, fourthFull, ite_eq_right hab, LinearMap.sum_apply,
      sameRowFourth_divergence, fourthRow, fourthRowWith, LinearMap.coe_mk, AddHom.coe_mk,
      nativeDoubleCoefficient_apply, map_sum]

/-- The four same-row contact branches of a coefficient tensor `N`. -/
noncomputable def contactBranch (N : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m)
    (k : Fin 4) : Fin d × Fin d → SamplePoly d m :=
  match k with
  | 0 => divergencePolynomial d (sameRowSecondLastField (fun r a b v => N r a b a v) Prod.snd)
  | 1 => divergencePolynomial d (sameRowSecondLastField (fun r a b u => N r a b u a) Prod.snd)
  | 2 => divergencePolynomial d (sameRowSecondLastField (fun r a b v => N r a b b v) Prod.fst)
  | _ => divergencePolynomial d (sameRowSecondLastField (fun r a b u => N r a b u b) Prod.fst)

theorem secondFieldPolynomial_eq_branches (K : PolyMat (Fin m × Fin d) d) (a b : Fin d) :
    secondFieldPolynomial K a b = if a=b then 0 else
      (d : ℝ)⁻¹ • (∑k : Fin 4, contactBranch (nativeDoubleCoefficient K) k (a,b)) := by
  by_cases hab : a=b
  · simp only [secondFieldPolynomial, secondFull, ite_eq_left hab,
      LinearMap.zero_apply, smul_zero]
  · simp only [secondFieldPolynomial, secondFull, ite_eq_right hab,
      LinearMap.smul_apply, LinearMap.sum_apply, Fin.sum_univ_four,
      contactBranch, sameRowSecond_divergence, secondRow, secondRowWith, LinearMap.coe_mk,
      AddHom.coe_mk, nativeDoubleCoefficient_apply, map_sum, Finset.sum_add_distrib]

theorem contactBranch_moment_le (D : ℕ)
    (N : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m)
    (hN : ∀r a b u v, N r a b u v ∈ chaosSubmodule d D) (q : ℕ) (k : Fin 4) :
    expectation d m (hilbertEnergyPolynomial (contactBranch N k)^q) ≤
      (64*(q : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2)^q *
        expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
          ∑u : Fin d, ∑v : Fin d, N r a b u v^2)^q) := by
  fin_cases k
  · exact sameRowContactFirstCreation_moment_le D N hN Prod.fst Prod.snd q
  · exact sameRowContactSecondCreation_moment_le D N hN Prod.fst Prod.snd q
  · exact sameRowContactFirstCreation_moment_le D N hN Prod.snd Prod.fst q
  · exact sameRowContactSecondCreation_moment_le D N hN Prod.snd Prod.fst q

noncomputable def doubleHitMomentNumerator (D : ℕ) : ℝ :=
  (2 : ℝ)^40*(D+4 : ℝ)^4*freshRowMomentConstant D*(columnOccupancyMomentConstant D)^2

end EllipsoidFitting.Graph.DoubleHitMoments

end

/-! ## `long_double_response` -/

section

open Polynomial Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit
open ProperRecursion OriginalEstimatesProof WrapProductBridge FreshBoundaryCovariance
  MPInsertion.GaussianIBP VerticalLongFiniteCoefficients HorizontalMPEvolution
  CompressedLiftGram MPForcedRecurrence
variable {d m : ℕ}

noncomputable def nativeCenteredSource (τ : FramedShape) (v : Fin m → Fin d → ℝ) : Mat d :=
  freshDoubleCollision τ v - boundaryPairLeadingMatrix τ v

theorem freshDoubleCollision_isSymm (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    (freshDoubleCollision τ v).IsSymm := by
  apply Matrix.ext
  intro i j
  change freshDoubleCollision τ v j i = freshDoubleCollision τ v i j
  by_cases hij : i=j
  · subst j; rfl
  have hg (a : Fin m) (s : Fin τ.squares ↪ Fin m)
      (c : Fin (τ.interior+2) ↪ Fin d) :
      (a ∉ Set.range s ∧ j ∈ Set.range c ∧ i ∈ Set.range c) ↔
        (a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c) := by tauto
  simp only [freshDoubleCollision, hij, Ne.symm hij, ite_false, hg]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  split_ifs
  · unfold interaction
    ring
  · rfl

theorem nativeCenteredSource_isSymm (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    (nativeCenteredSource τ v).IsSymm := by
  apply (freshDoubleCollision_isSymm τ v).sub
  change ((((m-τ.squares : ℕ) : ℝ)/(d : ℝ)^2) •
    (τ.toShape.matrix v+(τ.toShape.matrix v)ᵀ)).IsSymm
  apply Matrix.IsSymm.smul
  simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

theorem nativeCenteredSource_diag (τ : FramedShape) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    nativeCenteredSource τ v i i=0 := by
  simp only [nativeCenteredSource, Matrix.sub_apply, freshDoubleCollision, ite_true,
    boundaryPairLeadingMatrix, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    FramedShape.matrix_diag_eq_zero, add_zero, smul_zero, sub_zero]

theorem freshDoubleCollision_isPolyFn (τ : FramedShape) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => freshDoubleCollision τ v i j) := by
  unfold freshDoubleCollision
  split_ifs
  · exact IsPolyFn.const 0
  · apply IsPolyFn.sum
    intro a _
    apply IsPolyFn.sum
    intro s _
    apply IsPolyFn.sum
    intro c _
    split_ifs
    · exact ((((IsPolyFn.coord a i).mul (IsPolyFn.coord a j)).mul
        (IsPolyFn.coord a (c τ.toShape.left))).mul
          (IsPolyFn.coord a (c τ.toShape.right))).mul (τ.toShape.labelingWeight_isPolyFn s c)
    · exact IsPolyFn.const 0

theorem nativeCenteredSource_isPolyFn (τ : FramedShape) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => nativeCenteredSource τ v i j) := by
  have hp := freshDoubleCollision_isPolyFn (m:=m) τ i j
  have hq := ((τ.toShape.matrix_isPolyFn (m:=m) i j).add
    (τ.toShape.matrix_isPolyFn (m:=m) j i)).smul
      (((m-τ.squares : ℕ) : ℝ)/(d : ℝ)^2)
  convert hp.add (hq.smul (-1)) using 1
  funext v
  simp only [nativeCenteredSource, Matrix.sub_apply, boundaryPairLeadingMatrix,
    Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

noncomputable def centeredInitial (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Mat d :=
  boundaryInitialOf H (fun τ => nativeCenteredSource τ v)

noncomputable def centeredForcing (H : FramedCombination) (v : Fin m → Fin d → ℝ) : ℕ → Mat d :=
  boundaryForcingOf H (fun τ => nativeCenteredSource τ v)

theorem nativeFreshResponse_zero_field (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse H v γ T (fun _ => 0)=0 := by
  have hi : boundaryInitialOf H (fun _ => (0 : Mat d))=0 := by
    simp only [boundaryInitialOf, smul_zero, Finset.sum_const_zero, neg_zero]
  have he : boundaryForcingOf H (fun _ => (0 : Mat d))=fun _ => 0 := by
    funext r
    cases r <;> simp only [boundaryForcingOf, smul_zero, add_zero,
      Finset.sum_const_zero, neg_zero]
  have hp (r : ℕ) : forcingPrimitive (0 : Mat d) (fun _ => 0) r=0 := by
    induction r with
    | zero => rfl
    | succ r ih => simp only [forcingPrimitive_succ, ih, sub_zero]
  simp only [EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse, hi, he, rawPrimitiveConvolution, hp,
    map_zero, smul_zero, Finset.sum_const_zero]

theorem doubleCounterterm_eq_centered_response (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    doubleCounterterm H v γ T =
      rawPrimitiveConvolution v γ (forcingPrimitive (centeredInitial H v) (centeredForcing H v)) T := by
  have hh := nativeFreshResponse_add_sub H v γ T (fun τ => freshDoubleCollision τ v)
    (fun _ => 0) (fun τ => boundaryPairLeadingMatrix τ v)
  simp only [nativeFreshResponse_zero_field, add_zero] at hh
  exact hh.symm

private theorem weighted_sum_isSymm (H : FramedCombination)
    (F : FramedShape → Mat d) (hF : ∀τ, (F τ).IsSymm) :
    (∑τ∈H.support, H τ • F τ).IsSymm := by
  change (∑τ∈H.support, H τ • F τ)ᵀ=_
  simp only [Matrix.transpose_sum, Matrix.transpose_smul]
  apply Finset.sum_congr rfl
  intro τ _
  rw [hF τ]

theorem doubleCounterterm_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    (doubleCounterterm H v γ T).IsSymm := by
  rw [doubleCounterterm_eq_centered_response]
  apply rawPrimitiveConvolution_isSymm
  intro j _
  apply forcingPrimitive_isSymm
  · apply Matrix.IsSymm.neg
    exact weighted_sum_isSymm H _ (fun τ => nativeCenteredSource_isSymm τ v)
  · intro r _
    cases r <;> apply Matrix.IsSymm.neg <;>
      exact weighted_sum_isSymm H _ (fun τ =>
        ((nativeCenteredSource_isSymm _ v).smul _).add (nativeCenteredSource_isSymm _ v))

theorem centeredInitial_isPolyFn (H : FramedCombination) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredInitial H v a b) := by
  simp only [centeredInitial, boundaryInitialOf, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simpa only [neg_one_mul] using (IsPolyFn.sum H.support (fun τ _ =>
    (nativeCenteredSource_isPolyFn (m:=m) τ a b).smul (H τ))).smul (-1)

theorem centeredForcing_isPolyFn (H : FramedCombination) (r : ℕ) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredForcing H v r a b) := by
  cases r <;> simp only [centeredForcing, boundaryForcingOf, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;>
    simpa only [neg_one_mul] using (IsPolyFn.sum H.support (fun τ _ =>
      (((nativeCenteredSource_isPolyFn (m:=m) _ a b).smul _).add
        (nativeCenteredSource_isPolyFn (m:=m) _ a b)).smul (H τ))).smul (-1)

noncomputable def centeredComponent (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (T : ℕ) (j : Fin (T+1)) : Mat d :=
  if j.val=0 then centeredInitial H v else centeredForcing H v (j.val-1)

theorem centeredComponent_isPolyFn (H : FramedCombination) (T : ℕ) (j : Fin (T+1))
    (a b : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredComponent H v T j a b) := by
  unfold centeredComponent
  split_ifs
  · exact centeredInitial_isPolyFn H a b
  · exact centeredForcing_isPolyFn H _ a b

/-- Squared Frobenius control by the actual initial and recurrent components. -/
theorem doubleCounterterm_frob_le_components
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (T : ℕ) :
    frobInner (doubleCounterterm H v γ T) (doubleCounterterm H v γ T) ≤
      primitiveFrobConstant^2*(T+1 : ℝ)^4*
        ∑ j : Fin (T+1), frobInner (centeredComponent H v T j) (centeredComponent H v T j) := by
  let B : ℝ := ∑j : Fin (T+1), frobInner (centeredComponent H v T j) (centeredComponent H v T j)
  have hB : 0≤ B := Finset.sum_nonneg (fun _ _ => frobInner_self_nonneg _)
  have hi : frobInner (centeredInitial H v) (centeredInitial H v)≤ B := by
    simpa only [B, centeredComponent, Fin.val_zero, ite_true] using
      (Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin (T+1) =>
        frobInner (centeredComponent H v T j) (centeredComponent H v T j))
        (fun _ _ => frobInner_self_nonneg _) (Finset.mem_univ (0 : Fin (T+1))))
  have he (r : ℕ) (hr : r< T) :
      frobInner (centeredForcing H v r) (centeredForcing H v r)≤ B := by
    let j : Fin (T+1) := ⟨r+1, by omega⟩
    have hh := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin (T+1) =>
      frobInner (centeredComponent H v T j) (centeredComponent H v T j))
      (fun _ _ => frobInner_self_nonneg _) (Finset.mem_univ j)
    simpa only [B, centeredComponent, j, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using hh
  have hio : offdiagProjection d (centeredInitial H v)=centeredInitial H v := by
    apply offdiagProjection_eq_self_of_diag_zero
    intro i
    simp only [centeredInitial, boundaryInitialOf, Matrix.neg_apply,
      Matrix.sum_apply, Matrix.smul_apply, nativeCenteredSource_diag, smul_eq_mul,
      mul_zero, Finset.sum_const_zero, neg_zero]
  have heo (r : ℕ) : offdiagProjection d (centeredForcing H v r)=centeredForcing H v r := by
    apply offdiagProjection_eq_self_of_diag_zero
    intro i
    cases r <;> simp only [centeredForcing, boundaryForcingOf, Matrix.neg_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, nativeCenteredSource_diag,
      smul_eq_mul, mul_zero, add_zero, Finset.sum_const_zero, neg_zero]
  have hh := finite_forcing_response_frob_le v hγ hγ1 hG _ _ T hB hio (fun r _ => heo r) hi he
  rw [←doubleCounterterm_eq_centered_response] at hh
  exact hh

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end

/-! ## `long_double_slice_influence` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy
  MPInsertion.GaussianIBP HomogeneousSourceSlices
variable {d m : ℕ}

/-- Actual regular sources of row degree four have a determined number
of used columns. Thus a square-homogeneous signed source is also
column-homogeneous; no extra hypothesis is needed for that count. -/
theorem source_column_count_eq_twice_squares_add_one (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) :
    τ.interior+2=2*τ.squares+1 := by
  have hr (q : Fin τ.squares) :
      (∑c : Fin (τ.interior+2),(τ.edge q c : ℝ))=4 := by
    exact_mod_cast hrow q q.isLt
  have htotal : (∑q : Fin τ.squares,∑c : Fin (τ.interior+2),(τ.edge q c : ℝ))=
      4*(τ.squares : ℝ) := by
    simp only [hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [Finset.sum_comm] at htotal
  simp_rw [source_columnDegree_one_or_two τ hcol] at htotal
  have hcount : (∑c : Fin (τ.interior+2),if c.val<2 then (1 : ℝ) else 2)=
      2*(τ.interior : ℝ)+2 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    have hz (c : Fin τ.interior) : ¬c.val+1+1<2 := by omega
    simp only [Fin.val_zero,Fin.val_succ,hz,ite_false,
      show 0<2 by norm_num,show 0+1<2 by norm_num,ite_true,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hcount] at htotal
  have hh : (τ.interior : ℝ)+2=2*(τ.squares : ℝ)+1 := by linarith only [htotal]
  exact_mod_cast hh

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

end

/-! ## `long_double_source_transport` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit
open ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport HomogeneousSourceSlices
  VerticalLongNormalOccupied FreshBoundaryCovariance HorizontalSourceMoments
  GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP VerticalLongFiniteCoefficients
  InitialRootedWick VerticalRepeatedRowSplit
variable {d m : ℕ}

noncomputable def centeredSourceLinear (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun τ => nativeCenteredSource (sourceShape depth τ) v)

theorem centeredSourceLinear_map (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (depth : Option ℕ) :
    centeredSourceLinear v depth H=
      ∑σ∈(sourceMap H depth).support,(sourceMap H depth) σ • nativeCenteredSource σ v := by
  change _=Finsupp.linearCombination ℝ (fun σ => nativeCenteredSource σ v) (sourceMap H depth)
  rw [sourceMap,Finsupp.linearCombination_mapDomain]
  rfl

theorem sourceMap_regularColumns (H : FramedCombination)
    (hH : ∀τ∈H.support,ProperHorizontalShape τ) (depth : Option ℕ) :
    ∀σ∈(sourceMap H depth).support,σ.RegularColumns := by
  intro σ hσ
  obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
  have hc := horizontal_source_regularColumns (hH τ hτ)
  cases depth with
  | none => exact hc
  | some r => exact FramedShape.stem_regularColumns r (FramedShape.wrap_regularColumns hc)

theorem centeredSourceLinear_eq_eval (H : FramedCombination) (depth : Option ℕ)
    (hrow : ∀σ∈(sourceMap H depth).support,σ.DegreeFourRows)
    (hcol : ∀σ∈(sourceMap H depth).support,σ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    centeredSourceLinear v depth H i j=
      MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (centeredFieldPolynomial (framedPolynomial d m (sourceMap H depth)) i j) := by
  rw [centeredSourceLinear_map]
  exact (congrArg (fun M : Mat d => M i j)
    (centeredFieldPolynomial_framed_eval_actual (sourceMap H depth) hrow hcol v)).symm

theorem centeredSourceLinear_entry_isPolyFn (H : FramedCombination) (depth : Option ℕ)
    (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredSourceLinear v depth H i j) := by
  change IsPolyFn (fun v : Fin m → Fin d → ℝ =>
    (∑τ∈H.support,H τ • nativeCenteredSource (sourceShape depth τ) v) i j)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum H.support (fun τ _ => (nativeCenteredSource_isPolyFn _ i j).smul _)

theorem centeredSourceLinear_sum_slices (H : FramedCombination) (S : ℕ)
    (hS : ∀τ∈H.support,τ.squares≤ S) (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    centeredSourceLinear v depth H=
      ∑n∈Finset.range (S+1),centeredSourceLinear v depth (framedSquareSlice H n) := by
  rw [←map_sum,sum_framedSquareSlice H S hS]

theorem framedSquareSlice_zero_of_horizontal_support (H : FramedCombination)
    (hH : ∀τ∈H.support,ProperHorizontalShape τ) : framedSquareSlice H 0=0 := by
  apply Finsupp.ext
  intro τ
  by_contra hn
  have hτ : τ∈(framedSquareSlice H 0).support := Finsupp.mem_support_iff.mpr hn
  have hp := (hH τ (framedSquareSlice_support_subset H 0 hτ)).squares_pos
  have hz := (Finset.mem_filter.mp hτ).2
  omega

theorem centeredSourceLinear_rootWeighted (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    centeredSourceLinear v depth (rootBoundaryWeightedSource H d depth)=
      ∑τ∈H.support,H τ • (rootPairCoefficient (sourceShape depth τ) d •
        nativeCenteredSource (sourceShape depth τ) v) := by
  unfold centeredSourceLinear
  simp only [rootBoundaryWeightedSource,weightedSourceCombination,map_sum,
    Finsupp.linearCombination_single,smul_smul]
  apply Finset.sum_congr rfl
  intro τ _
  rw [rootBoundaryWeight,mul_comm]

theorem centeredInitial_eq (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    centeredInitial H v = -centeredSourceLinear v none H := rfl

theorem centeredForcing_eq (H : FramedCombination) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    centeredForcing H v n=
      -(centeredSourceLinear v (boundarySourceDepth n)
          (rootBoundaryWeightedSource H d (boundarySourceDepth n))+
        centeredSourceLinear v (some n) H) := by
  rw [centeredSourceLinear_rootWeighted]
  change _ = -((∑τ∈H.support,H τ •
      (rootPairCoefficient (sourceShape (boundarySourceDepth n) τ) d •
        nativeCenteredSource (sourceShape (boundarySourceDepth n) τ) v))+
    ∑τ∈H.support,H τ • nativeCenteredSource (sourceShape (some n) τ) v)
  simp only [←Finset.sum_add_distrib,←smul_add]
  cases n <;> rfl

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end
