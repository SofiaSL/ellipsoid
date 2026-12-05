import proof.vertical.long_single_occupied_branch_moments
import graph.vertical.used.boundary_words
import graph.vertical.full.fresh
import graph.offdiag.schur.collision.head
import graph.vertical.gaussian.gradient_moment

/-!
# Long double decomposition

This module collects the following parts, each in its own section:

- `long_single_occupied_moment`
- `long_single_source_geometric`
- `long_split`: Exact fresh-coordinate inclusion-exclusion
- `long_double_boundary_split`
- `long_double_decomposition`: The actual double-hit source has four-creation, two-creation and zero-creation parts. The zero-creation part is exactly the finite boundary-leading field. All numerical coordinate coincidences and ori
-/

/-! ## `long_split` -/

section

/-!
# Exact fresh-coordinate inclusion-exclusion

The two single-hit sums overlap on the double-hit sum. Their whole signed
primitive responses use the actual original initial, stem and wrap profiles.
The last identity only defines two concrete remaining comparison fields;
it does not assert a probability estimate or a branch expectation identity.
-/

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

open ProperRecursion OriginalEstimatesProof SeedFirstWrapContractions WrapProductBridge
  FreshBoundaryCovariance HorizontalMPEvolution MPForcedRecurrence
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied
  MPInsertion.GaussianIBP CompressedLiftGram MPInverse WrapTelescope

variable {d m : ℕ}

/-- A fresh row whose first external coordinate is already in the source. -/
noncomputable def freshSingleACollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∉ Set.range s ∧ i ∈ Set.range c then
          interaction τ v a s c i j else 0

/-- A fresh row whose second external coordinate is already in the source. -/
noncomputable def freshSingleBCollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∉ Set.range s ∧ j ∈ Set.range c then
          interaction τ v a s c i j else 0

/-- The literal overlap of the two single-coordinate fresh-row sums. -/
noncomputable def freshDoubleCollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          interaction τ v a s c i j else 0

/-- Inclusion-exclusion retains every row and coordinate coincidence. -/
theorem freshSampleCoordinateCollision_eq_single_add_single_sub_double
    (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    freshSampleCoordinateCollision τ v =
      freshSingleACollision τ v + freshSingleBCollision τ v - freshDoubleCollision τ v := by
  ext i j
  by_cases hij : i = j
  · simp only [freshSampleCoordinateCollision, freshSingleACollision,
      freshSingleBCollision, freshDoubleCollision, Matrix.add_apply,
      Matrix.sub_apply, ite_eq_left hij, add_zero, sub_zero]
  · simp only [freshSampleCoordinateCollision, freshSingleACollision,
      freshSingleBCollision, freshDoubleCollision, Matrix.add_apply,
      Matrix.sub_apply, ite_eq_right hij,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases ha : a ∉ Set.range s <;>
      by_cases hi : i ∈ Set.range c <;>
      by_cases hj : j ∈ Set.range c <;> simp [ha, hi, hj]

theorem nativeBoundaryInitialOf_add_sub (H : FramedCombination)
    (A B C : FramedShape → Mat d) :
    boundaryInitialOf H (fun τ => A τ + B τ - C τ) =
      boundaryInitialOf H A + boundaryInitialOf H B - boundaryInitialOf H C := by
  simp only [boundaryInitialOf, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

theorem nativeBoundaryForcingOf_add_sub (H : FramedCombination)
    (A B C : FramedShape → Mat d) (n : ℕ) :
    boundaryForcingOf H (fun τ => A τ + B τ - C τ) n =
      boundaryForcingOf H A n + boundaryForcingOf H B n - boundaryForcingOf H C n := by
  cases n <;> simp only [boundaryForcingOf, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> abel

theorem nativeForcingPrimitive_add_sub (i j k : Mat d)
    (E F G : ℕ → Mat d) (n : ℕ) :
    forcingPrimitive (i + j - k) (fun r => E r + F r - G r) n =
      forcingPrimitive i E n + forcingPrimitive j F n - forcingPrimitive k G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forcingPrimitive_succ, ih, forcingPrimitive_succ,
      forcingPrimitive_succ, forcingPrimitive_succ]
    abel

theorem nativeFreshResponse_add_sub (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ)
    (A B C : FramedShape → Mat d) :
    EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse H v γ T (fun τ => A τ + B τ - C τ) =
      EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse H v γ T A + EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse H v γ T B -
        EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse H v γ T C := by
  have hf : boundaryForcingOf H (fun τ => A τ + B τ - C τ) =
      fun n => boundaryForcingOf H A n + boundaryForcingOf H B n - boundaryForcingOf H C n :=
    funext (nativeBoundaryForcingOf_add_sub H A B C)
  simp only [EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse, nativeBoundaryInitialOf_add_sub, hf,
    rawPrimitiveConvolution, nativeForcingPrimitive_add_sub,
    map_add, map_sub, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

noncomputable def singleARaw (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse H v γ T (fun τ => freshSingleACollision τ v)

noncomputable def singleBRaw (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse H v γ T (fun τ => freshSingleBCollision τ v)

noncomputable def doubleRaw (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse H v γ T (fun τ => freshDoubleCollision τ v)

/-- The actual full signed convolution splits at its literal cutoff. -/
theorem actualFreshCoordinateRawResponse_eq_single_add_single_sub_double
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    actualFreshCoordinateRawResponse H v γ T =
      singleARaw H v γ T + singleBRaw H v γ T - doubleRaw H v γ T := by
  have he : (fun τ => freshSampleCoordinateCollision τ v) =
      fun τ => freshSingleACollision τ v + freshSingleBCollision τ v - freshDoubleCollision τ v :=
    funext (fun τ => freshSampleCoordinateCollision_eq_single_add_single_sub_double τ v)
  change EllipsoidFitting.Graph.MPInsertion.GaussianIBP.fullFreshSectorResponse H v γ T (fun τ => freshSampleCoordinateCollision τ v) = _
  rw [he, nativeFreshResponse_add_sub]
  rfl

/-- A concrete double-hit counterterm. No centering or expectation
identity is asserted by this definition. -/
noncomputable def doubleCounterterm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  doubleRaw H v γ T - boundaryPairLeadingRawResponse H v γ T

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

end

/-! ## `long_double_decomposition` -/

section

/-!
The actual double-hit source has four-creation, two-creation and zero-creation
parts. The zero-creation part is exactly the finite boundary-leading field.
All numerical coordinate coincidences and original source embeddings remain.
-/

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

open ProperRecursion OriginalEstimatesProof WrapProductBridge SeedFirstWrapContractions
  FreshBoundaryPairContractions MPInsertion.GaussianIBP GaussianMehler
  GaussianPolynomialEnergy FreshBoundaryCovariance HorizontalMPEvolution
  MPForcedRecurrence VerticalLongFiniteCoefficients

variable {d m : ℕ}

/-- The four cross-contractions, with a second Wick factor on the two
uncontracted coordinates. Repeated numerical equalities are all retained. -/
noncomputable def secondWickContacts (ν : ℝ) (x : Fin d → ℝ) (i j u v : Fin d) : ℝ :=
  (if i = u then x j*x v-ν*(if j = v then 1 else 0) else 0) +
  (if i = v then x j*x u-ν*(if j = u then 1 else 0) else 0) +
  (if j = u then x i*x v-ν*(if i = v then 1 else 0) else 0) +
  (if j = v then x i*x u-ν*(if i = u then 1 else 0) else 0)

noncomputable def zeroWickContacts (i j u v : Fin d) : ℝ :=
  (if i = u ∧ j = v then 1 else 0) + (if i = v ∧ j = u then 1 else 0)

/-- Offdiagonal output and distinct original source boundaries eliminate
only the two within-pair contractions; every cross-contraction survives. -/
theorem quartic_eq_fourth_second_zero (ν : ℝ) (x : Fin d → ℝ)
    (i j u v : Fin d) (hij : i ≠ j) (huv : u ≠ v) :
    x i*x j*x u*x v = fourthWickExpression ν x i j u v +
      ν*secondWickContacts ν x i j u v + ν^2*zeroWickContacts i j u v := by
  unfold fourthWickExpression secondWickContacts zeroWickContacts
  simp only [ite_eq_right hij, ite_eq_right huv, zero_mul, zero_add]
  by_cases hiu : i = u <;> by_cases hiv : i = v <;>
    by_cases hju : j = u <;> by_cases hjv : j = v <;>
    simp_all [eq_comm] <;> ring

/-- Native double-hit fourth Wick field, with the full original source
weight, fresh-row gate, and both original-coordinate occupancy masks. -/
noncomputable def fourthSource (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑a : Fin m, ∑s : Fin τ.squares ↪ Fin m,
      ∑c : Fin (τ.interior+2) ↪ Fin d,
        if a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          fourthWickExpression ((d : ℝ)⁻¹) (v a) i j
            (c τ.toShape.left) (c τ.toShape.right)*τ.toShape.labelingWeight v s c else 0

/-- Native double-hit two-creation field, including its exact factor ν. -/
noncomputable def secondSource (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑a : Fin m, ∑s : Fin τ.squares ↪ Fin m,
      ∑c : Fin (τ.interior+2) ↪ Fin d,
        if a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          (d : ℝ)⁻¹*secondWickContacts ((d : ℝ)⁻¹) (v a) i j
            (c τ.toShape.left) (c τ.toShape.right)*τ.toShape.labelingWeight v s c else 0

/-- Native zero-creation field, before evaluating its finite fresh-row sum. -/
noncomputable def zeroSource (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑a : Fin m, ∑s : Fin τ.squares ↪ Fin m,
      ∑c : Fin (τ.interior+2) ↪ Fin d,
        if a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          ((d : ℝ)⁻¹)^2*zeroWickContacts i j
            (c τ.toShape.left) (c τ.toShape.right)*τ.toShape.labelingWeight v s c else 0

/-- The full native double-hit source opens before any norm estimate. -/
theorem freshDoubleCollision_eq_fourth_second_zero (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    freshDoubleCollision τ v = fourthSource τ v + secondSource τ v + zeroSource τ v := by
  ext i j
  by_cases hij : i = j
  · simp only [freshDoubleCollision, fourthSource, secondSource, zeroSource,
      Matrix.add_apply, ite_eq_left hij, add_zero]
  · simp only [freshDoubleCollision, fourthSource, secondSource, zeroSource,
      Matrix.add_apply, ite_eq_right hij, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases hg : a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c
    · simp only [ite_eq_left hg, interaction]
      rw [quartic_eq_fourth_second_zero ((d : ℝ)⁻¹) (v a) i j
        (c τ.toShape.left) (c τ.toShape.right) hij (CompressedLiftGram.CompensatedHeadPath.CollisionHead.boundary_coordinates_ne τ c)]
      ring
    · simp only [ite_eq_right hg, add_zero]

theorem zeroWickContacts_eq_match (τ : FramedShape)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) (hij : i ≠ j) :
    zeroWickContacts i j (c τ.toShape.left) (c τ.toShape.right) =
      if boundaryPairMatch τ c i j then 1 else 0 := by
  unfold zeroWickContacts boundaryPairMatch
  have hflip₁ : (i = c τ.toShape.left ∧ j = c τ.toShape.right) =
      (c τ.toShape.left = i ∧ c τ.toShape.right = j) := by
    apply propext
    exact and_congr eq_comm eq_comm
  have hflip₂ : (i = c τ.toShape.right ∧ j = c τ.toShape.left) =
      (c τ.toShape.left = j ∧ c τ.toShape.right = i) := by
    apply propext
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂.symm, h₁.symm⟩
  simp only [hflip₁, hflip₂]
  by_cases h₁ : c τ.toShape.left = i ∧ c τ.toShape.right = j
  · have h₂ : ¬(c τ.toShape.left = j ∧ c τ.toShape.right = i) :=
      fun h => hij (h₁.1.symm.trans h.1)
    rw [ite_eq_left h₁, ite_eq_right h₂, ite_eq_left (Or.inl h₁), add_zero]
  · rw [ite_eq_right h₁]
    simp only [h₁, false_or, zero_add]

theorem sum_fresh_constant (τ : FramedShape) (s : Fin τ.squares ↪ Fin m) (z : ℝ) :
    (∑a : Fin m, if a ∉ Set.range s then z else 0) = ((m-τ.squares : ℕ) : ℝ)*z := by
  have hf : Finset.univ.filter (fun a : Fin m => a ∉ Set.range s) = (Finset.univ.map s)ᶜ := by
    ext a
    simp [Set.mem_range]
  rw [←Finset.sum_filter, hf, Finset.sum_const, available_sample_card]
  simp only [nsmul_eq_mul]

theorem matching_weight_sum (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (i j : Fin d) (hij : i ≠ j) :
    (∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0) =
      τ.toShape.matrix v i j + τ.toShape.matrix v j i := by
  change _ =
    (∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if c τ.toShape.left = i ∧ c τ.toShape.right = j then τ.toShape.labelingWeight v s c else 0) +
    (∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if c τ.toShape.left = j ∧ c τ.toShape.right = i then τ.toShape.labelingWeight v s c else 0)
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  unfold boundaryPairMatch
  by_cases h₁ : c τ.toShape.left = i ∧ c τ.toShape.right = j
  · have h₂ : ¬(c τ.toShape.left = j ∧ c τ.toShape.right = i) :=
      fun h => hij (h₁.1.symm.trans h.1)
    rw [ite_eq_left (Or.inl h₁), ite_eq_left h₁, ite_eq_right h₂, add_zero]
  · simp only [h₁, false_or, ite_false, zero_add]

/-- The two zero-creation cross-pairings give exactly the finite boundary
counterterm, with no calibration, source-size or dimension assumption. -/
theorem zeroSource_eq_boundaryPairLeadingMatrix (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : zeroSource τ v = boundaryPairLeadingMatrix τ v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [zeroSource, boundaryPairLeadingMatrix, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, FramedShape.matrix_diag_eq_zero,
      ite_true, add_zero, smul_zero]
  · simp only [zeroSource, boundaryPairLeadingMatrix, ite_eq_right hij,
      Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    have hlocal (a : Fin m) (s : Fin τ.squares ↪ Fin m)
        (c : Fin (τ.interior+2) ↪ Fin d) :
        (if a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          ((d : ℝ)⁻¹)^2*zeroWickContacts i j
            (c τ.toShape.left) (c τ.toShape.right)*τ.toShape.labelingWeight v s c else 0) =
        if a ∉ Set.range s then ((d : ℝ)⁻¹)^2*
          (if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0) else 0 := by
      rw [zeroWickContacts_eq_match τ c i j hij]
      by_cases ha : a ∉ Set.range s
      · by_cases hc : boundaryPairMatch τ c i j
        · obtain ⟨hi, hj⟩ := CompressedLiftGram.CompensatedHeadPath.CollisionHead.boundaryPairMatch_has_coordinates τ c i j hc
          have hg : a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c := ⟨ha, hi, hj⟩
          simp only [ite_eq_left hg, ite_eq_left ha, ite_eq_left hc, mul_one]
        · simp only [ite_eq_right hc, mul_zero, zero_mul, ite_self]
      · rw [ite_eq_right (fun hg => ha hg.1), ite_eq_right ha]
    simp_rw [hlocal]
    let F := fun (a : Fin m) (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) =>
      if a ∉ Set.range s then ((d : ℝ)⁻¹)^2*
        (if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0) else 0
    change (∑a : Fin m, ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d, F a s c) = _
    calc
      _ = ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d, ∑a : Fin m, F a s c := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_comm]
      _ = (((m-τ.squares : ℕ) : ℝ)*((d : ℝ)⁻¹)^2)*
          (∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
            if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0) := by
        dsimp only [F]
        simp_rw [sum_fresh_constant]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := by
        rw [matching_weight_sum τ v i j hij]
        simp only [div_eq_mul_inv, inv_pow]

/-- Centering removes precisely the complete zero-creation branch. -/
theorem freshDoubleCollision_sub_leading_eq_fourth_add_second
    (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    freshDoubleCollision τ v - boundaryPairLeadingMatrix τ v = fourthSource τ v + secondSource τ v := by
  rw [freshDoubleCollision_eq_fourth_second_zero, zeroSource_eq_boundaryPairLeadingMatrix]
  abel

/-- The literal source remaining inside the actual double-hit response. -/
noncomputable def centeredSource (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d := fourthSource τ v + secondSource τ v

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end
