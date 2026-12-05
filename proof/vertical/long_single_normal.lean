import proof.vertical.long_single_defect_response
import graph.horizontal.source
import graph.vertical.gram_column_number
import graph.vertical.universal_wrap_differential
import proof.vertical.long_single_occupied_branch_moments
import graph.vertical.actual.fresh_primitive
import proof.vertical.long
import proof.vertical.long_double_source_transport
import graph.vertical.root.single
import graph.vertical.initial.derivative.source_moment
import graph.vertical.occupied_receiver_transfer
import graph.vertical.source.boundary_derivatives
import graph.compressed.mp_inverse_identity
import graph.horizontal.mp_signed_graph_telescope

/-!
# Long single normal

This module collects the following parts, each in its own section:

- `long_single_constraint_number`
- `long_single_constraint_ward`
- `long_single_created_moment`
- `long_single_fresh_initial`
- `long_single_normal`
-/

/-! ## `long_single_created_moment` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.SingleHitMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
open UsedBoundaryMoments DoubleHitMoments RemainingScaffold.VerticalLong.SingleHitDefect
variable {d m : ℕ}

noncomputable def nativeSingleCoefficient (K : PolyMat (Fin m × Fin d) d)
    (r : Fin m) (a b u v : Fin d) : SamplePoly d m :=
  singleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2) (r,(a,(b,(u,v))))

theorem nativeSingleCoefficient_apply (K : PolyMat (Fin m × Fin d) d)
    (r : Fin m) (a b u v : Fin d) :
    nativeSingleCoefficient K r a b u v = singleMaskLinear r a (K u v) := by
  rw [nativeSingleCoefficient, singleHitCoefficientField_apply]
  rfl

theorem nativeSingleCoefficient_mem (D : ℕ) (hD : 1 ≤ D)
    (K : PolyMat (Fin m × Fin d) d) (hK : ∀a b, K a b ∈ chaosSubmodule d D)
    (r : Fin m) (a b u v : Fin d) : nativeSingleCoefficient K r a b u v ∈ chaosSubmodule d D := by
  change singleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2)
    (r,(a,(b,(u,v)))) ∈ chaosSubmodule d D
  exact singleHitCoefficientField_mem (d := d) (m := m) (B := Fin d × Fin d)
    D hD (fun ij : Fin d × Fin d => K ij.1 ij.2)
    (fun ij => hK ij.1 ij.2) (r,(a,(b,(u,v))))

theorem nativeSingleCoefficient_energy (K : PolyMat (Fin m × Fin d) d) :
    (∑r : Fin m, ∑a : Fin d, ∑b : Fin d, ∑u : Fin d, ∑v : Fin d,
      nativeSingleCoefficient K r a b u v^2) =
      hilbertEnergyPolynomial (singleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2)) := by
  simp only [hilbertEnergyPolynomial, Fintype.sum_prod_type, nativeSingleCoefficient]

noncomputable def singleFourthPolynomial (K : PolyMat (Fin m × Fin d) d) :
    PolyMat (Fin m × Fin d) d := fun a b => if a=b then 0 else
      divergencePolynomial d (sameRowFourthLastField (nativeSingleCoefficient K)) (a,b)

theorem singleFourthPolynomial_eq_masked (K : PolyMat (Fin m × Fin d) d) (a b : Fin d) :
    singleFourthPolynomial K a b = if a=b then 0 else
      divergencePolynomial d (sameRowFourthLastField (nativeSingleCoefficient K)) (a,b) := rfl

noncomputable def singleSecondPolynomial (K : PolyMat (Fin m × Fin d) d) :
    PolyMat (Fin m × Fin d) d := fun a b => if a=b then 0 else
      (d : ℝ)⁻¹ • (∑k : Fin 4, contactBranch (nativeSingleCoefficient K) k (a,b))

noncomputable def singleCreatedPolynomial (K : PolyMat (Fin m × Fin d) d) :
    PolyMat (Fin m × Fin d) d := singleFourthPolynomial K + singleSecondPolynomial K

theorem singleSecondPolynomial_eq_branches (K : PolyMat (Fin m × Fin d) d) (a b : Fin d) :
    singleSecondPolynomial K a b = if a=b then 0 else
      (d : ℝ)⁻¹ • (∑k : Fin 4, contactBranch (nativeSingleCoefficient K) k (a,b)) := rfl

noncomputable def singleHitMomentNumerator (D : ℕ) : ℝ :=
  (2 : ℝ)^40*(D+4 : ℝ)^4*freshRowMomentConstant D*columnOccupancyMomentConstant D

end EllipsoidFitting.Graph.SingleHitMoments

end

/-! ## `long_single_normal` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  GaussianMehler GaussianCreationMoment DoubleHit SingleHitMoments
variable {d m : ℕ}

/-- Whole-source four-creation row contraction. -/
noncomputable def oneFourthRow (r : Fin m) (i j : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K := ∑u : Fin d, ∑v : Fin d,
    creationOperator d (r,i) (creationOperator d (r,j)
      (creationOperator d (r,u) (creationOperator d (r,v) (singleMaskLinear r i (K u v)))))
  map_add' K L := by
    simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a K := by
    simp only [Matrix.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- The four cross-contact contractions of that same whole-source tensor. -/
noncomputable def oneSecondRow (r : Fin m) (i j : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K :=
    (∑v : Fin d, creationOperator d (r,j) (creationOperator d (r,v) (singleMaskLinear r i (K i v))))+
    (∑u : Fin d, creationOperator d (r,j) (creationOperator d (r,u) (singleMaskLinear r i (K u i))))+
    (∑v : Fin d, creationOperator d (r,i) (creationOperator d (r,v) (singleMaskLinear r i (K j v))))+
    (∑u : Fin d, creationOperator d (r,i) (creationOperator d (r,u) (singleMaskLinear r i (K u j))))
  map_add' K L := by
    simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
    abel
  map_smul' a K := by
    simp only [Matrix.smul_apply, map_smul, smul_add, Finset.smul_sum, RingHom.id_apply]

theorem oneFourthRow_single (r : Fin m) (i j a b : Fin d) (P : SamplePoly d m) :
    oneFourthRow r i j (Matrix.single a b P) =
      creationOperator d (r,i) (creationOperator d (r,j)
        (creationOperator d (r,a) (creationOperator d (r,b) (singleMaskLinear r i P)))) := by
  simp only [oneFourthRow, LinearMap.coe_mk, AddHom.coe_mk, Matrix.single_apply,
    apply_ite, map_zero, ite_and]
  simp

theorem oneSecondRow_single (r : Fin m) (i j a b : Fin d) (P : SamplePoly d m) :
    oneSecondRow r i j (Matrix.single a b P) =
      (if i = a then creationOperator d (r,j) (creationOperator d (r,b) (singleMaskLinear r i P)) else 0)+
      (if i = b then creationOperator d (r,j) (creationOperator d (r,a) (singleMaskLinear r i P)) else 0)+
      (if j = a then creationOperator d (r,i) (creationOperator d (r,b) (singleMaskLinear r i P)) else 0)+
      (if j = b then creationOperator d (r,i) (creationOperator d (r,a) (singleMaskLinear r i P)) else 0) := by
  simp only [oneSecondRow, LinearMap.coe_mk, AddHom.coe_mk, Matrix.single_apply]
  rw [DoubleHit.creationPair_single_rowSum, DoubleHit.creationPair_single_colSum,
    DoubleHit.creationPair_single_rowSum, DoubleHit.creationPair_single_colSum]

theorem oneFourthRow_source (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (r : Fin m) (i j : Fin d) :
    oneFourthRow r i j (τ.toShape.matrixPolynomial d m) =
      ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r ∉ Set.range s ∧ i ∈ Set.range c then
          fourthCreationLabel τ r s c i j else 0 := by
  rw [source_matrixPolynomial_eq_label_singles, map_sum]
  simp only [map_sum, oneFourthRow_single]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  rw [singleMaskLinear_sourceLabel τ hrow hcol]
  by_cases hg : r ∉ Set.range s ∧ i ∈ Set.range c
  · simp only [ite_eq_left hg]
    rfl
  · simp only [ite_eq_right hg, map_zero]

theorem oneSecondRow_source (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (r : Fin m) (i j : Fin d) :
    oneSecondRow r i j (τ.toShape.matrixPolynomial d m) =
      ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r ∉ Set.range s ∧ i ∈ Set.range c then
          secondCreationLabel τ r s c i j else 0 := by
  rw [source_matrixPolynomial_eq_label_singles, map_sum]
  simp only [map_sum, oneSecondRow_single]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  rw [singleMaskLinear_sourceLabel τ hrow hcol]
  by_cases hg : r ∉ Set.range s ∧ i ∈ Set.range c
  · simp only [ite_eq_left hg]
    rfl
  · simp only [ite_eq_right hg, map_zero, ite_self, add_zero]

theorem singleFourthPolynomial_eq_rows (K : PolyMat (Fin m×Fin d) d) (i j : Fin d) :
    singleFourthPolynomial K i j = if i=j then 0 else ∑r : Fin m, oneFourthRow r i j K := by
  simp only [singleFourthPolynomial, sameRowFourth_divergence, oneFourthRow,
    LinearMap.coe_mk, AddHom.coe_mk, nativeSingleCoefficient_apply, map_sum]

theorem singleSecondPolynomial_eq_rows (K : PolyMat (Fin m×Fin d) d) (i j : Fin d) :
    singleSecondPolynomial K i j = if i=j then 0 else
      (d : ℝ)⁻¹ • (∑r : Fin m, oneSecondRow r i j K) := by
  simp only [singleSecondPolynomial, Fin.sum_univ_four, DoubleHitMoments.contactBranch,
    sameRowSecond_divergence, oneSecondRow, LinearMap.coe_mk, AddHom.coe_mk,
    nativeSingleCoefficient_apply, map_sum, Finset.sum_add_distrib]

noncomputable def oneCreatedFull (i j : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] SamplePoly d m :=
  (if i=j then 0 else ∑r : Fin m, oneFourthRow r i j)+
    (d : ℝ)⁻¹ • (if i=j then 0 else ∑r : Fin m, oneSecondRow r i j)

theorem singleCreatedPolynomial_eq_full (K : PolyMat (Fin m×Fin d) d) (i j : Fin d) :
    singleCreatedPolynomial K i j = oneCreatedFull i j K := by
  simp only [singleCreatedPolynomial, Matrix.add_apply, singleFourthPolynomial_eq_rows,
    singleSecondPolynomial_eq_rows, oneCreatedFull, LinearMap.add_apply, LinearMap.smul_apply]
  by_cases hij : i=j <;>
    simp only [hij, ite_true, ite_false, LinearMap.zero_apply, LinearMap.sum_apply, smul_zero]

theorem singleCreatedPolynomial_source_expand (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (i j : Fin d) :
    singleCreatedPolynomial (τ.toShape.matrixPolynomial d m) i j = if i=j then 0 else
      ∑r : Fin m, ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r ∉ Set.range s ∧ i ∈ Set.range c then
          fourthCreationLabel τ r s c i j+(d : ℝ)⁻¹ • secondCreationLabel τ r s c i j else 0 := by
  simp only [singleCreatedPolynomial, Matrix.add_apply, singleFourthPolynomial_eq_rows,
    singleSecondPolynomial_eq_rows]
  by_cases hij : i=j
  · simp only [ite_eq_left hij, add_zero]
  · simp only [ite_eq_right hij, oneFourthRow_source τ hrow hcol,
      oneSecondRow_source τ hrow hcol, Finset.smul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> module

noncomputable def oneZeroSource (τ : FramedShape) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i=j then 0 else
    ∑r : Fin m, ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if r ∉ Set.range s ∧ i ∈ Set.range c then
        ((d : ℝ)⁻¹)^2*zeroWickContacts i j (c τ.toShape.left) (c τ.toShape.right)*
          τ.toShape.labelingWeight v s c else 0

/-- A zero-creation matching forces both original boundary columns, so
the second output occupancy mask is redundant in the one-hit zero branch. -/
theorem oneZeroSource_eq_doubleZeroSource (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    oneZeroSource τ v = zeroSource τ v := by
  apply Matrix.ext
  intro i j
  by_cases hij : i=j
  · simp only [oneZeroSource, zeroSource, ite_eq_left hij]
  · simp only [oneZeroSource, zeroSource, ite_eq_right hij]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    rw [zeroWickContacts_eq_match τ c i j hij]
    by_cases hc : FreshBoundaryPairContractions.boundaryPairMatch τ c i j
    · obtain ⟨hi,hj⟩ := CompressedLiftGram.CompensatedHeadPath.CollisionHead.boundaryPairMatch_has_coordinates τ c i j hc
      by_cases hr : r ∉ Set.range s
      · have h₁ : r ∉ Set.range s ∧ i ∈ Set.range c := ⟨hr,hi⟩
        have h₂ : r ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c := ⟨hr,hi,hj⟩
        rw [ite_eq_left h₁, ite_eq_left h₂]
      · rw [ite_eq_right (fun hg => hr hg.1), ite_eq_right (fun hg => hr hg.1)]
    · simp only [ite_eq_right hc, mul_zero, zero_mul, ite_self]

theorem oneZeroSource_eq_boundaryPairLeadingMatrix (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    oneZeroSource τ v = boundaryPairLeadingMatrix τ v :=
  (oneZeroSource_eq_doubleZeroSource τ v).trans (zeroSource_eq_boundaryPairLeadingMatrix τ v)

/-- The actual native one-hit source is its genuine two/four creation
field plus exactly the same finite zero-creation boundary counterterm. -/
theorem singleCreatedPolynomial_source_eval (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (singleCreatedPolynomial (τ.toShape.matrixPolynomial d m) i j) =
        (freshSingleACollision τ v-boundaryPairLeadingMatrix τ v) i j := by
  rw [←oneZeroSource_eq_boundaryPairLeadingMatrix]
  rw [singleCreatedPolynomial_source_expand τ hrow hcol]
  by_cases hij : i=j
  · simp only [freshSingleACollision, oneZeroSource, Matrix.sub_apply, ite_eq_left hij, map_zero, sub_zero]
  · simp only [ite_eq_right hij, map_sum, freshSingleACollision, oneZeroSource,
      Matrix.sub_apply, ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases hg : r ∉ Set.range s ∧ i ∈ Set.range c
    · rw [ite_eq_left hg, ite_eq_left hg, ite_eq_left hg]
      rw [map_add, MvPolynomial.smul_eval, fourthCreationLabel_eval τ r s c i j hg.1 v,
        secondCreationLabel_eval τ r s c i j hg.1 v]
      simp only [WrapProductBridge.interaction]
      rw [quartic_eq_fourth_second_zero ((d : ℝ)⁻¹) (v r) i j
        (c τ.toShape.left) (c τ.toShape.right) hij (CompressedLiftGram.CompensatedHeadPath.CollisionHead.boundary_coordinates_ne τ c)]
      ring
    · simp only [ite_eq_right hg, map_zero, sub_zero]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
