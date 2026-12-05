import proof.vertical.long_double_source_transport
import proof.vertical.long
import graph.vertical.finite.coefficient_initial
import graph.vertical.triple_creation_occupied

/-!
# Long single defect response

This module collects the following parts, each in its own section:

- `long_double_source_moment`
- `long_double_component_moment`: Actual centered double-hit initial/later component moments. The root return weight is retained on the old source before transport. Both forcing terms use the proved source estimate, with one common or
- `long_single_profile`
- `long_single_defect_response`
-/

/-! ## `long_single_profile` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy
  MPInsertion.GaussianIBP HomogeneousSourceSlices VerticalRepeatedRowSplit MPForcedRecurrence
variable {d m : ℕ}

/-- The same original signed source, with exactly j wraps. -/
noncomputable def stemSourcePolynomial (H : FramedCombination) (j : ℕ) : PolyMat (Fin m×Fin d) d :=
  ∑τ∈H.support,H τ • (FramedShape.stem j τ).toShape.matrixPolynomial d m

/-- Every literal finite root-return coefficient is retained in this
defect. No smallness or capacity is needed for its definition. -/
noncomputable def rootReturnDefectPolynomial (H : FramedCombination) (j : ℕ) : PolyMat (Fin m×Fin d) d :=
  ∑τ∈H.support,H τ • ((rootPairCoefficient (FramedShape.stem j τ) d-1) •
    (FramedShape.stem j τ).toShape.matrixPolynomial d m)

noncomputable def signedRootReturnDefectPrefix (H : FramedCombination) (j : ℕ) : PolyMat (Fin m×Fin d) d :=
  ∑i∈Finset.range j,(-1 : ℝ)^(j-i) • rootReturnDefectPolynomial H i

theorem stemSourcePolynomial_zero (H : FramedCombination) :
    stemSourcePolynomial (d:=d) (m:=m) H 0=framedPolynomial d m H := by
  simp only [stemSourcePolynomial,FramedShape.stem,framedPolynomial,
    Finsupp.linearCombination_apply,Finsupp.sum]

theorem actualFreshSourceForcingPolynomial_eq_stem_and_defect (H : FramedCombination) (j : ℕ) :
    actualFreshSourceForcingPolynomial (d:=d) (m:=m) H j =
      -stemSourcePolynomial H (j+1)-stemSourcePolynomial H j-rootReturnDefectPolynomial H j := by
  simp only [actualFreshSourceForcingPolynomial,stemSourcePolynomial,
    rootReturnDefectPolynomial,FramedShape.stem,sub_smul,one_smul,smul_sub,
    smul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

theorem signedRootReturnDefectPrefix_zero (H : FramedCombination) :
    signedRootReturnDefectPrefix (d:=d) (m:=m) H 0=0 := by
  simp only [signedRootReturnDefectPrefix,Finset.range_zero,Finset.sum_empty]

theorem signedRootReturnDefectPrefix_succ (H : FramedCombination) (j : ℕ) :
    signedRootReturnDefectPrefix (d:=d) (m:=m) H (j+1)=
      -rootReturnDefectPolynomial H j-signedRootReturnDefectPrefix H j := by
  unfold signedRootReturnDefectPrefix
  rw [Finset.sum_range_succ]
  have hs : (∑i∈Finset.range j,(-1 : ℝ)^(j+1-i) • rootReturnDefectPolynomial (d:=d) (m:=m) H i)=
      -(∑i∈Finset.range j,(-1 : ℝ)^(j-i) • rootReturnDefectPolynomial H i) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have he : j+1-i=(j-i)+1 := by have hh:=Finset.mem_range.mp hi;omega
    rw [he,pow_succ,mul_neg_one,neg_smul]
  rw [hs,show j+1-j=1 by omega,pow_one,neg_one_smul]
  abel

/-- Exact principal signed-stem profile of the actual source primitive.
The complete finite root-return defect remains explicit. This does not
identify the single-hit response with insertion. -/
theorem actualFreshSourcePrimitivePolynomial_eq_stem_and_finite_defect
    (H : FramedCombination) (j : ℕ) :
    actualFreshSourcePrimitivePolynomial (d:=d) (m:=m) H j =
      -stemSourcePolynomial H j+signedRootReturnDefectPrefix H j := by
  induction j with
  | zero =>
    rw [signedRootReturnDefectPrefix_zero,add_zero,stemSourcePolynomial_zero]
    rfl
  | succ j ih =>
    change actualFreshSourceForcingPolynomial H j-actualFreshSourcePrimitivePolynomial H j=_
    rw [actualFreshSourceForcingPolynomial_eq_stem_and_defect,ih,
      signedRootReturnDefectPrefix_succ]
    abel

noncomputable def rootReturnCoefficientAt (d n j : ℕ) : ℝ :=
  ((d-(2*(n+j)+1)).descFactorial 2 : ℝ)/(d : ℝ)^2

theorem rootPairCoefficient_stem_fixed_square (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) (n j : ℕ) (hs : τ.squares=n) :
    rootPairCoefficient (FramedShape.stem j τ) d=rootReturnCoefficientAt d n j := by
  have hc:=source_column_count_eq_twice_squares_add_one (FramedShape.stem j τ)
    (FramedShape.stem_degreeFourRows j hrow) (FramedShape.stem_regularColumns j hcol)
  rw [FramedShape.stem_squares,hs] at hc
  have hc' : (FramedShape.stem j τ).interior+2=2*(n+j)+1 := by omega
  simp only [rootPairCoefficient,rootReturnCoefficientAt,hc']

/-- On a square-homogeneous original source, the defect is a scalar
multiple of the same signed stem source, preserving all cancellations. -/
theorem rootReturnDefectPolynomial_squareSlice (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (hcol : ∀τ∈H.support,τ.RegularColumns)
    (n j : ℕ) :
    rootReturnDefectPolynomial (d:=d) (m:=m) (framedSquareSlice H n) j=
      (rootReturnCoefficientAt d n j-1) • stemSourcePolynomial (framedSquareSlice H n) j := by
  simp only [rootReturnDefectPolynomial,stemSourcePolynomial,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  obtain ⟨hτ,hs⟩ := Finset.mem_filter.mp hτ
  rw [rootPairCoefficient_stem_fixed_square τ (hrow τ hτ) (hcol τ hτ) n j hs]
  exact smul_comm _ _ _

/-- The scalar finite defect has its actual 1/d suppression, with the
literal capacity sufficient for both descending-factorial labels. -/
theorem abs_rootReturnCoefficientAt_sub_one_le (n j : ℕ)
    (hcapacity : 2*(n+j)+2≤ d) :
    |rootReturnCoefficientAt d n j-1|≤(4*(n+j : ℕ)+3 : ℝ)/(d : ℝ) := by
  have hd : (0 : ℝ)< d := by exact_mod_cast (show 0< d by omega)
  let c : ℝ := (2*(n+j)+1 : ℕ)
  have hcap : c+1≤(d : ℝ) := by dsimp [c];exact_mod_cast hcapacity
  have hc : 0≤ c := by dsimp [c];positivity
  have hn0 : 2*(n+j)+1≤ d := by omega
  have hcast : ((d-(2*(n+j)+1) : ℕ) : ℝ)=(d : ℝ)-c := Nat.cast_sub hn0
  have hcast' : ((d-(2*(n+j)+2) : ℕ) : ℝ)=(d : ℝ)-(c+1) := by
    rw [Nat.cast_sub hcapacity]
    dsimp [c]
    push_cast
    ring
  have he : rootReturnCoefficientAt d n j=((d : ℝ)-c)*((d : ℝ)-(c+1))/(d : ℝ)^2 := by
    unfold rootReturnCoefficientAt
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.mul_one,
      Nat.sub_zero,Nat.sub_sub,Nat.cast_mul,hcast]
    rw [show 2*(n+j)+1+1=2*(n+j)+2 by omega,hcast']
    ring
  have hle : rootReturnCoefficientAt d n j≤1 := by
    rw [he]
    apply (div_le_one (sq_pos_of_pos hd)).mpr
    simpa only [pow_two] using mul_le_mul (sub_le_self (d : ℝ) hc)
      (sub_le_self (d : ℝ) (by linarith only [hc]))
      (by linarith only [hcap]) hd.le
  rw [abs_of_nonpos (by linarith only [hle])]
  have hrem : 1-rootReturnCoefficientAt d n j=(2*c+1)/(d : ℝ)-c*(c+1)/(d : ℝ)^2 := by
    rw [he]
    field_simp [ne_of_gt hd]
    ring
  have hec : (4*(n+j : ℕ)+3 : ℝ)=2*c+1 := by dsimp [c];push_cast;ring
  rw [hec]
  have hsmall : 0≤ c*(c+1)/(d : ℝ)^2 := by positivity
  linarith only [hrem,hsmall]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

end

/-! ## `long_single_defect_response` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  WrapProductBridge SeedFirstWrapContractions FreshBoundaryCovariance
  HorizontalMPEvolution MPForcedRecurrence VerticalLongFiniteCoefficients
  VerticalLongNormalOccupied WrapTelescope VerticalRepeatedRowSplit HomogeneousSourceSlices

variable {d m : ℕ}

noncomputable def singleMaskLinear (r : Fin m) (i : Fin d) :
    SamplePoly d m →ₗ[ℝ] SamplePoly d m :=
  (LinearMap.id-rowOccupancyLinear r).comp (columnOccupancyLinear i)

theorem singleMaskLinear_sourceLabel (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (r : Fin m) (i : Fin d)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) :
    singleMaskLinear r i (sourceLabelPolynomial τ s c) =
      if r ∉ Set.range s ∧ i ∈ Set.range c then sourceLabelPolynomial τ s c else 0 := by
  change columnOccupancyLinear i (sourceLabelPolynomial τ s c)-
    rowOccupancyLinear r (columnOccupancyLinear i (sourceLabelPolynomial τ s c)) = _
  rw [columnOccupancy_sourceLabel τ hcol s c i]
  by_cases hi : i ∈ Set.range c
  · rw [ite_eq_left hi, rowOccupancy_sourceLabel τ hrow s c r]
    by_cases hr : r ∈ Set.range s <;> simp_all
  · simp only [ite_eq_right hi, map_zero, sub_zero]
    simp [hi]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
