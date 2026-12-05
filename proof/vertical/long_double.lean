import proof.vertical.long_double_decomposition

/-!
# Long double

This module collects the following parts, each in its own section:

- `long_double_creation`
- `long_double_influence`
- `long_double_operator`
-/

/-! ## `long_double_creation` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

open ProperRecursion OriginalEstimatesProof MPInsertion.GaussianIBP GaussianMehler
  GaussianPolynomialEnergy

variable {d m : ℕ}

/-- The actual four successive creation operations on one original signed
source-label polynomial; no derivative is moved off that source by fiat. -/
noncomputable def fourthCreationLabel (τ : FramedShape) (r : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (i j : Fin d) : SamplePoly d m :=
  creationOperator d (r,i) (creationOperator d (r,j)
    (creationOperator d (r,c τ.toShape.left) (creationOperator d (r,c τ.toShape.right)
      (sourceLabelPolynomial τ s c))))

/-- Two creation operations on the same actual original source. -/
noncomputable def secondCreationPair (τ : FramedShape) (r : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (x y : Fin d) : SamplePoly d m :=
  creationOperator d (r,x) (creationOperator d (r,y) (sourceLabelPolynomial τ s c))

noncomputable def secondCreationLabel (τ : FramedShape) (r : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (i j : Fin d) : SamplePoly d m :=
  (if i = c τ.toShape.left then secondCreationPair τ r s c j (c τ.toShape.right) else 0) +
  (if i = c τ.toShape.right then secondCreationPair τ r s c j (c τ.toShape.left) else 0) +
  (if j = c τ.toShape.left then secondCreationPair τ r s c i (c τ.toShape.right) else 0) +
  (if j = c τ.toShape.right then secondCreationPair τ r s c i (c τ.toShape.left) else 0)

/-- Actual source freshness justifies all four absent source derivatives,
including repeated numerical coincidences among the opened coordinates. -/
theorem fourthCreationLabel_eval (τ : FramedShape) (r : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (i j : Fin d) (hr : r ∉ Set.range s) (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2) (fourthCreationLabel τ r s c i j) =
      fourthWickExpression ((d : ℝ)⁻¹) (v r) i j
        (c τ.toShape.left) (c τ.toShape.right)*τ.toShape.labelingWeight v s c := by
  have hz (a : Fin d) : MvPolynomial.pderiv (r,a) (sourceLabelPolynomial τ s c) = 0 :=
    sourceLabelPolynomial_pderiv_fresh τ s c r a hr
  unfold fourthCreationLabel
  rw [fourth_creation_mul_of_fresh d (r,i) (r,j) (r,c τ.toShape.left) (r,c τ.toShape.right)
    (sourceLabelPolynomial τ s c) (hz i) (hz j) (hz _) (hz _)]
  rw [fourthWickPolynomial_injective d (fun a : Fin d => (r,a))
    (fun _ _ h => congrArg Prod.snd h)]
  simp only [map_mul, sourceLabelPolynomial_eval]
  congr 1
  simp only [fourthWickExpression, map_add, map_sub, map_mul, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C]
  split_ifs <;> simp_all

theorem secondCreationPair_eval (τ : FramedShape) (r : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (x y : Fin d) (hr : r ∉ Set.range s) (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2) (secondCreationPair τ r s c x y) =
      (v r x*v r y-(d : ℝ)⁻¹*(if x = y then 1 else 0))*τ.toShape.labelingWeight v s c := by
  have hx := sourceLabelPolynomial_pderiv_fresh τ s c r x hr
  have hy := sourceLabelPolynomial_pderiv_fresh τ s c r y hr
  have he : creationOperator d (r,y) (sourceLabelPolynomial τ s c) =
      MvPolynomial.X (r,y)*sourceLabelPolynomial τ s c := by
    simp only [creationOperator, LinearMap.coe_mk, AddHom.coe_mk, hy, smul_zero, sub_zero]
  unfold secondCreationPair
  rw [he, creationOperator_mul_of_pderiv_eq_zero d (r,x) (MvPolynomial.X (r,y))
    (sourceLabelPolynomial τ s c) hx]
  simp only [map_mul, sourceLabelPolynomial_eval, creationOperator_eval, MvPolynomial.eval_X]
  by_cases hxy : x = y
  · subst y
    simp only [MvPolynomial.pderiv_X_self, map_one, ite_true, mul_one]
  · have hyx : (r,y) ≠ (r,x) := fun h => hxy (congrArg Prod.snd h).symm
    simp only [MvPolynomial.pderiv_X_of_ne hyx, map_zero, ite_eq_right hxy, mul_zero, sub_zero]

theorem secondCreationLabel_eval (τ : FramedShape) (r : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (i j : Fin d) (hr : r ∉ Set.range s) (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2) (secondCreationLabel τ r s c i j) =
      secondWickContacts ((d : ℝ)⁻¹) (v r) i j
        (c τ.toShape.left) (c τ.toShape.right)*τ.toShape.labelingWeight v s c := by
  unfold secondCreationLabel secondWickContacts
  split_ifs <;>
    simp_all only [map_add, map_zero, secondCreationPair_eval τ r s c _ _ hr v] <;>
    simp_all <;> ring

/-- The native fourth field is a masked sum of genuine four-creation
evaluations on original source labels. -/
theorem fourthSource_eq_creation_evaluations (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    fourthSource τ v i j = if i = j then 0 else
      ∑r : Fin m, ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          MvPolynomial.eval (fun rc => v rc.1 rc.2) (fourthCreationLabel τ r s c i j) else 0 := by
  by_cases hij : i = j
  · simp only [fourthSource, ite_eq_left hij]
  · simp only [fourthSource, ite_eq_right hij]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases hg : r ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c
    · rw [ite_eq_left hg, ite_eq_left hg, fourthCreationLabel_eval τ r s c i j hg.1 v]
    · rw [ite_eq_right hg, ite_eq_right hg]

/-- The native second field retains all four masked two-creation branches
and its exact variance factor. -/
theorem secondSource_eq_creation_evaluations (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    secondSource τ v i j = if i = j then 0 else
      ∑r : Fin m, ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          (d : ℝ)⁻¹*MvPolynomial.eval (fun rc => v rc.1 rc.2) (secondCreationLabel τ r s c i j) else 0 := by
  by_cases hij : i = j
  · simp only [secondSource, ite_eq_left hij]
  · simp only [secondSource, ite_eq_right hij]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases hg : r ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c
    · rw [ite_eq_left hg, ite_eq_left hg, secondCreationLabel_eval τ r s c i j hg.1 v]
      ring
    · rw [ite_eq_right hg, ite_eq_right hg]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end

/-! ## `long_double_operator` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

open ProperRecursion OriginalEstimatesProof MPInsertion.GaussianIBP GaussianMehler
  GaussianPolynomialEnergy

variable {d m : ℕ}

/-- The exact whole-source coefficient tensor used by the double-hit
normal ordering: fresh row followed by both original-column occupancies. -/
noncomputable def doubleMaskLinear (r : Fin m) (i j : Fin d) :
    SamplePoly d m →ₗ[ℝ] SamplePoly d m :=
  (LinearMap.id-rowOccupancyLinear r).comp
    ((columnOccupancyLinear i).comp (columnOccupancyLinear j))

theorem doubleMaskLinear_sourceLabel (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (r : Fin m) (i j : Fin d)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) :
    doubleMaskLinear r i j (sourceLabelPolynomial τ s c) =
      if r ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
        sourceLabelPolynomial τ s c else 0 := by
  change columnOccupancyLinear i (columnOccupancyLinear j (sourceLabelPolynomial τ s c))-
    rowOccupancyLinear r (columnOccupancyLinear i (columnOccupancyLinear j
      (sourceLabelPolynomial τ s c))) = _
  rw [columnOccupancy_sourceLabel τ hcol s c j]
  by_cases hj : j ∈ Set.range c
  · rw [ite_eq_left hj, columnOccupancy_sourceLabel τ hcol s c i]
    by_cases hi : i ∈ Set.range c
    · rw [ite_eq_left hi, rowOccupancy_sourceLabel τ hrow s c r]
      by_cases hr : r ∈ Set.range s <;> simp_all
    · simp only [ite_eq_right hi, map_zero, sub_zero]
      simp [hi]
  · simp only [ite_eq_right hj, map_zero, sub_zero]
    simp [hj]

/-- Whole-source four-creation row contraction. -/
noncomputable def fourthRow (r : Fin m) (i j : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K := ∑u : Fin d, ∑v : Fin d,
    creationOperator d (r,i) (creationOperator d (r,j)
      (creationOperator d (r,u) (creationOperator d (r,v) (doubleMaskLinear r i j (K u v)))))
  map_add' K L := by
    simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a K := by
    simp only [Matrix.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- The four cross-contact contractions of that same whole-source tensor. -/
noncomputable def secondRow (r : Fin m) (i j : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K :=
    (∑v : Fin d, creationOperator d (r,j) (creationOperator d (r,v) (doubleMaskLinear r i j (K i v))))+
    (∑u : Fin d, creationOperator d (r,j) (creationOperator d (r,u) (doubleMaskLinear r i j (K u i))))+
    (∑v : Fin d, creationOperator d (r,i) (creationOperator d (r,v) (doubleMaskLinear r i j (K j v))))+
    (∑u : Fin d, creationOperator d (r,i) (creationOperator d (r,u) (doubleMaskLinear r i j (K u j))))
  map_add' K L := by
    simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
    abel
  map_smul' a K := by
    simp only [Matrix.smul_apply, map_smul, smul_add, Finset.smul_sum, RingHom.id_apply]

theorem fourthRow_single (r : Fin m) (i j a b : Fin d) (P : SamplePoly d m) :
    fourthRow r i j (Matrix.single a b P) =
      creationOperator d (r,i) (creationOperator d (r,j)
        (creationOperator d (r,a) (creationOperator d (r,b) (doubleMaskLinear r i j P)))) := by
  simp only [fourthRow, LinearMap.coe_mk, AddHom.coe_mk, Matrix.single_apply,
    apply_ite, map_zero, ite_and]
  simp

/-- Summing a creation pair over the second index of a matrix unit picks out one term;
`L` is any linear mask (the single- and double-hit masks). -/
theorem creationPair_single_rowSum (L : SamplePoly d m →ₗ[ℝ] SamplePoly d m) (r : Fin m)
    (k a b x : Fin d) (P : SamplePoly d m) :
    (∑v : Fin d, creationOperator d (r,k) (creationOperator d (r,v)
      (L (if a = x ∧ b = v then P else 0)))) =
      if x = a then creationOperator d (r,k) (creationOperator d (r,b) (L P)) else 0 := by
  rw [Finset.sum_eq_single b (fun v _ hv => by rw [ite_eq_right (fun h => hv h.2.symm)]; simp)
    (by simp)]
  by_cases h : x = a
  · subst h
    simp
  · rw [ite_eq_right (fun h' => h h'.1.symm), ite_eq_right h]
    simp

/-- The column version of `creationPair_single_rowSum`. -/
theorem creationPair_single_colSum (L : SamplePoly d m →ₗ[ℝ] SamplePoly d m) (r : Fin m)
    (k a b x : Fin d) (P : SamplePoly d m) :
    (∑u : Fin d, creationOperator d (r,k) (creationOperator d (r,u)
      (L (if a = u ∧ b = x then P else 0)))) =
      if x = b then creationOperator d (r,k) (creationOperator d (r,a) (L P)) else 0 := by
  rw [Finset.sum_eq_single a (fun u _ hu => by rw [ite_eq_right (fun h => hu h.1.symm)]; simp)
    (by simp)]
  by_cases h : x = b
  · subst h
    simp
  · rw [ite_eq_right (fun h' => h h'.2.symm), ite_eq_right h]
    simp

theorem secondRow_single (r : Fin m) (i j a b : Fin d) (P : SamplePoly d m) :
    secondRow r i j (Matrix.single a b P) =
      (if i = a then creationOperator d (r,j) (creationOperator d (r,b) (doubleMaskLinear r i j P)) else 0)+
      (if i = b then creationOperator d (r,j) (creationOperator d (r,a) (doubleMaskLinear r i j P)) else 0)+
      (if j = a then creationOperator d (r,i) (creationOperator d (r,b) (doubleMaskLinear r i j P)) else 0)+
      (if j = b then creationOperator d (r,i) (creationOperator d (r,a) (doubleMaskLinear r i j P)) else 0) := by
  simp only [secondRow, LinearMap.coe_mk, AddHom.coe_mk, Matrix.single_apply]
  rw [creationPair_single_rowSum, creationPair_single_colSum, creationPair_single_rowSum,
    creationPair_single_colSum]

theorem fourthRow_source (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (r : Fin m) (i j : Fin d) :
    fourthRow r i j (τ.toShape.matrixPolynomial d m) =
      ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          fourthCreationLabel τ r s c i j else 0 := by
  rw [source_matrixPolynomial_eq_label_singles, map_sum]
  simp only [map_sum, fourthRow_single]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  rw [doubleMaskLinear_sourceLabel τ hrow hcol]
  by_cases hg : r ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c
  · simp only [ite_eq_left hg]
    rfl
  · simp only [ite_eq_right hg, map_zero]

theorem secondRow_source (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (r : Fin m) (i j : Fin d) :
    secondRow r i j (τ.toShape.matrixPolynomial d m) =
      ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          secondCreationLabel τ r s c i j else 0 := by
  rw [source_matrixPolynomial_eq_label_singles, map_sum]
  simp only [map_sum, secondRow_single]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  rw [doubleMaskLinear_sourceLabel τ hrow hcol]
  by_cases hg : r ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c
  · simp only [ite_eq_left hg]
    rfl
  · simp only [ite_eq_right hg, map_zero, ite_self, add_zero]

noncomputable def fourthFull (i j : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] SamplePoly d m :=
  if i = j then 0 else ∑r : Fin m, fourthRow r i j

noncomputable def secondFull (i j : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] SamplePoly d m :=
  (d : ℝ)⁻¹ • (if i = j then 0 else ∑r : Fin m, secondRow r i j)

noncomputable def fourthFieldPolynomial (K : PolyMat (Fin m×Fin d) d) :
    PolyMat (Fin m×Fin d) d := fun i j => fourthFull i j K

noncomputable def secondFieldPolynomial (K : PolyMat (Fin m×Fin d) d) :
    PolyMat (Fin m×Fin d) d := fun i j => secondFull i j K

noncomputable def centeredFieldPolynomial (K : PolyMat (Fin m×Fin d) d) :
    PolyMat (Fin m×Fin d) d := fourthFieldPolynomial K + secondFieldPolynomial K

theorem fourthFieldPolynomial_source_eval (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (fourthFieldPolynomial (τ.toShape.matrixPolynomial d m) i j) = fourthSource τ v i j := by
  rw [fourthSource_eq_creation_evaluations]
  by_cases hij : i = j
  · simp only [fourthFieldPolynomial, fourthFull, ite_eq_left hij, LinearMap.zero_apply, map_zero]
  · simp only [fourthFieldPolynomial, fourthFull, ite_eq_right hij, LinearMap.sum_apply,
      fourthRow_source τ hrow hcol, map_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> simp only [map_zero]

theorem secondFieldPolynomial_source_eval (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (secondFieldPolynomial (τ.toShape.matrixPolynomial d m) i j) = secondSource τ v i j := by
  rw [secondSource_eq_creation_evaluations]
  by_cases hij : i = j
  · simp only [secondFieldPolynomial, secondFull, ite_eq_left hij, smul_zero,
      LinearMap.zero_apply, map_zero]
  · simp only [secondFieldPolynomial, secondFull, ite_eq_right hij, LinearMap.smul_apply,
      LinearMap.sum_apply, secondRow_source τ hrow hcol, MvPolynomial.smul_eval,
      map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> simp only [map_zero, mul_zero]

/-- The entire original signed H remains inside the masked tensor before
creation or any moment estimate; no label-by-label triangle bound is used. -/
theorem fourthFieldPolynomial_framed_eval (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hcol : ∀τ∈H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (fourthFieldPolynomial (framedPolynomial d m H) i j) =
        (∑τ∈H.support, H τ • fourthSource τ v) i j := by
  have he : fourthFull i j (framedPolynomial d m H) =
      ∑τ∈H.support, H τ • fourthFull i j (τ.toShape.matrixPolynomial d m) := by
    simp only [framedPolynomial, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_smul]
  change MvPolynomial.eval (fun rc => v rc.1 rc.2) (fourthFull i j (framedPolynomial d m H)) = _
  rw [he]
  simp only [map_sum, MvPolynomial.smul_eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [show fourthFull i j (τ.toShape.matrixPolynomial d m) =
    fourthFieldPolynomial (τ.toShape.matrixPolynomial d m) i j from rfl,
    fourthFieldPolynomial_source_eval τ (hrow τ hτ) (hcol τ hτ)]

theorem secondFieldPolynomial_framed_eval (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hcol : ∀τ∈H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (secondFieldPolynomial (framedPolynomial d m H) i j) =
        (∑τ∈H.support, H τ • secondSource τ v) i j := by
  have he : secondFull i j (framedPolynomial d m H) =
      ∑τ∈H.support, H τ • secondFull i j (τ.toShape.matrixPolynomial d m) := by
    simp only [framedPolynomial, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_smul]
  change MvPolynomial.eval (fun rc => v rc.1 rc.2) (secondFull i j (framedPolynomial d m H)) = _
  rw [he]
  simp only [map_sum, MvPolynomial.smul_eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [show secondFull i j (τ.toShape.matrixPolynomial d m) =
    secondFieldPolynomial (τ.toShape.matrixPolynomial d m) i j from rfl,
    secondFieldPolynomial_source_eval τ (hrow τ hτ) (hcol τ hτ)]

/-- Exact native-to-tensor join for the centered double-hit signed source. -/
theorem centeredFieldPolynomial_framed_eval (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hcol : ∀τ∈H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2) (centeredFieldPolynomial (framedPolynomial d m H)) =
      ∑τ∈H.support, H τ • centeredSource τ v := by
  ext i j
  simp only [centeredFieldPolynomial, evalPolyMatrix_apply, Matrix.add_apply, map_add]
  rw [fourthFieldPolynomial_framed_eval H hrow hcol,
    secondFieldPolynomial_framed_eval H hrow hcol]
  simp only [centeredSource, smul_add, Finset.sum_add_distrib, Matrix.add_apply]

/-- The tensor field evaluates to the actual native double-hit source
minus its proved finite zero-creation counterterm. -/
theorem centeredFieldPolynomial_framed_eval_actual (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hcol : ∀τ∈H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2) (centeredFieldPolynomial (framedPolynomial d m H)) =
      ∑τ∈H.support, H τ • (freshDoubleCollision τ v-boundaryPairLeadingMatrix τ v) := by
  rw [centeredFieldPolynomial_framed_eval H hrow hcol]
  apply Finset.sum_congr rfl
  intro τ _
  rw [freshDoubleCollision_sub_leading_eq_fourth_add_second]
  rfl

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end
