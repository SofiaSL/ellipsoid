import proof.radial.conditional_matrix_tail
import proof.radial.matrix_stein_moment_bound
import graph.vertical.fresh.split_coefficient_measurable
import proof.vertical.long_double_decomposition
import proof.vertical.long_masked_creation_moment
import proof.common
import proof.vertical.long_single_defect_response
import graph.vertical.tail_variance
import proof.vertical.long_single_normal
import proof.vertical.long_single_image_probability
import proof.framed_family

/-!
# Long single created family mass

This module collects the following parts, each in its own section:

- `fresh_split_radial_tail`
- `long`: Joined single-hit estimate for the active vertical strategy
- `long_double_hit`
- `long_single_created_family`
- `long_single_created_family_mass`
-/

/-! ## `fresh_split_radial_tail` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open RadialRowDecoupling RadialGaussianStein ProperRecursion
variable {d m : ℕ}

theorem rebuildFrozenSample_eq_activeUnitSample (b : Fin m → Bool)
    (v : Fin m → Fin d → ℝ) :
    rebuildFrozenSample b (frozenRadialData b v)=activeUnitSample v b := by
  rw [rebuildFrozenSample_frozenRadialData]
  funext i
  simp only [activeUnitSample,unitDir,sqRadius_eq_dot]

noncomputable def frozenSplitCoefficient (H : FramedCombination) (b : Fin m → Bool)
    (z : (Fin m → Fin d → ℝ) × (Fin m → ℝ)) (r : Fin m) : Mat d :=
  splitFreshInverseRootCoefficient H (rebuildFrozenSample b z) b r

/-- Literal same-sample coefficients factor through the variables independent
of all active radii, including at zero sample rows and singular Gram matrices. -/
theorem splitFreshInverseRootCoefficient_eq_frozen (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) :
    splitFreshInverseRootCoefficient H v b r=
      frozenSplitCoefficient H b (frozenRadialData b v) r := by
  rw [frozenSplitCoefficient,rebuildFrozenSample_eq_activeUnitSample]
  exact splitFreshInverseRootCoefficient_eq_activeUnitSample H v b r

theorem measurable_frozenSplitCoefficient (H : FramedCombination)
    (b : Fin m → Bool) (r : Fin m) :
    Measurable (fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ)=>frozenSplitCoefficient H b z r) :=
  (measurable_splitFreshInverseRootCoefficient H b r).comp (measurable_rebuildFrozenSample b)

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `long_single_created_family` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph
namespace PatternExpansion
open BipartiteShape WrapTelescope ProperRecursion
variable {d m : ℕ}

theorem sum_coord_mem {n : ℕ} (i : Fin d)
    (F : Fin d → (Fin n ↪ Fin d) → ℝ) :
    (∑ c : Fin n ↪ Fin d, if i ∈ Set.range c then F i c else 0) =
      ∑ x : Fin n, ∑ c : Fin n ↪ Fin d, if c x = i then F (c x) c else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases hi : i ∈ Set.range c
  · obtain ⟨x₀, hx₀⟩ := hi
    rw [ite_eq_left ⟨x₀, hx₀⟩]
    have : ∀ x, (if c x = i then F (c x) c else 0) =
        if x = x₀ then F i c else 0 := by
      intro x
      by_cases hx : x = x₀
      · subst x; simp [hx₀]
      · have hc : c x ≠ i := fun h => hx (c.injective (h.trans hx₀.symm))
        simp [hx, hc]
    simp_rw [this]
    simp
  · rw [ite_eq_right hi]
    symm
    exact Finset.sum_eq_zero (fun x _ => ite_eq_right (fun h => hi ⟨x, h⟩))

theorem sum_circle_occupied {n : ℕ} (i j : Fin d) (L R : Fin n) (x : Fin d → ℝ)
    (W : (Fin n ↪ Fin d) → ℝ) :
    (∑ c : Fin n ↪ Fin d, if i ∈ Set.range c then
      x i * x j * x (c L) * x (c R) * W c else 0) =
      T3 i j L R x W + T4 i j L R x W := by
  rw [sum_coord_mem i (fun i' c => x i' * x j * x (c L) * x (c R) * W c)]
  have he : ∀ z : Fin n, (∑ c : Fin n ↪ Fin d, if c z = i then
      x (c z) * x j * x (c L) * x (c R) * W c else 0) =
      (∑ C : Fin (n + 1) ↪ Fin d, if C 0 = j then
        (if (Fin.Embedding.tail C) z = i then
          x ((Fin.Embedding.tail C) z) * x (C 0) * x ((Fin.Embedding.tail C) L) *
            x ((Fin.Embedding.tail C) R) * W (Fin.Embedding.tail C) else 0) else 0) +
      ∑ y : Fin n, ∑ c : Fin n ↪ Fin d, if c y = j then
        (if c z = i then x (c z) * x (c y) * x (c L) * x (c R) * W c else 0) else 0 :=
    fun z => sum_coord_split j (fun j' c => if c z = i then
      x (c z) * x j' * x (c L) * x (c R) * W c else 0)
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  congr 1
  · unfold T3
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun C _ => ?_))
    change (if C 0 = j then (if C z.succ = i then
      x (C z.succ) * x (C 0) * x (C L.succ) * x (C R.succ) * W (Fin.Embedding.tail C) else 0) else 0) = _
    split_ifs <;> simp_all
  · unfold T4
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ =>
      Finset.sum_congr rfl (fun c _ => ?_)))
    split_ifs <;> simp_all

open RemainingScaffold.VerticalLong

theorem freshSingleACollision_eq_patterns (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    freshSingleACollision τ v = SeedAlgebra.seedOffDiag
      ((∑ x : Fin τ.toShape.circles, patternMatrix τ.toShape (none, some x, none) v) +
       ∑ x : Fin τ.toShape.circles, ∑ y : Fin τ.toShape.circles,
         patternMatrix τ.toShape (none, some x, some y) v) := by
  ext i j
  by_cases hij : i = j
  · simp [freshSingleACollision, SeedAlgebra.seedOffDiag, hij]
  · simp only [freshSingleACollision, SeedAlgebra.seedOffDiag, ite_eq_right hij,
      Matrix.add_apply, Matrix.sum_apply]
    rw [patternMatrix_nsn, patternMatrix_nss, ← Finset.sum_add_distrib]
    simp_rw [← sum_circle_occupied]
    trans ∑ r : Fin m, ∑ s : Fin τ.squares ↪ Fin m, if r ∉ Set.range s then
      ∑ c : Fin τ.toShape.circles ↪ Fin d, if i ∈ Set.range c then
        v r i * v r j * v r (c τ.toShape.left) * v r (c τ.toShape.right) *
          τ.toShape.labelingWeight v s c else 0 else 0
    swap
    · exact (sum_cons_eq (fun (r : Fin m) (s : Fin τ.squares ↪ Fin m) =>
        ∑ c : Fin τ.toShape.circles ↪ Fin d, if i ∈ Set.range c then
          v r i * v r j * v r (c τ.toShape.left) * v r (c τ.toShape.right) *
            τ.toShape.labelingWeight v s c else 0)).symm
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
    by_cases hr : r ∉ Set.range s
    · rw [ite_eq_left hr]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hi : i ∈ Set.range c
      · erw [ite_eq_left ⟨hr, hi⟩, ite_eq_left hi]
        rfl
      · erw [ite_eq_right (fun h => hi h.2), ite_eq_right hi]
    · simp only [hr, false_and, ite_false, Finset.sum_const_zero]

/-- The Hermite expansion of one pattern, retaining its off-diagonal projection. -/
theorem patternMatrix_eq_terms (σ : BipartiteShape) (π : Pattern σ)
    (v : Fin m → Fin d → ℝ) :
    SeedAlgebra.seedOffDiag (patternMatrix σ π v) =
      ∑ b : Fin 4 → Bool, termCoeff σ d m π b • (termShape σ π b).matrix v := by
  by_cases h : (decorated σ π).shape.left = (decorated σ π).shape.right
  · rw [patternMatrix, seedOffDiag_dmatrix_of_left_eq _ _ _ h]
    symm
    refine Finset.sum_eq_zero (fun b _ => ?_)
    simp [termCoeff, h]
  · rw [patternMatrix, seedOffDiag_dmatrix_of_left_ne _ _ _ h, dmatrix_eq_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [matrix_eq_prune (σ := (decorated σ π).shape.setRow (decorated σ π).sq
      (linIndex 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b)) v,
      smul_smul]
    simp only [termCoeff, ite_eq_right h]
    rfl

abbrev SingleCreatedIndex (τ : FramedShape) :=
  Fin τ.toShape.circles × Option (Fin τ.toShape.circles) × (Fin 4 → Bool)

noncomputable def singleCreatedLeading (τ : FramedShape) : Finset (SingleCreatedIndex τ) :=
  { (τ.toShape.left, some τ.toShape.right, ![true, true, false, false]),
    (τ.toShape.right, some τ.toShape.left, ![true, true, false, false]) }

noncomputable def singleCreatedTerms (τ : FramedShape) : Finset (SingleCreatedIndex τ) :=
  Finset.univ \ singleCreatedLeading τ

noncomputable def singleCreatedTerm (τ : FramedShape) (p : SingleCreatedIndex τ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2 •
    (termShape τ.toShape (none, some p.1, p.2.1) p.2.2).matrix v

theorem freshSingleACollision_eq_terms (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    freshSingleACollision τ v = ∑ p : SingleCreatedIndex τ, singleCreatedTerm τ p v := by
  rw [freshSingleACollision_eq_patterns]
  have hmap : ∀ {ι : Type} [Fintype ι] (X : ι → Mat d),
      SeedAlgebra.seedOffDiag (∑ i, X i) = ∑ i, SeedAlgebra.seedOffDiag (X i) := by
    intro ι _ X
    ext i j
    simp only [SeedAlgebra.seedOffDiag, Matrix.sum_apply]
    split_ifs <;> simp
  have hadd : ∀ X Y : Mat d, SeedAlgebra.seedOffDiag (X + Y) =
      SeedAlgebra.seedOffDiag X + SeedAlgebra.seedOffDiag Y := by
    intro X Y
    ext i j
    simp only [SeedAlgebra.seedOffDiag, Matrix.add_apply]
    split_ifs <;> simp
  rw [hadd, hmap, hmap]
  simp_rw [hmap, patternMatrix_eq_terms]
  simp only [SingleCreatedIndex, Fintype.sum_prod_type, Fintype.sum_option, singleCreatedTerm]
  rw [Finset.sum_add_distrib]

open MPInsertion.GaussianIBP

theorem sum_singleCreatedLeading (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    ∑ p ∈ singleCreatedLeading τ, singleCreatedTerm τ p v =
      boundaryPairLeadingMatrix τ v := by
  have hLR := FramedShape.boundary_distinct τ
  have hne : (τ.toShape.left, some τ.toShape.right, ![true, true, false, false]) ∉
      ({ (τ.toShape.right, some τ.toShape.left, ![true, true, false, false]) } :
        Finset (SingleCreatedIndex τ)) := by
    rw [Finset.mem_singleton]
    intro h
    exact hLR (congrArg Prod.fst h)
  rw [singleCreatedLeading, Finset.sum_insert hne, Finset.sum_singleton]
  change termCoeff τ.toShape d m (none, some τ.toShape.left, some τ.toShape.right)
      ![true, true, false, false] • _ +
    termCoeff τ.toShape d m (none, some τ.toShape.right, some τ.toShape.left)
      ![true, true, false, false] • _ = _
  rw [termCoeff_smul_boundaryPair _ hLR, termCoeff_smul_boundaryPair_swap _ hLR]
  exact (smul_add _ _ _).symm

open RemainingScaffold.VerticalLong.SingleHitDefect SingleHitMoments

theorem singleCreatedPolynomial_source_eq_terms (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2)
      (singleCreatedPolynomial (τ.toShape.matrixPolynomial d m)) =
        ∑ p ∈ singleCreatedTerms τ, singleCreatedTerm τ p v := by
  have he : evalPolyMatrix (fun rc => v rc.1 rc.2)
      (singleCreatedPolynomial (τ.toShape.matrixPolynomial d m)) =
        freshSingleACollision τ v - boundaryPairLeadingMatrix τ v := by
    ext i j
    exact singleCreatedPolynomial_source_eval τ hrow hcol v i j
  rw [he, freshSingleACollision_eq_terms,
    ← Finset.sum_sdiff (Finset.subset_univ (singleCreatedLeading τ)), sum_singleCreatedLeading]
  change _ = ∑ p ∈ Finset.univ \ singleCreatedLeading τ, _
  abel

/-- Both orientations of the actual created operator use the same canceled family. -/
theorem jointCreatedOperator_source_eq_terms (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2)
      (jointCreatedOperator (τ.toShape.matrixPolynomial d m)) =
        ∑ p ∈ singleCreatedTerms τ, (singleCreatedTerm τ p v + (singleCreatedTerm τ p v)ᵀ) := by
  have hsingle := singleCreatedPolynomial_source_eq_terms τ hrow hcol v
  have hjoint : evalPolyMatrix (fun rc => v rc.1 rc.2)
      (jointCreatedOperator (τ.toShape.matrixPolynomial d m)) =
      evalPolyMatrix (fun rc => v rc.1 rc.2) (singleCreatedPolynomial (τ.toShape.matrixPolynomial d m)) +
        (evalPolyMatrix (fun rc => v rc.1 rc.2) (singleCreatedPolynomial (τ.toShape.matrixPolynomial d m)))ᵀ := by
    ext i j
    change MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (oneCreatedFull i j (τ.toShape.matrixPolynomial d m) + oneCreatedFull j i (τ.toShape.matrixPolynomial d m)) = _
    rw [map_add, ← singleCreatedPolynomial_eq_full, ← singleCreatedPolynomial_eq_full]
    rfl
  rw [hjoint, hsingle, Finset.sum_add_distrib, Matrix.transpose_sum]

/-- The literal stem source, including its sign, is expanded with no leading boundary terms. -/
theorem principalCreatedSource_eq_terms (H : FramedCombination)
    (hrow : ∀ τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀ τ ∈ H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    principalCreatedSource H v j =
      -(∑ τ ∈ H.support, H τ • ∑ p ∈ singleCreatedTerms (FramedShape.stem j τ),
        (singleCreatedTerm (FramedShape.stem j τ) p v +
          (singleCreatedTerm (FramedShape.stem j τ) p v)ᵀ)) := by
  simp only [principalCreatedSource, stemSourcePolynomial, map_neg, map_sum, map_smul]
  congr 1
  refine Finset.sum_congr rfl (fun τ hτ => ?_)
  rw [jointCreatedOperator_source_eq_terms _ (FramedShape.stem_degreeFourRows j (hrow τ hτ))
    (FramedShape.stem_regularColumns j (hcol τ hτ))]

/-- Canonical framed representative of a created term. -/
noncomputable def singleCreatedFramed (τ : FramedShape) (p : SingleCreatedIndex τ) : FramedShape :=
  (termShape τ.toShape (none, some p.1, p.2.1) p.2.2).toFramed

/-- Symmetrization introduces just the explicit factor two in the family coefficient. -/
theorem singleCreatedTerm_add_transpose (τ : FramedShape) (p : SingleCreatedIndex τ)
    (v : Fin m → Fin d → ℝ) :
    singleCreatedTerm τ p v + (singleCreatedTerm τ p v)ᵀ =
      (2 * termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2) •
        framedWrap v (singleCreatedFramed τ p) 0 := by
  by_cases hc : termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2 = 0
  · unfold singleCreatedTerm
    rw [hc, zero_smul, Matrix.transpose_zero, add_zero, mul_zero, zero_smul]
  · obtain ⟨_, hnd⟩ := termValid_and_left_ne_right_of_termCoeff_ne_zero
      τ.toShape (none, some p.1, p.2.1) p.2.2 hc
    have hiso := ((termShape τ.toShape (none, some p.1, p.2.1) p.2.2).toFramedIso
      (termShape_left_ne_right τ.toShape (none, some p.1, p.2.1) p.2.2 hnd)).matrix_eq v
    simp only [singleCreatedTerm, singleCreatedFramed, framedWrap, hiso, Matrix.transpose_smul]
    module

/-- A direct finite framed-family representation of the actual principal source. -/
theorem principalCreatedSource_eq_framedFamily (H : FramedCombination)
    (hrow : ∀ τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀ τ ∈ H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    principalCreatedSource H v j =
      ∑ τ ∈ H.support, ∑ p ∈ singleCreatedTerms (FramedShape.stem j τ),
        (-2 * H τ * termCoeff (FramedShape.stem j τ).toShape d m (none, some p.1, p.2.1) p.2.2) •
          framedWrap v (singleCreatedFramed (FramedShape.stem j τ) p) 0 := by
  rw [principalCreatedSource_eq_terms H hrow hcol]
  simp_rw [singleCreatedTerm_add_transpose, Finset.smul_sum, smul_smul,
    ← Finset.sum_neg_distrib, ← neg_smul]
  apply Finset.sum_congr rfl
  intro τ hτ
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  ring

end PatternExpansion
end EllipsoidFitting.Graph

end

/-! ## `long_single_created_family_mass` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.PatternExpansion
open BipartiteShape GeometricWord
variable {d m : ℕ}

/-- Removing the literal zero-creation terms leaves only nonleading fresh-row patterns. -/
theorem singleCreated_not_leading (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (p : SingleCreatedIndex τ) (hp : p ∈ singleCreatedTerms τ)
    (hv : TermValid τ.toShape (none, some p.1, p.2.1) p.2.2) :
    ¬ IsLeading τ.toShape (none, some p.1, p.2.1) p.2.2 := by
  rcases p with ⟨x, _ | y, b⟩
  · rintro (h | ⟨_, _, h, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _, _⟩)
    · cases h
    · exact h rfl
    · exact h rfl
    · exact h rfl
  · have hp' : (x, some y, b) ∉ singleCreatedLeading τ :=
      (Finset.mem_sdiff.mp hp).2
    intro hlead
    have hrs : removedSquares τ.toShape (none, some x, some y) b = 1 := by
      rcases hlead with h | ⟨_, _, _, h⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _, _⟩
      · cases h
      · exact h
      · exact (h rfl).elim
      · exact (h rfl).elim
    have hrow := (removedSquares_eq_one_iff τ.toShape hσ _ b).mp hrs
    obtain ⟨hxy, hb⟩ := (termRow_eq_zero_iff_boundaryPair τ x y b hv).mp hrow
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · subst b
      exact hp' (Finset.mem_insert_self _ _)
    · subst b
      exact hp' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

end EllipsoidFitting.Graph.PatternExpansion

end
