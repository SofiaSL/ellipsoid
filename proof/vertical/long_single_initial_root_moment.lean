import proof.vertical.long_masked_creation_moment
import graph.offdiag.schur.original.root_receiver_alphabet
import graph.vertical.mp_collision_recurrence
import graph.vertical.finite.forcing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import graph.vertical.fresh.boundary_unrestricted_response
import graph.vertical.tail_variance
import graph.vertical.actual.fresh_primitive
import graph.vertical.root.single
import graph.vertical.initial.derivative.source_moment
import graph.vertical.root.initial_fresh_laplacian
import graph.vertical.normal.vector_moment_tools

/-!
# Long single initial root moment

This module collects the following parts, each in its own section:

- `long_single_initial_fresh_quadratic`
- `long_single_initial_fresh_quadratic_probability`
- `long_single_initial_image`
- `long_single_initial_prefix_metadata`
- `long_single_initial_root_coordinates`
- `long_single_initial_root_moment`
-/

/-! ## `long_single_initial_fresh_quadratic` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof WrapProductBridge
  VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening
variable {d n k : ℕ}

noncomputable def freshEmbeddingEquiv (r : Fin (n+1)) :
    (Fin k ↪ Fin n) ≃ {s : Fin k ↪ Fin (n+1) // r∉Set.range s} where
  toFun s := ⟨s.trans r.succAboveEmb, by
    rintro ⟨j,hj⟩
    exact r.succAbove_ne (s j) hj⟩
  invFun s := ⟨fun j => (finSuccAboveEquiv r).symm
    ⟨s.val j,by intro hh;exact s.property ⟨j,hh⟩⟩, by
      intro i j hij
      have hh := congrArg (fun t => ((finSuccAboveEquiv r) t).val) hij
      apply s.val.injective
      simpa only [Equiv.apply_symm_apply] using hh⟩
  left_inv s := by
    apply Function.Embedding.ext
    intro j
    change (finSuccAboveEquiv r).symm ((finSuccAboveEquiv r) (s j))=s j
    exact (finSuccAboveEquiv r).symm_apply_apply (s j)
  right_inv s := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    exact congrArg Subtype.val ((finSuccAboveEquiv r).apply_symm_apply _)

theorem quadratic_graph_labeling_sum (τ : BipartiteShape)
    (v : Fin n → Fin d → ℝ) (z : Fin d → ℝ) :
    z ⬝ᵥ (τ.matrix v *ᵥ z)=
      ∑s : Fin τ.squares ↪ Fin n,∑c : Fin τ.circles ↪ Fin d,
        z (c τ.left)*z (c τ.right)*τ.labelingWeight v s c := by
  rw [graph_matrix_eq_sum_units]
  simp only [Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,dotProduct_smul,
    Fintype.sum_prod_type,Matrix.single_mulVec_eq,one_mul,dotProduct_single_one,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The actual fresh source coefficient is exactly a quadratic form whose
matrix is evaluated on the sample with that row deleted. -/
theorem rootPairFreshSampleWeight_eq_deleted_quadratic (τ : FramedShape)
    (v : Fin (n+1) → Fin d → ℝ) (r : Fin (n+1)) :
    rootPairFreshSampleWeight τ v r=
      freshQuadratic (fun w : Fin n → Fin d → ℝ=>τ.toShape.matrix w) r v := by
  rw [rootPairFreshSampleWeight_eq_sourceFresh]
  unfold sourceFreshSampleWeight freshQuadratic
  rw [quadratic_graph_labeling_sum]
  calc
    _ = ∑s : {s : Fin τ.squares ↪ Fin (n+1) // r∉Set.range s},
        ∑c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v r s.val c := by
      calc
        _ = ∑s∈Finset.univ.filter (fun s : Fin τ.squares ↪ Fin (n+1) => r∉Set.range s),
            ∑c : Fin (τ.interior+2) ↪ Fin d,sourceColumnScalar τ v r s c := by
          rw [Finset.sum_filter]
        _ = _ := Finset.sum_subtype _ (by intro s;simp) _
    _ = _ := by
      symm
      apply Fintype.sum_equiv (freshEmbeddingEquiv (k:=τ.squares) r)
      intro s
      apply Finset.sum_congr rfl
      intro c _
      rfl

/-- The same identity for the original signed source combination. -/
theorem signedRootPairFresh_eq_deleted_quadratic (H : FramedCombination)
    (v : Fin (n+1) → Fin d → ℝ) (r : Fin (n+1)) :
    (∑τ∈H.support,H τ*rootPairFreshSampleWeight τ v r)=
      freshQuadratic (fun w : Fin n → Fin d → ℝ=>evaluateFramed w H) r v := by
  simp_rw [rootPairFreshSampleWeight_eq_deleted_quadratic]
  simp only [freshQuadratic,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,
    Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem evaluateFramed_measurable (H : FramedCombination) :
    Measurable (fun v : Fin n → Fin d → ℝ=>evaluateFramed v H) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact (evaluateFramed_isPolyFn H i j).continuous.measurable

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `long_single_initial_fresh_quadratic_probability` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  VerticalMPCollision VerticalLongFiniteCoefficients FreshBoundaryCovariance
  VerticalLongNormalOccupied VerticalRootPairWick MPInverse
variable {d n Dv T : ℕ}

/-- The signed actual fresh source coefficient, before any inverse receiver. -/
noncomputable def actualFreshCoefficient (H : FramedCombination)
    {m : ℕ} (v : Fin m → Fin d → ℝ) (r : Fin m) : ℝ :=
  ∑τ∈H.support,H τ*rootPairFreshSampleWeight τ v r

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `long_single_initial_image` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof CompressedLiftGram MPInsertion.GaussianIBP
  GaussianPolynomialEnergy HorizontalMPEvolution WrapTelescope
variable {d m : ℕ}

private theorem offdiagLift_pi_single (v : Fin m → Fin d → ℝ) (r : Fin m) (c : ℝ) :
    offdiagLift v (Pi.single r c) = c • offdiagFeature v r := by
  rw [offdiagLift_eq_sum]
  simp [Pi.single_apply]

/-- Literal sample coordinates of the initial newest-root single collision.
The two marked fresh columns remain inside their original finite sum. -/
noncomputable def rootSingleInitialCoordinates (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  ∑S : Fin (τ.squares+1) ↪ Fin m, ∑C : Fin (τ.interior+4) ↪ Fin d,
    Pi.single (S 0) (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (rootSingleMarkPolynomial τ S C))

theorem rootSingleBoundaryCollision_eq_offdiagLift (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    rootSingleBoundaryCollision τ v = offdiagLift v (rootSingleInitialCoordinates τ v) := by
  rw [rootSingleInitialCoordinates,map_sum]
  simp only [map_sum,offdiagLift_pi_single]
  apply Matrix.ext
  intro i j
  rw [←rootSingleInitialPolynomial_eval]
  by_cases hij : i=j
  · subst j
    simp only [rootSingleInitialPolynomial,ite_true,map_zero,Matrix.sum_apply,Matrix.smul_apply,
      offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,ite_true,smul_eq_mul,
      mul_zero,Finset.sum_const_zero]
  · simp only [rootSingleInitialPolynomial,map_sum,map_mul,MvPolynomial.eval_X,
      Matrix.sum_apply,Matrix.smul_apply,offdiagFeature,offdiagProjection_apply,
      SeedAlgebra.seedOffDiag,ite_eq_right hij,vecMulVec_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro C _
    ring

noncomputable def rootSingleCombinedInitialCoordinates (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  ∑τ∈H.support,H τ • rootSingleInitialCoordinates τ v

theorem rootSingleCombinedInitial_eq_offdiagLift (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    rootSingleCombinedInitial H v = offdiagLift v (rootSingleCombinedInitialCoordinates H v) := by
  simp only [rootSingleCombinedInitial,rootSingleCombinedInitialCoordinates,map_sum,map_smul,
    rootSingleBoundaryCollision_eq_offdiagLift]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `long_single_initial_root_coordinates` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  MPInsertion.GaussianIBP GaussianPolynomialEnergy
variable {d m : ℕ}

/-- The actual old source with its fresh row and its two original boundary
coordinates, before the two new H₂ marks are attached. -/
noncomputable def rootInitialOldBase (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares+1) ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) : ℝ :=
  MvPolynomial.eval (fun rc => v rc.1 rc.2) (rootInitialOldBasePolynomial τ S c)

/-- Exact summation of the two distinct new marks in the literal root
initial. The finite excluded-column factor is retained, including empty
label pools; no dimensional approximation is made. -/
theorem sum_rootSingleMarkPolynomial_eval_eq_fresh_hermite
    (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (S : Fin (τ.squares+1) ↪ Fin m) :
    (∑C : Fin (τ.interior+4) ↪ Fin d,
      MvPolynomial.eval (fun rc => v rc.1 rc.2) (rootSingleMarkPolynomial τ S C))=
      (2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
        ∑c : Fin (τ.interior+2) ↪ Fin d,
          (∑a : ↥(Set.range c)ᶜ,(sampleHermite d 2).eval (v (S 0) a.val))*
            rootInitialOldBase τ v S c := by
  let F : (Fin (τ.interior+2) ↪ Fin d) → Fin d → ℝ := fun c a =>
    (sampleHermite d 2).eval (v (S 0) a)*rootInitialOldBase τ v S c
  have he (C : Fin (τ.interior+4) ↪ Fin d) :
      MvPolynomial.eval (fun rc => v rc.1 rc.2) (rootSingleMarkPolynomial τ S C)=
        (d : ℝ)⁻¹*(F (Fin.Embedding.tail (Fin.Embedding.tail C)) (C 0)+
          F (Fin.Embedding.tail (Fin.Embedding.tail C)) (C 1)) := by
    have hb := congrArg (MvPolynomial.eval (fun rc => v rc.1 rc.2))
      (rootSingleBasePolynomial_eq_old_base τ S C)
    change MvPolynomial.eval (fun rc => v rc.1 rc.2) (rootSingleBasePolynomial τ S C)=
      rootInitialOldBase τ v S (Fin.Embedding.tail (Fin.Embedding.tail C)) at hb
    simp only [rootSingleBasePolynomial,map_mul,MvPolynomial.eval_X,sourceLabelPolynomial_eval] at hb
    rw [rootSingleMarkPolynomial_eval]
    dsimp only [F]
    rw [←hb]
    ring_nf
    ac_rfl
  simp_rw [he]
  rw [←Finset.mul_sum]
  have hs := sum_root_two_fresh_marks (τ.interior+2) d F
  have hs' : (∑C : Fin (τ.interior+4) ↪ Fin d,
      (F (Fin.Embedding.tail (Fin.Embedding.tail C)) (C 0)+
        F (Fin.Embedding.tail (Fin.Embedding.tail C)) (C 1)))=
      2*((d-(τ.interior+2)-1 : ℕ) : ℝ)*
        ∑c : Fin (τ.interior+2) ↪ Fin d,∑a : ↥(Set.range c)ᶜ,F c a.val := by
    simpa only [Nat.add_assoc,show 2+2=4 by omega] using hs
  rw [hs']
  simp only [F,←Finset.sum_mul]
  ring

/-- Sample coordinates of the actual root initial after the two new
marks are summed out. Only unused columns are centered here. -/
noncomputable def rootInitialFreshHermiteCoordinates (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ := fun r =>
  ∑S : Fin (τ.squares+1) ↪ Fin m, if S 0=r then
    (2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
      ∑c : Fin (τ.interior+2) ↪ Fin d,
        (∑a : ↥(Set.range c)ᶜ,(sampleHermite d 2).eval (v (S 0) a.val))*
          rootInitialOldBase τ v S c
    else 0

theorem rootSingleInitialCoordinates_eq_fresh_hermite
    (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    rootSingleInitialCoordinates τ v=rootInitialFreshHermiteCoordinates τ v := by
  funext r
  simp only [rootSingleInitialCoordinates,rootInitialFreshHermiteCoordinates,Finset.sum_apply,
    Pi.single_apply]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hr : S 0=r
  · simp only [ite_eq_left hr,ite_eq_left hr.symm]
    exact sum_rootSingleMarkPolynomial_eval_eq_fresh_hermite τ v S
  · simp only [ite_eq_right hr,ite_eq_right (Ne.symm hr),Finset.sum_const_zero]

/-- The unused-column Hermite sum is the full row fluctuation minus the
literal old-column contribution. Injectivity counts each old column once. -/
theorem sum_unused_hermite_eq_full_sub_used {n : ℕ}
    (c : Fin n ↪ Fin d) (x : Fin d → ℝ) :
    (∑a : ↥(Set.range c)ᶜ,(sampleHermite d 2).eval (x a.val))=
      (∑a : Fin d,(sampleHermite d 2).eval (x a))-
        ∑a : Fin n,(sampleHermite d 2).eval (x (c a)) := by
  let : Fintype (Set.range c) := Subtype.fintype (fun a => a ∈ Set.range c)
  let f : Fin d → ℝ := fun a => (sampleHermite d 2).eval (x a)
  have hu : (∑a : Fin n,f (c a))=∑a : Set.range c,f a.val := by
    apply Fintype.sum_equiv (Equiv.ofInjective c c.injective)
    intro a
    rfl
  have hs := Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ Set.range c) f
  change (∑a : Set.range c,f a.val)+(∑a : ↥(Set.range c)ᶜ,f a.val)=∑a : Fin d,f a at hs
  change (∑a : ↥(Set.range c)ᶜ,f a.val)=(∑a : Fin d,f a)-∑a : Fin n,f (c a)
  rw [hu]
  linarith only [hs]

theorem sum_full_hermite_eq_row_fluctuation (hd : d ≠ 0) (x : Fin d → ℝ) :
    (∑a : Fin d,(sampleHermite d 2).eval (x a))=(∑a : Fin d,(x a)^2)-1 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp only [sampleHermite_two,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_C,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,one_div,mul_inv_cancel₀ hdR]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
