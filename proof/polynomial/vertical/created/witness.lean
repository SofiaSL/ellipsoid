import proof.polynomial.vertical.created.trace
import graph.polynomial.vertical.initial_expansion
import graph.polynomial.vertical.wrap_hessian
import proof.polynomial.vertical.initial_hilbert
import graph.polynomial.vertical.created_fourth
import proof.vertical.long_single_image_probability
import proof.vertical.long_single_ward

/-!
# Witness

This module collects the following parts, each in its own section:

- `words`: Fourth moment of the signed created field on horizontal words
- `witness`: The signed single-coordinate source before projection
-/

/-! ## `words` -/

section

/-! # Fourth moment of the signed created field on horizontal words -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open Quantitative ProperRecursion InitialWrapHermite HorizontalChainMoments
  OriginalEstimatesProof MPInsertion.GaussianIBP RemainingScaffold.VerticalLong.SingleHitDefect

variable {d m j : ℕ} {f : DerivationTree →₀ ℝ}

noncomputable def freshCreatedLinear (v : Fin m → Fin d → ℝ) : FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun τ => freshCreatedEntry τ v)

theorem freshCreatedLinear_eq_eval (v : Fin m → Fin d → ℝ) (H : FramedCombination)
    (hr : ∀τ∈H.support,τ.DegreeFourRows) (hc : ∀τ∈H.support,τ.RegularColumns) :
    freshCreatedLinear v H = evalPolyMatrix (fun rc => v rc.1 rc.2) (jointCreatedOperator (framedPolynomial d m H)) := by
  simp only [framedPolynomial,freshCreatedLinear,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  exact Finset.sum_congr rfl fun τ hτ => congrArg (H τ • ·) (freshCreatedEntry_eq_eval τ (hr τ hτ) (hc τ hτ) v)

private theorem framedWord_rows (w : Fin j → f.support) : (framedWord w).DegreeFourRows := by
  apply FramedShape.chain_degreeFourRows
  intro X hX
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hX
  exact Cactus.encode_degreeFourRows _

private theorem price_sum (f : DerivationTree →₀ ℝ) (j d m : ℕ) :
    (∑ w : Fin 4 → Fin j → f.support,(∏ b,coeff (w b))*freshTracePrice (fun b => framedWord (w b)) d m) =
      ∑ k : Fin 4 → Fin 5, if ∀b,k b≠0 then ∑x : Raw f j d m,rawTerm k x else 0 := by
  classical
  unfold freshTracePrice
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : ∀b,k b≠0
  · simp only [ite_eq_left hk,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [rawTerm]
    split <;> simp [mul_assoc,Finset.mul_sum]
  · simp [hk]

/-- Signed coefficients are combined only after the original marked
trace was expanded at each copy. This bound also applies to a
single encoded tree, as occurs at positive vertical depth. -/
theorem fresh_chain_le_raw (f : DerivationTree →₀ ℝ) (j d m : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, ‖freshCreatedLinear v (properHorizontalChain f j)‖^4 ∂gaussianSample d m) ≤
      2^4*(∑ k : Fin 4 → Fin 5, if ∀b,k b≠0 then ∑x : Raw f j d m,rawTerm k x else 0) := by
  let w := fun a : Fin j → f.support => ∏i,f (a i).val
  let Y := fun (a : Fin j → f.support) (v : Fin m → Fin d → ℝ) => freshCreatedEntry (framedWord a) v
  let X := fun v : Fin m → Fin d → ℝ => ∑ a,w a • Y a v
  have hX (v : Fin m → Fin d → ℝ) : freshCreatedLinear v (properHorizontalChain f j)=X v := by
    simp only [X,w,Y,properHorizontalChain,map_sum,freshCreatedLinear,Finsupp.linearCombination_single,framedWord]
  have hsym (v) : (X v).IsSymm := by
    change (X v)ᵀ=X v
    simp only [X,Y,Matrix.transpose_sum,Matrix.transpose_smul,(freshCreatedEntry_isSymm _ _).eq]
  have hpoly (i k : Fin d) : IsPolyFn (fun v => X v i k) := by
    simp only [X,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun a _ => (freshCreatedEntry_poly (framedWord a) i k).smul _)
  simp_rw [hX]
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    ((IsPolyFn.trace_pow hpoly 4).integrable)
    (Filter.Eventually.of_forall fun v => norm_even_le_symmetric_trace (hsym v) (by decide : 0<2))).trans
  change (∫v,( (∑a,w a • Y a v)^4).trace ∂gaussianSample d m)≤_
  rw [integral_finite_sum_trace_pow_eq_words w Y (fun a => freshCreatedEntry_poly (framedWord a)) 4,
    ←price_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have h := fresh_trace_bounds (d:=d) (m:=m) (fun i => framedWord (a i)) (fun i => framedWord_rows (a i))
  have hab : ∏i,w (a i) ≤ ∏i,coeff (a i) := by
    apply (le_abs_self _).trans_eq
    simp only [Finset.abs_prod,w,coeff]
  apply (mul_le_mul hab h.2 h.1 (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)).trans_eq
  ring

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `witness` -/

section

/-! # The signed single-coordinate source before projection

Both the horizontal arities and the vertical depths are summed at their
actual cutoffs. The same source is used in the Gram projection.
-/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution VerticalTailVariance
  InitialRootedWick.SourcePins HorizontalSpaceSupport VerticalLongNormalOccupied MPInsertion.GaussianIBP
  RemainingScaffold.VerticalLong.SingleHitDefect FreshBoundaryCovariance RemainingScaffold.RadialCoefficientTransfer

local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def signedCreatedField {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) (L : ℕ) : Mat d :=
  evalPolyMatrix (fun rc=>v rc.1 rc.2) (jointCreatedOperator (-finiteSignedActualStemPolynomial H L))

theorem signedCreated_symm {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) (L : ℕ) :
    (signedCreatedField H v L).IsSymm := by
  change (signedCreatedField H v L)ᵀ=signedCreatedField H v L
  simp only [signedCreatedField,←sum_principalCreatedSource_eq_jointCreated_finite_signed_stem,
    Matrix.transpose_sum,Matrix.transpose_smul,(principalCreatedSource_isSymm _ _ _).eq]

end EllipsoidFitting.Quantitative.polynomialWitness

end
