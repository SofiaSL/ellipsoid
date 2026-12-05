import proof.polynomial.vertical.feedback
import proof.seed.identity_lift
import proof.polynomial.vertical.diagonal_response
import graph.polynomial.vertical.created_fourth
import graph.horizontal.mp_whole_terminal_bound
import graph.vertical.initial.trace.moment
import graph.polynomial.horizontal.profile_asymptotics
import proof.vertical.long_single_initial_derivative_insertion_adapter
import proof.family_events

/-!
# Initial hilbert

This module collects the following parts, each in its own section:

- `initial_probability`: The signed initial collision of the full retained horizontal source
- `initial_hilbert`: Frobenius energy of the signed initial collision from the four-copy trace
-/

/-! ## `initial_probability` -/

section

/-! # The signed initial collision of the full retained horizontal source -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  InitialWrapHermite RemainingScaffold.RadialCoefficientTransfer

/-- Fourth-moment triangle bound for a finite signed matrix sum. No
independence between summands is needed. -/
theorem integral_weighted_matrix_fourth_le {d m : ℕ} {ι : Type*} (s : Finset ι)
    (b : ι → ℝ) (C : ι → (Fin m → Fin d → ℝ) → Mat d) {U A : ℝ} (hA : 0≤ A)
    (hL : (∑j∈s,|b j|)≤ U) (hI : ∀j∈s,Integrable (fun v => ‖C j v‖^4) (gaussianSample d m))
    (hh : ∀j∈s,(∫v, ‖C j v‖^4 ∂gaussianSample d m)≤ A) :
    (∫v, ‖∑j∈s,b j • C j v‖^4 ∂gaussianSample d m)≤ U^4*A := by
  let μ := gaussianSample d m
  let L := ∑ j∈s, |b j|
  have hL0 : 0≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    ((integrable_finsetSum s (fun j hj => (hI j hj).const_mul |b j|)).const_mul (L^3))
    (Filter.Eventually.of_forall (fun v => ?_))).trans
  · rw [integral_const_mul,integral_finsetSum _ (fun j hj => (hI j hj).const_mul _)]
    simp_rw [integral_const_mul]
    have hr : (∑ j∈s,|b j| * ∫v, ‖C j v‖^4 ∂μ) ≤ L*A := by
      rw [show L*A=∑j∈s,|b j| *A from Finset.sum_mul ..]
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (hh j hj) (abs_nonneg _)
    calc
      _ ≤ L^3*(L*A) := mul_le_mul_of_nonneg_left hr (pow_nonneg hL0 _)
      _ = L^4*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0 hL 4) hA
  · exact norm_weighted_sum_pow_le s b (fun j => C j v) 4 (by decide)

private theorem initial_linear {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    ∃ F : FramedCombination →ₗ[ℝ] Mat d, ∀ H, horizontalPositiveInitialCollision H v = F H :=
  ⟨Finsupp.linearCombination ℝ (fun τ => positiveInitialSum τ v),fun _ => rfl⟩

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `initial_hilbert` -/

section

/-! # Frobenius energy of the signed initial collision from the four-copy trace -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite HorizontalPins Quantitative ProperRecursion HorizontalMPEvolution OriginalEstimatesProof
variable {d m j S N : ℕ} {f : DerivationTree →₀ ℝ}

theorem integral_chain_trace_le_raw (hf : ∀t∈f.support,Cactus.Proper t) (hj : 2≤ j) :
    (∫v : Fin m→ Fin d→ℝ,(horizontalPositiveInitialCollision (properHorizontalChain f j) v^4).trace ∂gaussianSample d m) ≤
      ∑k : Fin 4→ Fin 5,∑x : Raw f j d m,rawTerm k x := by
  let H := properHorizontalChain f j
  rw [integral_horizontalPositiveInitialCollision_trace_pow_eq_count _ (properHorizontalChain_mem_horizontalSpace f j hf hj) (by decide)]
  apply le_trans (b:=∑ word : Fin 4 → H.support,(∏ b,|H (word b).val|)*initialTraceMass (fun b => (word b).val) (fun _ => false) d m)
    (Finset.sum_le_sum (fun word _ => mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (Finset.abs_prod _ _)) (initialTraceMass_nonneg _ _ _ _)))
  apply (chain_pushforward (fun τ => initialTraceMass τ (fun _ => false) d m) (fun τ => initialTraceMass_nonneg _ _ _ _)).trans
  exact (word_price_sum (f:=f) (j:=j) (d:=d) (m:=m)).le

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end
