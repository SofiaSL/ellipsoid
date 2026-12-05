import proof.ridge.gaussian
import proof.bounded_product_integration
import graph.vertical.fresh.boundary_unrestricted_response
import graph.offdiag.lift
import graph.vertical.full.fresh
import graph.vertical.other.collision
import graph.vertical.row.creation_hilbert_moment
import graph.vertical.finite.forcing

/-!
# Long masked creation moment

This module collects the following parts, each in its own section:

- `fresh_quadratic_gate`
- `fresh_quadratic_max`
- `long_core`: Literal core interface for the vertical long-cap scaffold
- `long_creation_moment`
- `long_double_metadata`
- `long_masked_creation_moment`
-/

/-! ## `fresh_quadratic_gate` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator


namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open GaussianRidgeMoments ProductVariance CompressedLiftGram
variable {d n : ℕ}

/-- Delete the specified sample row, with its literal order-preserving labels. -/
def deleteRow (r : Fin (n+1)) (v : Fin (n+1) → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun j => v (r.succAbove j)

/-- The quadratic coefficient uses a source built only from the other rows. -/
noncomputable def freshQuadratic
    (K : (Fin n → Fin d → ℝ) → Mat d) (r : Fin (n+1))
    (v : Fin (n+1) → Fin d → ℝ) : ℝ :=
  v r ⬝ᵥ (K (deleteRow r v) *ᵥ v r)

@[simp] theorem deleteRow_insertNth (r : Fin (n+1)) (z : Fin d → ℝ)
    (v : Fin n → Fin d → ℝ) : deleteRow r (r.insertNth z v)=v := by
  ext j a
  simp [deleteRow]

@[simp] theorem freshQuadratic_insertNth
    (K : (Fin n → Fin d → ℝ) → Mat d) (r : Fin (n+1))
    (z : Fin d → ℝ) (v : Fin n → Fin d → ℝ) :
    freshQuadratic K r (r.insertNth z v)=z ⬝ᵥ (K v *ᵥ z) := by
  simp [freshQuadratic]

theorem measurable_deleteRow (r : Fin (n+1)) : Measurable (deleteRow (d:=d) r) := by
  apply measurable_pi_iff.mpr
  intro j
  exact measurable_pi_apply _

theorem measurable_freshQuadratic
    (K : (Fin n → Fin d → ℝ) → Mat d) (hK : Measurable K) (r : Fin (n+1)) :
    Measurable (freshQuadratic K r) := by
  unfold freshQuadratic
  have hdel := hK.comp (measurable_deleteRow (d:=d) r)
  simp only [dotProduct, Matrix.mulVec]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.fun_mul (by fun_prop)
  apply Finset.measurable_sum
  intro j _
  exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hdel)).fun_mul (by fun_prop))

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `long_masked_creation_moment` -/

section

open Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GaussianCreationMoment
open GaussianMehler GaussianPolynomialEnergy
variable {d m : ℕ} {B : Type} [Fintype B]

/-- The next creation coordinate is prescribed by the output label, and
the literal row is kept for subsequent same-row contractions. -/
noncomputable def rowSelectedCreationField
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m) (sel : B → Fin d) :
    (Fin m × Fin d) → (Fin m × B) → SamplePoly d m :=
  fun p rb => if p=(rb.1,sel rb.2) then divergencePolynomial d H rb else 0

/-- The final creation coordinate is prescribed by the output; its global
divergence sums the fresh row without a sample-count Cauchy loss. -/
noncomputable def globalSelectedCreationField
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m) (sel : B → Fin d) :
    (Fin m × Fin d) → B → SamplePoly d m :=
  fun p b => if p.2=sel b then divergencePolynomial d H (p.1,b) else 0

theorem rowSelectedCreationField_energy
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m) (sel : B → Fin d) :
    fieldEnergyPolynomial (rowSelectedCreationField H sel)=divergenceEnergyPolynomial d H := by
  simp only [fieldEnergyPolynomial,rowSelectedCreationField,ite_pow,zero_pow (by decide : 2≠0),
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,divergenceEnergyPolynomial]

theorem globalSelectedCreationField_energy
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m) (sel : B → Fin d) :
    fieldEnergyPolynomial (globalSelectedCreationField H sel)=divergenceEnergyPolynomial d H := by
  simp only [fieldEnergyPolynomial,globalSelectedCreationField,Fintype.sum_prod_type,
    ite_pow,zero_pow (by decide : 2≠0),Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    divergenceEnergyPolynomial]
  rw [Finset.sum_comm]

omit [Fintype B] in
theorem rowSelectedCreationField_mem_chaos (D : ℕ)
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m)
    (hH : ∀p b, H p b∈chaosSubmodule d D) (sel : B → Fin d)
    (p : Fin m × Fin d) (rb : Fin m × B) :
    rowSelectedCreationField H sel p rb∈chaosSubmodule d (D+1) := by
  unfold rowSelectedCreationField
  split_ifs
  · exact divergence_mem_chaos d D H hH rb
  · exact Submodule.zero_mem _

omit [Fintype B] in
theorem globalSelectedCreationField_mem_chaos (D : ℕ)
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m)
    (hH : ∀p b, H p b∈chaosSubmodule d D) (sel : B → Fin d)
    (p : Fin m × Fin d) (b : B) :
    globalSelectedCreationField H sel p b∈chaosSubmodule d (D+1) := by
  unfold globalSelectedCreationField
  split_ifs
  · exact divergence_mem_chaos d D H hH (p.1,b)
  · exact Submodule.zero_mem _

omit [Fintype B] in
theorem rowSelectedCreationField_divergence
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m) (sel : B → Fin d)
    (r : Fin m) (b : B) :
    divergencePolynomial d (rowSelectedCreationField H sel) (r,b)=
      creationOperator d (r,sel b) (divergencePolynomial d H (r,b)) := by
  unfold divergencePolynomial
  rw [Finset.sum_eq_single (r,sel b)]
  · simp only [rowSelectedCreationField,ite_true]
    rfl
  · intro p _ hp
    simp only [rowSelectedCreationField,ite_eq_right hp,map_zero]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

omit [Fintype B] in
theorem globalSelectedCreationField_divergence
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m) (sel : B → Fin d) (b : B) :
    divergencePolynomial d (globalSelectedCreationField H sel) b=
      ∑r : Fin m, creationOperator d (r,sel b) (divergencePolynomial d H (r,b)) := by
  simp only [divergencePolynomial,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single (sel b)]
  · simp only [globalSelectedCreationField,ite_true]
    simp only [divergencePolynomial,Fintype.sum_prod_type]
  · intro a _ ha
    simp only [globalSelectedCreationField,ite_eq_right ha,map_zero]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

noncomputable def sameRowFourthFirstField
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × (Fin d × (Fin d × Fin d))) → SamplePoly d m :=
  rowField (fun r v uab => F r uab.2.1 uab.2.2 uab.1 v)

noncomputable def sameRowFourthSecondField
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × (Fin d × Fin d)) → SamplePoly d m :=
  rowField (fun r u ab => divergencePolynomial d (sameRowFourthFirstField F) (r,(u,ab)))

noncomputable def sameRowFourthThirdField
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × (Fin d × Fin d)) → SamplePoly d m :=
  rowSelectedCreationField (sameRowFourthSecondField F) Prod.snd

noncomputable def sameRowFourthLastField
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin d × Fin d) → SamplePoly d m :=
  globalSelectedCreationField (sameRowFourthThirdField F) Prod.fst

theorem sameRowFourthFirstField_energy
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (sameRowFourthFirstField F)=
      ∑r : Fin m, ∑a : Fin d, ∑b : Fin d, ∑u : Fin d, ∑v : Fin d, F r a b u v^2 := by
  rw [sameRowFourthFirstField,rowField_energy]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

theorem sameRowFourthSecondField_energy
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (sameRowFourthSecondField F)=
      divergenceEnergyPolynomial d (sameRowFourthFirstField F) := by
  rw [sameRowFourthSecondField,rowField_energy]
  simp only [divergenceEnergyPolynomial,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

theorem sameRowFourth_divergence
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) (a b : Fin d) :
    divergencePolynomial d (sameRowFourthLastField F) (a,b)=
      ∑r : Fin m, creationOperator d (r,a) (creationOperator d (r,b)
        (∑u : Fin d, ∑v : Fin d, creationOperator d (r,u)
          (creationOperator d (r,v) (F r a b u v)))) := by
  simp only [sameRowFourthLastField,globalSelectedCreationField_divergence,
    sameRowFourthThirdField,rowSelectedCreationField_divergence,
    sameRowFourthSecondField,rowField_divergence,
    sameRowFourthFirstField,map_sum]

/-- The exact fresh-row fourth-creation branch gains d^-4 in energy;
both output-coordinate masks remain in F before its Hilbert norm is taken. -/
theorem sameRowFourthCreation_moment_le (D : ℕ)
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m)
    (hF : ∀r a b u v, F r a b u v∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (divergenceEnergyPolynomial d (sameRowFourthLastField F)^q) ≤
      (4096*(q : ℝ)^4*(D+4 : ℝ)^4/(d : ℝ)^4)^q *
        expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
          ∑u : Fin d, ∑v : Fin d, F r a b u v^2)^q) := by
  let C : ℝ := 8*(q : ℝ)*(D+4 : ℝ)/d
  have hC : 0≤ C := by dsimp [C]; positivity
  have h0 : ∀p b, sameRowFourthFirstField F p b∈chaosSubmodule d D := by
    apply rowField_mem_chaos
    intro r v uab
    exact hF _ _ _ _ _
  have h1 : ∀p b, sameRowFourthSecondField F p b∈chaosSubmodule d (D+1) := by
    apply rowField_mem_chaos
    intro r u ab
    exact divergence_mem_chaos d D _ h0 _
  have h2 := rowSelectedCreationField_mem_chaos (D+1) _ h1 Prod.snd
  have h3 := globalSelectedCreationField_mem_chaos (D+1+1) _ h2 Prod.fst
  have hstep {A : Type} [Fintype A] (L : ℕ)
      (H : (Fin m × Fin d) → A → SamplePoly d m)
      (hH : ∀p b, H p b∈chaosSubmodule d L) (hL : L+1≤ D+4) :
      expectation d m (divergenceEnergyPolynomial d H^q) ≤
        C^q*expectation d m (fieldEnergyPolynomial H^q) := by
    apply (divergence_chaos_moment_le L H hH q).trans
    apply mul_le_mul_of_nonneg_right
    · apply pow_le_pow_left₀ (by positivity)
      dsimp [C]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hL)
          (by positivity : (0 : ℝ)≤8*(q : ℝ))) (Nat.cast_nonneg d)
    · apply expectation_nonneg
      intro v
      simp only [map_pow,eval_fieldEnergyPolynomial]
      positivity
  have hs0 := hstep D (sameRowFourthFirstField F) h0 (by omega)
  have hs1 := hstep (D+1) (sameRowFourthSecondField F) h1 (by omega)
  have hs2 := hstep (D+1+1) (sameRowFourthThirdField F) h2 (by omega)
  have hs3 := hstep (D+1+1+1) (sameRowFourthLastField F) h3 (by omega)
  rw [sameRowFourthFirstField_energy] at hs0
  rw [sameRowFourthSecondField_energy] at hs1
  simp only [sameRowFourthThirdField,rowSelectedCreationField_energy] at hs2
  simp only [sameRowFourthLastField,globalSelectedCreationField_energy] at hs3
  have hcoef : C*C*C*C=4096*(q : ℝ)^4*(D+4 : ℝ)^4/(d : ℝ)^4 := by dsimp [C]; ring
  calc
    _ ≤ C^q*(C^q*(C^q*(C^q*expectation d m ((∑r : Fin m, ∑a : Fin d,
        ∑b : Fin d, ∑u : Fin d, ∑v : Fin d, F r a b u v^2)^q)))) :=
      hs3.trans (mul_le_mul_of_nonneg_left
        (hs2.trans (mul_le_mul_of_nonneg_left
          (hs1.trans (mul_le_mul_of_nonneg_left hs0 (pow_nonneg hC q)))
          (pow_nonneg hC q))) (pow_nonneg hC q))
    _ = (C*C*C*C)^q*expectation d m ((∑r : Fin m, ∑a : Fin d,
        ∑b : Fin d, ∑u : Fin d, ∑v : Fin d, F r a b u v^2)^q) := by
      simp only [mul_pow,mul_assoc]
    _ = _ := by rw [hcoef]

end EllipsoidFitting.Graph.GaussianCreationMoment

end
