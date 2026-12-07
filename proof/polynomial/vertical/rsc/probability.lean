import proof.polynomial.vertical.rsc.old_trace
import graph.polynomial.vertical.created_fourth
import proof.polynomial.vertical.initial_hilbert
import graph.polynomial.finite_forcing

/-!
# Probability

This module collects the following parts, each in its own section:

- `lead_trace`: Positivity comparison of the two leading term graphs with the old-row trace
- `lead_fourth`: Operator fourth moment of the signed leading rooted source
- `probability`: The signed old-row remainder at the polynomial witness degree
-/

/-! ## `lead_trace` -/

section

/-! # Positivity comparison of the two leading term graphs with the old-row trace -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape PatternExpansion InitialSourceDerivative InitialWrapHermite
  SeedFirstWrapContractions HorizontalSpaceSupport HorizontalChainMoments OriginalEstimatesProof
  Quantitative ProperRecursion

variable {d m : ℕ}

private theorem lin_nonneg (d : ℕ) {n : ℕ} (k : ℕ) (r : Fin n → ℕ) (D : Fin k → Fin n) (b : Fin k → Bool) :
    0 ≤ linCoeff d k r D b := by
  induction k generalizing r with
  | zero => simp [linCoeff]
  | succ k ih =>
    rw [linCoeff]
    apply mul_nonneg _ (ih _ _ _)
    split <;> positivity

theorem coeff_nonneg (σ : BipartiteShape) (d m : ℕ) (π : Pattern σ) (b : Fin 4 → Bool) :
    0 ≤ termCoeff σ d m π b := by
  unfold termCoeff
  split
  · exact le_rfl
  · exact mul_nonneg (lin_nonneg ..) (Nat.cast_nonneg _)

abbrev Term (τ : FramedShape) := Pattern τ.toShape × (Fin 4 → Bool)

noncomputable def selectedMatrix (τ : FramedShape) (s : Finset (Term τ)) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ u : Term τ, (if u∈s then termCoeff τ.toShape d m u.1 u.2 else 0) • (termShape τ.toShape u.1 u.2).matrix v

theorem selected_eq_sum (τ : FramedShape) (s : Finset (Term τ)) (v : Fin m → Fin d → ℝ) :
    selectedMatrix τ s v = ∑ u∈s, termCoeff τ.toShape d m u.1 u.2 • (termShape τ.toShape u.1 u.2).matrix v := by
  unfold selectedMatrix
  rw [←Finset.sum_subset (Finset.subset_univ s) (fun x _ hx => by simp [hx])]
  exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx]

noncomputable def rawLead (τ : FramedShape) (v : Fin m → Fin d → ℝ) : Mat d :=
  selectedMatrix τ (rscLeadTerms τ.toShape) v

theorem rawLead_linear (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    rscLeadSequence H v 0 = Finsupp.linearCombination ℝ (fun τ => rawLead τ v) H := by
  simp only [rscLeadSequence_zero,Finsupp.linearCombination_apply,Finsupp.sum,rawLead,selected_eq_sum,rscLeadTerms]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.sum_image (fun _ _ _ _ h => rscLeadPattern_injective _ h)]
  rfl

theorem rawLead_poly (τ : FramedShape) (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => rawLead τ v i j) := by
  simp only [rawLead,selectedMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun t _ => ((termShape τ.toShape t.1 t.2).matrix_isPolyFn i j).smul _)

private theorem selected_trace (τ : Fin 4 → FramedShape) (s : ∀ b, Finset (Term (τ b))) :
    let c := fun b (u : Term (τ b)) => if u∈s b then termCoeff (τ b).toShape d m u.1 u.2 else 0
    let A := fun b (u : Term (τ b)) => termShape (τ b).toShape u.1 u.2
    (∫ v : Fin m → Fin d → ℝ,(List.ofFn fun b => selectedMatrix (τ b) (s b) v).prod.trace ∂gaussianSample d m) =
      ∑ t : ∀ b, Term (τ b), (∏ b,c b (t b)) *
        ∫v : Fin m → Fin d → ℝ,(List.ofFn fun b => (A b (t b)).matrix v).prod.trace ∂gaussianSample d m := by
  intro c A
  simp only [selectedMatrix,matrixProduct_sum,matrixProduct_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,c,A]
  · intro t _
    exact ((matrixProduct_trace_isPolyFn (fun b => (A b (t b)).matrix) (fun b i j => (A b (t b)).matrix_isPolyFn i j)).smul _).integrable

theorem rawLead_trace_le (τ : Fin 4 → FramedShape) (hτ : ∀ b,ProperHorizontalShape (τ b)) :
    let Z := ∫ v : Fin m → Fin d → ℝ,(List.ofFn (fun b => rawLead (τ b) v)).prod.trace ∂gaussianSample d m
    0 ≤ Z ∧ Z ≤ initialTraceMass τ (fun _ => false) d m := by
  dsimp only
  unfold rawLead
  rw [selected_trace]
  have hn (b) (s : Finset (Term (τ b))) (u : Term (τ b)) :
      0 ≤ if u∈s then termCoeff (τ b).toShape d m u.1 u.2 else 0 := by split <;> first | exact coeff_nonneg .. | exact le_rfl
  constructor
  · exact Finset.sum_nonneg fun t _ => mul_nonneg (Finset.prod_nonneg fun b _ => hn _ _ _)
      (integral_graphProduct_trace_nonneg _)
  refine le_trans ?_ (old_trace_le τ hτ)
  have hR (b : Fin 4) (v : Fin m → Fin d → ℝ) : repeatedSampleCollision (τ b) v =
      selectedMatrix (τ b) (oldLiftTerms (τ b).toShape) v := by
    rw [selected_eq_sum,repeatedSampleCollision_eq_sum_oldLiftTerms]
  simp_rw [hR]
  rw [selected_trace]
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_right _ (integral_graphProduct_trace_nonneg _)
  apply Finset.prod_le_prod₀ (fun b _ => hn _ _ _)
  intro b _
  dsimp only
  by_cases hl : t b ∈ rscLeadTerms (τ b).toShape
  · rw [ite_eq_left hl,ite_eq_left (rscLeadTerms_subset_oldLiftTerms _ hl)]
  · rw [ite_eq_right hl]
    exact hn _ _ _

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `lead_fourth` -/

section

/-! # Operator fourth moment of the signed leading rooted source -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.DerivativeFourier
open InitialSourceDerivative InitialRootedWick.SourcePins InitialWrapHermite
  HorizontalChainMoments HorizontalSpaceSupport Quantitative ProperRecursion OriginalEstimatesProof

variable {d m j S N : ℕ} {f : DerivationTree →₀ ℝ}

theorem rawLead_family_poly (H : FramedCombination) (i k : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => rscLeadSequence H v 0 i k) := by
  simp only [rawLead_linear,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun τ _ => (rawLead_poly τ i k).smul _)

theorem rawLead_chain_trace (hj : 2 ≤ j) (hf : ∀ t ∈ f.support,Cactus.Proper t) :
    (∫ v : Fin m → Fin d → ℝ, ((rscLeadSequence (properHorizontalChain f j) v 0)^4).trace ∂gaussianSample d m) ≤
      ∑ k : Fin 4 → Fin 5,∑ x : Raw f j d m,rawTerm k x := by
  let w := fun a : Fin j → f.support => ∏i,f (a i).val
  let Z := fun (a : Fin j → f.support) (v : Fin m → Fin d → ℝ) => rawLead (framedWord a) v
  have hX (v : Fin m → Fin d → ℝ) : rscLeadSequence (properHorizontalChain f j) v 0 = ∑ a,w a • Z a v := by
    simp only [w,Z,rawLead_linear,properHorizontalChain,map_sum,Finsupp.linearCombination_single,framedWord]
  simp_rw [hX]
  rw [integral_finite_sum_trace_pow_eq_words w Z (fun a => rawLead_poly (framedWord a)) 4,
    ←word_price_sum]
  apply Finset.sum_le_sum
  intro a _
  have hshape b : ProperHorizontalShape (framedWord (a b)) :=
    ⟨j,hj,(fun i => (a b i).val),(fun i => hf _ (a b i).property),rfl⟩
  have H := rawLead_trace_le (d:=d) (m:=m) (fun b => framedWord (a b)) hshape
  have hab : ∏i,w (a i) ≤ ∏i,coeff (a i) := by
    apply (le_abs_self _).trans_eq
    simp only [Finset.abs_prod,w,coeff]
  exact mul_le_mul hab H.2 H.1 (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `probability` -/

section

/-! # The signed old-row remainder at the polynomial witness degree -/

open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open InitialSourceDerivative OriginalEstimatesProof HorizontalPins Quantitative ProperRecursion
  VerticalLongFiniteCoefficients

theorem field_poly {d m : ℕ} (H : FramedCombination) (i k : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => rscRestField H v i k) := by
  simp only [rscRestField, Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun p _ => (((rscRestShape H p).matrix_isPolyFn i k).smul _).smul _)

theorem frob_integrable {d m : ℕ} (H : FramedCombination) :
    Integrable (fun v : Fin m → Fin d → ℝ => frobInner (rscRestField H v) (rscRestField H v)) (gaussianSample d m) := by
  simp only [frobInner_eq_sum,←sq]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => ((field_poly H i k).pow 2).integrable))

theorem polynomial_frob_energy {d m D : ℕ} {B U : ℝ}
    (F : (Fin m→ Fin d→ℝ)→ FramedCombination →ₗ[ℝ] Mat d) (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B)
    (f : DerivationTree →₀ ℝ) (hU : 0≤ U)
    (hI' : ∀j,Integrable (fun v => frobInner (F v (properHorizontalChain f j)) (F v (properHorizontalChain f j))) (gaussianSample d m))
    (hM' : ∀j,2≤ j → j≤ D → (∫v,frobInner (F v (properHorizontalChain f j)) (F v (properHorizontalChain f j)) ∂gaussianSample d m)≤ U) :
    let H := properHorizontalPolynomial b D f
    (∫v,frobInner (F v H) (F v H) ∂gaussianSample d m)≤(D+1:ℝ)^2*B^2*U := by
  intro H
  let μ := gaussianSample d m
  let E := fun j (v : Fin m → Fin d → ℝ) =>
    frobInner (F v (properHorizontalChain f j)) (F v (properHorizontalChain f j))
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2≤ j.val)
  have hI (j : ℕ) : Integrable (E j) μ := hI' j
  have hM (j : Fin (D+1)) (hj : j ∈ s) : ∫ v,E j.val v ∂μ ≤ U :=
    hM' j.val (Finset.mem_filter.mp hj).2 (by omega)
  have hcard : (s.card:ℝ) ≤ D+1 := by
    exact_mod_cast (by simpa [s] using
      (Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin (D+1))))) : s.card ≤ D+1)
  let bound := fun v : Fin m → Fin d → ℝ => (s.card:ℝ)*∑ j ∈ s, b j.val ^2 * E j.val v
  have hI' : Integrable bound μ := (integrable_finsetSum s (fun j _ => (hI j.val).const_mul _)).const_mul _
  have hlin (v : Fin m → Fin d → ℝ) : F v H = ∑ j ∈ s,b j.val • F v (properHorizontalChain f j.val) := by
    simp only [H,properHorizontalPolynomial,map_sum,map_smul,s]
  apply (integral_mono_of_nonneg (.of_forall fun _ => frobInner_self_nonneg _) hI' (.of_forall fun v => ?_)).trans
  · dsimp only [bound]
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => (hI j.val).const_mul _)]
    simp_rw [integral_const_mul]
    have hsum : (∑ j ∈ s, b j.val^2 * ∫ v,E j.val v ∂μ) ≤ s.card*(B^2*U) := by
      refine (Finset.sum_le_sum (fun j hj => mul_le_mul
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb j.val) 2)
        (hM j hj) (integral_nonneg fun _ => frobInner_self_nonneg _) (sq_nonneg _))).trans_eq ?_
      simp
    calc _ ≤ (s.card:ℝ)*(s.card*(B^2*U)) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ (D+1:ℝ)*((D+1)*(B^2*U)) := by gcongr
      _ = _ := by ring
  · change frobInner (F v H) (F v H) ≤ bound v
    rw [hlin]
    simpa only [bound,E,EllipsoidFitting.frobInner_smul_smul] using frob_sum_le_card s
      (fun j => b j.val • F v (properHorizontalChain f j.val))

theorem polynomial_rest_energy {d m D S N : ℕ} {B γ : ℝ} (hd : 1 ≤ d) (hg : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (b : ℕ→ℝ) (hb : ∀ j, |b j|≤ B)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support,Cactus.Proper t)
    (hs : ∀ t ∈ f.support,t.cost ≤ S) (hv : VerticalTailVariance.orderedMass γ f ≤ 1)
    (hN : 2*(D*S)+3≤ N) :
    let H := properHorizontalPolynomial b D f
    (∫ v, frobInner (rscRestField H v) (rscRestField H v) ∂gaussianSample d m) ≤
      (D+1:ℝ)^2*B^2*(2*16^2*256*6^4*(N:ℝ)^10/(d:ℝ)) := by
  let F := fun (v : Fin m→ Fin d→ℝ) => Finsupp.linearCombination ℝ (singleRest v)
  have he (H : FramedCombination) (v : Fin m→ Fin d→ℝ) : rscRestField H v=F v H := field_linear v H
  simp_rw [he]
  apply polynomial_frob_energy F b hb f (by positivity)
  · intro j
    simpa only [←he] using frob_integrable (d:=d) (m:=m) (properHorizontalChain f j)
  · intro j hj hD
    have hc := Nat.mul_le_mul_right S hD
    simpa only [←he] using integral_chain_rest_le (d:=d) (m:=m) hd hg hcal hf hs hv hj (by omega : 2*(j*S)+3≤ N)

end EllipsoidFitting.Graph.DerivativeFourier

end
