import graph.offdiag.schur.cyclic.polynomial_moment
import Mathlib.Tactic.FinCases

/-!
# Isolated endpoint

The isolated original endpoint sector has exactly two H2 orientations and the true signed trace-free covariance. At arbitrary length its retained word is the original closed Gram word; only length zer
-/

/-! ## `isolated_endpoint_weight` -/

section

/-! The isolated original endpoint sector has exactly two H2 orientations
and the true signed trace-free covariance. At arbitrary length its retained
word is the original closed Gram word; only length zero exhausts the full
path. Neither the MP tail nor a leading-family equality is substituted. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPair
open InitialWrapHermite GramRankOne

variable {d m : ℕ}

private theorem two_ne_eq_rev (a b : Fin 2) (h : b ≠ a) : b = a.rev := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem endpoint_color (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root)
    (z : GlobalSlots (fun _ : Fin 2 => 2)) : (P.val.val z).1 = z.1.rev :=
  two_ne_eq_rev z.1 (P.val.val z).1 (P.val.property.2 z)

noncomputable def endpointPort (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) (v : Fin 2) : Fin 2 :=
  (P.val.val ⟨0,v⟩).2

private theorem endpoint_mate_zero (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) (v : Fin 2) :
    P.val.val ⟨0,v⟩ = ⟨1,endpointPort root P v⟩ := by
  apply Sigma.ext
  · simpa using endpoint_color root P ⟨0,v⟩
  · exact heq_of_eq rfl

private theorem endpointPort_injective (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) :
    Function.Injective (endpointPort root P) := by
  intro v w h
  have he : P.val.val ⟨0,v⟩ = P.val.val ⟨0,w⟩ :=
    (endpoint_mate_zero root P v).trans
      ((congrArg (fun t : Fin 2 => (⟨1,t⟩ : GlobalSlots (fun _ : Fin 2 => 2))) h).trans
        (endpoint_mate_zero root P w).symm)
  exact congrArg (fun z : GlobalSlots (fun _ : Fin 2 => 2) => z.2) (P.val.val.injective he)

noncomputable def endpointPermutation (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) : Equiv.Perm (Fin 2) :=
  Equiv.ofBijective (endpointPort root P)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨endpointPort_injective root P,rfl⟩)

theorem endpointPermutation_mate_zero (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) (v : Fin 2) :
    P.val.val ⟨0,v⟩ = ⟨1,endpointPermutation root P v⟩ := endpoint_mate_zero root P v

theorem endpointPermutation_mate_one (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) (v : Fin 2) :
    P.val.val ⟨1,v⟩ = ⟨0,(endpointPermutation root P).symm v⟩ := by
  have h := endpointPermutation_mate_zero root P ((endpointPermutation root P).symm v)
  rw [Equiv.apply_symm_apply] at h
  calc
    _ = P.val.val (P.val.val ⟨0,(endpointPermutation root P).symm v⟩) :=
      congrArg P.val.val h.symm
    _ = _ := P.val.property.1 _

theorem endpoint_labels_eq (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) : root 0 = root 1 := by
  have h := P.property (⟨0,0⟩ : GlobalSlots (fun _ : Fin 2 => 2))
  rw [endpointPermutation_mate_zero] at h
  exact h.symm

noncomputable def endpointOfPermutation (root : Fin 2 → Fin m × Fin d)
    (hroot : root 0 = root 1) (π : Equiv.Perm (Fin 2)) :
    GlobalNumericPairing (fun _ : Fin 2 => 2) root := by
  let f : GlobalSlots (fun _ : Fin 2 => 2) → GlobalSlots (fun _ : Fin 2 => 2) :=
    fun z => if z.1 = 0 then ⟨1,π z.2⟩ else ⟨0,π.symm z.2⟩
  have hi : Function.Involutive f := by
    rintro ⟨u,v⟩
    fin_cases u <;> simp [f]
  let e : Equiv.Perm (GlobalSlots (fun _ : Fin 2 => 2)) := ⟨f,f,hi,hi⟩
  refine ⟨⟨e,hi,?_⟩,?_⟩
  · rintro ⟨u,v⟩
    fin_cases u <;> simp [e,f]
  · rintro ⟨u,v⟩
    fin_cases u
    · change root (f ⟨0,v⟩).1 = root 0
      simpa only [f,ite_eq_left rfl] using hroot.symm
    · change root (f ⟨1,v⟩).1 = root 1
      simpa only [f,ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] using hroot

@[simp] theorem endpointOfPermutation_zero (root : Fin 2 → Fin m × Fin d)
    (hroot : root 0 = root 1) (π : Equiv.Perm (Fin 2)) (v : Fin 2) :
    (endpointOfPermutation root hroot π).val.val ⟨0,v⟩ = ⟨1,π v⟩ := rfl

@[simp] theorem endpointOfPermutation_one (root : Fin 2 → Fin m × Fin d)
    (hroot : root 0 = root 1) (π : Equiv.Perm (Fin 2)) (v : Fin 2) :
    (endpointOfPermutation root hroot π).val.val ⟨1,v⟩ = ⟨0,π.symm v⟩ := rfl

/-- Both original endpoint factors and every port orientation are recovered. -/
noncomputable def endpointPermutationEquiv (root : Fin 2 → Fin m × Fin d)
    (hroot : root 0 = root 1) :
    GlobalNumericPairing (fun _ : Fin 2 => 2) root ≃ Equiv.Perm (Fin 2) where
  toFun := endpointPermutation root
  invFun := endpointOfPermutation root hroot
  left_inv P := by
    apply Subtype.ext
    apply Wick.Pairing.ext
    rintro ⟨u,v⟩
    fin_cases u
    · exact (endpointPermutation_mate_zero root P v).symm
    · exact (endpointPermutation_mate_one root P v).symm
  right_inv π := by
    apply Equiv.ext
    intro v
    rfl

theorem endpointPairing_card (root : Fin 2 → Fin m × Fin d) :
    Nat.card (GlobalNumericPairing (fun _ : Fin 2 => 2) root) =
      if root 0 = root 1 then 2 else 0 := by
  by_cases h : root 0 = root 1
  · rw [ite_eq_left h,Nat.card_congr (endpointPermutationEquiv root h)]
    simp only [Nat.card_perm,Nat.card_fin]
    rfl
  · rw [ite_eq_right h]
    let : IsEmpty (GlobalNumericPairing (fun _ : Fin 2 => 2) root) :=
      ⟨fun P => h (endpoint_labels_eq root P)⟩
    exact Nat.card_of_isEmpty

private theorem endpointPairing_card_real (root : Fin 2 → Fin m × Fin d) :
    (Nat.card (GlobalNumericPairing (fun _ : Fin 2 => 2) root) : ℝ) =
      if root 0 = root 1 then 2 else 0 := by
  rw [endpointPairing_card]
  split_ifs <;> norm_num

theorem sum_fin_two (f : Fin d → Fin d → ℝ) :
    (∑c : Fin 2 → Fin d,f (c 0) (c 1)) = ∑x : Fin d,∑y : Fin d,f x y := by
  have he := ((finTwoArrowEquiv (Fin d)).symm.sum_comp
    (fun c : Fin 2 → Fin d => f (c 0) (c 1))).symm
  refine he.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rfl

/-- The full signed output-color sum, before taking any absolute value. -/
theorem endpoint_weighted_card (hd : d ≠ 0) (sample : Fin 2 → Fin m)
    (a b : Fin d) :
    (∑c : Fin 2 → Fin d,
      VerticalTraceFreeDiagonalWick.rootWeight ![a,b] c *
        (Nat.card (GlobalNumericPairing (fun _ : Fin 2 => 2)
          (fun u => (sample u,c u))) : ℝ)) =
      if sample 0 = sample 1 then 2 * diagonalCoordinateProjector d a b else 0 := by
  simp only [VerticalTraceFreeDiagonalWick.rootWeight,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    endpointPairing_card_real,Prod.mk.injEq]
  by_cases hs : sample 0 = sample 1
  · simp only [hs,true_and,ite_true]
    change (∑c : Fin 2 → Fin d,
      traceFreeDiagonalWeight a (c 0) * traceFreeDiagonalWeight b (c 1) *
        (if c 0 = c 1 then 2 else 0)) =
      2 * ((if a = b then 1 else 0) - (d : ℝ)⁻¹)
    have he := sum_fin_two (fun x y : Fin d =>
      traceFreeDiagonalWeight a x * traceFreeDiagonalWeight b y *
        (if x = y then 2 else 0))
    refine he.trans ?_
    have hsum : (∑x : Fin d,∑y : Fin d,
        traceFreeDiagonalWeight a x * traceFreeDiagonalWeight b y *
          (if x = y then 2 else 0)) =
        2 * ∑x : Fin d,traceFreeDiagonalWeight a x * traceFreeDiagonalWeight b x := by
      simp only [mul_ite,mul_zero,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hsum,sum_traceFreeDiagonalWeight_mul hd]
  · simp only [hs,false_and,ite_false,mul_zero,Finset.sum_const_zero]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPair

end
