import proof.bounded_product_integration
import linalg.operators
import graph.projected.identity_source_feedback_probability
import random_matrix.trace_method
import graph.middle.tail_envelope

/-!
# Fourth matrix traces from variance of the matrix square and rotational isotropy.

Supporting estimates for the completed dual-side operator-gap proof.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

theorem frob_product_eq_trace_squares {d : ℕ} {A B : Mat d}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    frobInner (A*B) (A*B)=(A^2*B^2).trace := by
  rw [frobInner,Matrix.transpose_mul,hB.eq,hA.eq]
  have he : (B*A)*(A*B)=B*(A^2)*B := by noncomm_ring
  rw [he,Matrix.trace_mul_cycle]
  simpa only [pow_two] using (Matrix.trace_mul_comm (B*B) (A*A))

theorem matrix_mul_abs_le {d : ℕ} {A B : Mat d} {a b : ℝ}
    (ha : ∀ i j,|A i j| ≤ a) (hb : ∀ i j,|B i j| ≤ b)
    (ha0 : 0 ≤ a) (_hb0 : 0 ≤ b) (i j : Fin d) :
    |(A*B) i j| ≤ (d : ℝ)*a*b := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Fin d,|A i k*B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d,a*b := Finset.sum_le_sum (fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ha0)
    _ = _ := by simp;ring

theorem matrix_power_abs_le {d : ℕ} {A : Mat d} {K : ℝ}
    (hK : 0 ≤ K) (hA : ∀ i j,|A i j| ≤ K) (p : ℕ) (i j : Fin d) :
    |(A^p) i j| ≤ ((d : ℝ)*K+1)^p := by
  induction p generalizing i j with
  | zero => simp only [pow_zero,Matrix.one_apply];split_ifs <;> norm_num
  | succ p ih =>
    rw [pow_succ]
    calc
      _ ≤ (d : ℝ)*(((d : ℝ)*K+1)^p)*K :=
        matrix_mul_abs_le ih hA (by positivity) hK i j
      _ = (((d : ℝ)*K+1)^p)*((d : ℝ)*K) := by ring
      _ ≤ (((d : ℝ)*K+1)^p)*((d : ℝ)*K+1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := (pow_succ _ _).symm

theorem matrix_trace_abs_le {d : ℕ} {A : Mat d} {K : ℝ}
    (hA : ∀ i j,|A i j| ≤ K) : |A.trace| ≤ (d : ℝ)*K := by
  change |∑ i : Fin d,A i i| ≤ _
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => hA i i)).trans_eq (by simp))

theorem measurable_matrix_power_entries {X : Type*} [MeasurableSpace X]
    {d : ℕ} (A : X → Mat d) (hA : ∀ i j,Measurable (fun x => A x i j))
    (p : ℕ) (i j : Fin d) : Measurable (fun x => (A x^p) i j) := by
  induction p generalizing i j with
  | zero => simp only [pow_zero];exact measurable_const
  | succ p ih =>
    simp only [pow_succ,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ (fun k _ => (ih i k).mul (hA k j))

theorem measurable_frob_self {X : Type*} [MeasurableSpace X] {d : ℕ}
    (A : X → Mat d) (hA : ∀ i j,Measurable (fun x => A x i j)) :
    Measurable (fun x => frobInner (A x) (A x)) := by
  simp only [frobInner_eq_sum]
  exact Finset.measurable_fun_sum _ (fun i _ =>
    Finset.measurable_fun_sum _ (fun j _ => (hA i j).mul (hA i j)))

theorem frob_self_abs_le {d : ℕ} {A : Mat d} {K : ℝ}
    (hA : ∀ i j,|A i j| ≤ K) :
    |frobInner A A| ≤ (d : ℝ)^2*K^2 := by
  rw [abs_of_nonneg (frobInner_self_nonneg _),frobInner_eq_sum]
  calc
    _ ≤ ∑ _i : Fin d,∑ _j : Fin d,K^2 := Finset.sum_le_sum (fun i _ =>
      Finset.sum_le_sum (fun j _ => by
        have h : (A i j)^2 ≤ K^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
        simpa only [pow_two] using h))
    _ = _ := by simp;ring

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Nonempty Ω] in
theorem integral_frob_self_eq_sum {d : ℕ} (A : Ω → Mat d)
    (hA : ∀ i j,Measurable (fun x => A x i j)) {K : ℝ}
    (hAb : ∀ x i j,|A x i j| ≤ K) :
    (∫ x,frobInner (A x) (A x) ∂μ) =
      ∑i : Fin d,∑j : Fin d,∫ x,(A x i j)^2 ∂μ := by
  simp only [frobInner_eq_sum,←pow_two]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ (fun j _ => integrable_bounded_sq (hA i j) (fun x => hAb x i j))
  · intro i _
    exact integrable_finsetSum _ (fun j _ => integrable_bounded_sq (hA i j) (fun x => hAb x i j))

theorem matrix_variance_pi_le_deleted {d n : ℕ}
    (A : (Fin n → Ω) → Mat d) (G : Fin n → (Fin n → Ω) → Mat d)
    (hA : ∀ a b,Measurable (fun x => A x a b))
    (hG : ∀ i a b,Measurable (fun x => G i x a b))
    (K : ℝ) (hK : 0 ≤ K)
    (hAb : ∀ x a b,|A x a b| ≤ K) (hGb : ∀ i x a b,|G i x a b| ≤ K)
    (hdel : ∀ i x z,G i (Function.update x i z)=G i x) :
    (∫ x,frobInner (A x) (A x) ∂Measure.pi (fun _ : Fin n => μ)) -
        frobInner (fun a b => ∫ x,A x a b ∂Measure.pi (fun _ : Fin n => μ))
          (fun a b => ∫ x,A x a b ∂Measure.pi (fun _ : Fin n => μ)) ≤
      ∑i,∫ x,frobInner (A x-G i x) (A x-G i x) ∂Measure.pi (fun _ : Fin n => μ) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let meanA : Mat d := fun a b => ∫ x,A x a b ∂ν
  have hmeanA : frobInner meanA meanA = ∑a : Fin d,∑b : Fin d,(∫ x,A x a b ∂ν)^2 := by
    rw [frobInner_eq_sum]
    simp only [meanA,←pow_two]
  have hES (a b : Fin d) := variance_pi_le_deleted (μ:=μ) n
    (fun x => A x a b) (fun i x => G i x a b) (hA a b) (fun i => hG i a b)
    K hK (fun x => hAb x a b) (fun i x => hGb i x a b)
    (fun i x z => congrArg (fun M : Mat d => M a b) (hdel i x z))
  have hdiff (i : Fin n) (x : Fin n → Ω) (a b : Fin d) :
      |(A x-G i x) a b| ≤ 2*K :=
    (abs_sub _ _).trans ((add_le_add (hAb x a b) (hGb i x a b)).trans_eq (by ring))
  change (∫ x,frobInner (A x) (A x) ∂ν)-frobInner meanA meanA ≤ _
  calc
    _ = ∑a : Fin d,∑b : Fin d,
        ((∫ x,(A x a b)^2 ∂ν)-(∫ x,A x a b ∂ν)^2) := by
      rw [integral_frob_self_eq_sum A hA hAb,hmeanA]
      simp only [Finset.sum_sub_distrib]
    _ ≤ ∑a : Fin d,∑b : Fin d,∑i : Fin n,∫ x,(A x a b-G i x a b)^2 ∂ν :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hES a b))
    _ = ∑a : Fin d,∑i : Fin n,∑b : Fin d,∫ x,(A x a b-G i x a b)^2 ∂ν :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑i : Fin n,∑a : Fin d,∑b : Fin d,∫ x,(A x a b-G i x a b)^2 ∂ν :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Matrix.sub_apply] using
        (integral_frob_self_eq_sum (μ:=ν) (fun x => A x-G i x)
          (fun a b => (hA a b).sub (hG i a b)) (hdiff i)).symm

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance
open ProjectedIdentityRotation

private theorem single_dot_matrix_single {d : ℕ} (A : Mat d) (i j : Fin d) :
    (Pi.single i (1 : ℝ)) ⬝ᵥ (A*ᵥ Pi.single j (1 : ℝ))=A i j := by
  simp [Matrix.mulVec,dotProduct,Pi.single_apply]

theorem invariant_symmetric_matrix_scalar {d : ℕ} (hd : 0 < d) (A : Mat d)
    (hA : A.IsSymm) (hinv : ∀ U : Rotation d,conjugate U A=A) :
    ∃ c : ℝ,A=c • (1 : Mat d) := by
  let a0 : Fin d := ⟨0,hd⟩
  let c : ℝ := A a0 a0
  have hquad (x : Fin d → ℝ) : x ⬝ᵥ (A*ᵥ x)=c*(x ⬝ᵥ x) := by
    let r : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖
    let y : Fin d → ℝ := r • Pi.single a0 (1 : ℝ)
    obtain ⟨U,hU⟩ := exists_rotation_radial_coordinate a0 x
    change rotatePoint U y=x at hU
    have hr : r^2=x ⬝ᵥ x := by
      change ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖^2=_
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct,pow_two]
    have hrot := rotatePoint_dotProduct U y (A*ᵥ y)
    rw [←conjugate_mulVec_rotatePoint,hinv U,hU] at hrot
    calc
      _ = y ⬝ᵥ (A*ᵥ y) := hrot
      _ = r^2*c := by
        simp only [y,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
          smul_eq_mul,single_dot_matrix_single,c]
        ring
      _ = _ := by rw [hr];ring
  have hdiag (a : Fin d) : A a a=c := by
    have hh := hquad (Pi.single a (1 : ℝ))
    simpa [single_dot_matrix_single,dotProduct,Pi.single_apply] using hh
  have hoff (a b : Fin d) (hab : a≠b) : A a b=0 := by
    have hh := hquad (Pi.single a (1 : ℝ)+Pi.single b (1 : ℝ))
    have hnorm : (Pi.single a (1 : ℝ)+Pi.single b (1 : ℝ)) ⬝ᵥ
        (Pi.single a (1 : ℝ)+Pi.single b (1 : ℝ))=(2 : ℝ) := by
      norm_num [dotProduct,Pi.single_apply,mul_add,Finset.sum_add_distrib,hab,Ne.symm hab]
    rw [hnorm] at hh
    simp only [Matrix.mulVec_add,dotProduct_add,add_dotProduct,single_dot_matrix_single] at hh
    rw [hdiag a,hdiag b] at hh
    linarith only [hh,hA.apply a b]
  refine ⟨c,?_⟩
  ext a b
  by_cases hab : a=b
  · subst b
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,hdiag]
  · simp only [Matrix.smul_apply,Matrix.one_apply_ne hab,smul_eq_mul,mul_zero,hoff a b hab]

theorem integral_conjugate_entry {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {d : ℕ} (U : Rotation d) (Q : X → Mat d)
    (hQ : ∀ a b,Integrable (fun x => Q x a b) ν) (a b : Fin d) :
    (∫ x,conjugate U (Q x) a b ∂ν)=
      conjugate U (fun i j => ∫ x,Q x i j ∂ν) a b := by
  let M : Mat d := fun i j => ∫ x,Q x i j ∂ν
  change (∫ x,conjugate U (Q x) a b ∂ν)=conjugate U M a b
  simp only [conjugate,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [integral_mul_const,integral_const_mul]
    · intro k _
      exact ((hQ k j).const_mul _).mul_const _
  · intro j _
    exact integrable_finsetSum _ (fun k _ => ((hQ k j).const_mul _).mul_const _)

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

open Matrix MeasureTheory
open scoped BigOperators Classical

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

theorem frob_eq_sum_column_energy {d : ℕ} (A : Mat d) :
    frobInner A A=∑ j : Fin d,
      (A*ᵥPi.single j (1 : ℝ)) ⬝ᵥ (A*ᵥPi.single j (1 : ℝ)) := by
  simp only [Matrix.mulVec_single_one,Matrix.col_apply,dotProduct,frobInner_eq_sum]
  exact Finset.sum_comm

theorem trace_square_product_eq_column_energy {d : ℕ} {G D : Mat d}
    (hG : G.IsSymm) (hD : D.IsSymm) :
    (G^2*D^2).trace=∑j : Fin d,
      (D*ᵥ(G*ᵥPi.single j (1 : ℝ))) ⬝ᵥ (D*ᵥ(G*ᵥPi.single j (1 : ℝ))) := by
  have he : (G^2*D^2).trace=frobInner (D*G) (D*G) := by
    rw [frob_product_eq_trace_squares hD hG,Matrix.trace_mul_comm]
  rw [he,frob_eq_sum_column_energy]
  simp only [Matrix.mulVec_mulVec]

theorem integral_cross_trace_le_of_directional
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (G : Mat d) (D : Ω → Mat d)
    (hG : G.IsSymm) (hD : ∀ z,(D z).IsSymm)
    (hm : ∀ a b,Measurable (fun z => D z a b))
    (KG KD : ℝ) (hKG : 0 ≤ KG) (hKD : 0 ≤ KD)
    (hGb : ∀ a b,|G a b| ≤ KG) (hDb : ∀ z a b,|D z a b| ≤ KD)
    (t : ℝ)
    (hdir : ∀ x : Fin d → ℝ,
      (∫ z,(D z*ᵥx) ⬝ᵥ (D z*ᵥx) ∂μ) ≤ t*(x ⬝ᵥx)) :
    (∫ z,(G^2*D z^2).trace ∂μ) ≤ t*frobInner G G := by
  have hint (j : Fin d) : Integrable
      (fun z => (D z*ᵥ(G*ᵥPi.single j (1 : ℝ))) ⬝ᵥ
        (D z*ᵥ(G*ᵥPi.single j (1 : ℝ)))) μ := by
    simp only [Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec_single_one,Matrix.col_apply,dotProduct]
    apply integrable_finsetSum
    intro a _
    have hmprod : Measurable (fun z => (D z*G) a j) := by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_fun_sum _ (fun b _ => (hm a b).mul_const _)
    simpa only [pow_two] using integrable_bounded_sq (μ:=μ) hmprod
      (fun z => matrix_mul_abs_le (hDb z) hGb hKD hKG a j)
  calc
    _ = ∫ z,∑j : Fin d,
        (D z*ᵥ(G*ᵥPi.single j (1 : ℝ))) ⬝ᵥ
          (D z*ᵥ(G*ᵥPi.single j (1 : ℝ))) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (fun z =>
        trace_square_product_eq_column_energy hG (hD z)))
    _ = ∑j : Fin d,∫ z,
        (D z*ᵥ(G*ᵥPi.single j (1 : ℝ))) ⬝ᵥ
          (D z*ᵥ(G*ᵥPi.single j (1 : ℝ))) ∂μ := integral_finsetSum _ (fun j _ => hint j)
    _ ≤ ∑j : Fin d,t*((G*ᵥPi.single j (1 : ℝ)) ⬝ᵥ (G*ᵥPi.single j (1 : ℝ))) :=
      Finset.sum_le_sum (fun j _ => hdir _)
    _ = _ := by rw [←Finset.mul_sum,←frob_eq_sum_column_energy]

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

theorem trace_four_le_frob_sq {d : ℕ} {A : Mat d} (hA : A.IsSymm) :
    (A^4).trace≤(frobInner A A)^2 := by
  have hH:=isHermitian_iff_isSymm.mpr hA
  have he : frobInner A A=(A^2).trace := by rw [frobInner,hA.eq,pow_two]
  rw [he,trace_pow_eq_sum_eigenvalues hH 4,trace_pow_eq_sum_eigenvalues hH 2]
  simpa only [←pow_mul] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s:=Finset.univ) (f:=fun i=>hH.eigenvalues i^2) (fun i _=>sq_nonneg _)

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance
