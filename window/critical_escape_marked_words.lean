import window.critical_recovered_escape
import window.critical_remainder_first_mean

/-! # Long trees in every copy of the signed escape remainder

The difference between the original and cost-truncated collision at each
positive location is the signed sum of the original words containing a
tree above the cutoff. Its fourth trace keeps precisely the Wick summands
with such a tree in each of the four copies. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalChainMoments VerticalTailVariance ShortCollision

private noncomputable def treeSector {n d m : ℕ} (w : Fin (n+2) → DerivationTree)
    (b : Bool) (v : Fin m → Fin d → ℝ) : Mat d :=
  headCollisionSectorMatrix (Cactus.encode (w 0)) (fun j => Cactus.encode (w j.succ)) b v

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private theorem weighted_fourth {ι : Type*} (I : Finset ι) (x b : ι → ℝ)
    (hb : ∀ i ∈ I, 0 < b i) :
    (∑ i ∈ I,x i)^4 ≤ (∑ i ∈ I,b i)^3 * ∑ i ∈ I, (x i)^4/(b i)^3 := by
  let y := fun i => (x i)^2 / b i
  let z := fun i => (x i)^4 / (b i)^3
  have hb' i hi := (hb i hi).le
  have hsq := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I hb'
    (fun i hi => show 0 ≤ y i from div_nonneg (sq_nonneg _) (hb' i hi))
    (fun i hi => show (x i)^2 ≤ b i * y i by dsimp [y]; field_simp [(hb i hi).ne']; rfl)
  have hsq' := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I hb'
    (fun i hi => show 0 ≤ z i from div_nonneg (by positivity) (pow_nonneg (hb' i hi) _))
    (fun i hi => show (y i)^2 ≤ b i * z i by dsimp [y,z]; field_simp [(hb i hi).ne']; ring_nf; rfl)
  calc
    (∑ i ∈ I,x i)^4 = ((∑ i ∈ I,x i)^2)^2 := by ring
    _ ≤ ((∑ i ∈ I,b i)*(∑ i ∈ I,y i))^2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hsq' (sq_nonneg _)).trans_eq (by dsimp [z]; ring)

/-- A weighted fourth-moment argument on one sample. Each nonnegative
observable may have a different fourth-root budget and an integrable
majorant for its fourth power. -/
theorem gaussian_fourth_budget_failure {d m : ℕ} (I : Finset ℕ)
    (X Z : ℕ → (Fin m → Fin d → ℝ) → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (b : ℕ → ℝ)
    (hb : ∀ s ∈ I, 0 < b s) (hX : ∀ s ∈ I, ∀ v, 0 ≤ X s v)
    (hXZ : ∀ s ∈ I, ∀ v, (X s v)^4 ≤ Z s v)
    (hi : ∀ s ∈ I, Integrable (Z s) (gaussianSample d m))
    (hD : ∀ s ∈ I, (∫ v, Z s v ∂gaussianSample d m) ≤ (b s)^4) :
    gaussianSample d m {v | ¬(∑ s ∈ I, X s v) ≤ ρ} ≤
      ENNReal.ofReal (((∑ s ∈ I, b s)/ρ)^4) := by
  let μ := gaussianSample d m
  let B := ∑ s ∈ I,b s
  let Y := fun v => B^3 * ∑ s ∈ I, Z s v / (b s)^3
  have hB : 0 ≤ B := Finset.sum_nonneg fun s hs => (hb s hs).le
  have hpoint (v) : (∑ s ∈ I, X s v)^4 ≤ Y v :=
    (weighted_fourth I (fun s => X s v) b hb).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun s hs => div_le_div_of_nonneg_right
        (hXZ s hs v) (pow_nonneg (hb s hs).le _)) (pow_nonneg hB _))
  have hInt : Integrable Y μ := (integrable_finsetSum I fun s hs => (hi s hs).div_const _).const_mul _
  have hE : (∫ v,Y v ∂μ) ≤ B^4 := by
    dsimp only [Y]
    rw [integral_const_mul,integral_finsetSum I (fun s hs => (hi s hs).div_const _)]
    rw [show B^4 = B^3*B by ring]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB 3)
    apply Finset.sum_le_sum
    intro s hs
    rw [integral_div]
    apply (div_le_iff₀ (pow_pos (hb s hs) _)).mpr
    exact (hD s hs).trans_eq (by ring)
  apply (measure_mono (t:={v | ρ^4 ≤ Y v}) ?_).trans
  · have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun v => (pow_nonneg (Finset.sum_nonneg fun s hs => hX s hs v) 4).trans (hpoint v)) hInt (ρ^4)
    rw [←ofReal_measureReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    exact ((le_div_iff₀' (pow_pos hρ 4)).mpr (hmarkov.trans hE)).trans_eq (div_pow B ρ 4).symm
  · intro v hv
    exact (pow_le_pow_left₀ hρ.le (le_of_lt (lt_of_not_ge hv)) 4).trans (hpoint v)

/-- A summable family of fourth-root budgets controls the norm sum of
matrix-valued functions of a common Gaussian sample. -/
theorem gaussian_trace_escape_failure {d m : ℕ} (J : ℕ)
    (X : ℕ → (Fin m → Fin d → ℝ) → Mat d) {ρ : ℝ} (hρ : 0 < ρ) (b : ℕ → ℝ)
    (hb : ∀ s ∈ Finset.Ico 2 J, 0 < b s)
    (hi : ∀ s ∈ Finset.Ico 2 J, Integrable (fun v => ((X s v*(X s v).transpose)^2).trace) (gaussianSample d m))
    (hD : ∀ s ∈ Finset.Ico 2 J, (∫ v, ((X s v*(X s v).transpose)^2).trace ∂gaussianSample d m) ≤ (b s)^4) :
    gaussianSample d m {v | ¬(∑ s ∈ Finset.Ico 2 J, ‖X s v‖) ≤ ρ} ≤
      ENNReal.ofReal (((∑ s ∈ Finset.Ico 2 J,b s)/ρ)^4) := by
  apply gaussian_fourth_budget_failure _ (fun s v => ‖X s v‖)
    (fun s v => ((X s v*(X s v).transpose)^2).trace) hρ b hb
    (fun _ _ _ => norm_nonneg _) _ hi hD
  exact fun s _ v => norm_four_mul_le_trace_mul_transpose (X s v) (q:=1) (by decide)

end EllipsoidFitting.Window.ProfileEscape
