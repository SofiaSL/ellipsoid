import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Complex.ExponentialBounds
import graph.unrestricted_wick_pairing_count
import graph.proper.correction
import graph.coefficient_bounds

/-!
# Low

Finite deficit strata sum with an absolute geometric factor
-/

/-! ## `excess_marked_finite_sum` -/

section

/-! # Finite deficit strata sum with an absolute geometric factor -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem finite_half_geometric_sum_le_two (n : ℕ) :
    (∑ e ∈ Finset.range n, (1/2 : ℝ)^e) ≤ 2 := by
  have hformula : ∀ n : ℕ, (∑ e ∈ Finset.range n, (1/2 : ℝ)^e) =
      2*(1-(1/2 : ℝ)^n) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  rw [hformula]
  have hh := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) n
  linarith

/-- Subtracting the mandatory q deficit is injective on genuine strata.
An arbitrary finite collection of those strata costs geometric mass at most2. -/
theorem finite_excess_geometric_sum_le_two (q : ℕ) (F : Finset ℕ)
    (hF : ∀ δ ∈ F, q ≤ δ) :
    (∑ δ ∈ F, (1/2 : ℝ)^(δ-q)) ≤ 2 := by
  let N := (∑ n ∈ F, n)+1
  have hsub : F.image (fun δ => δ-q) ⊆ Finset.range N := by
    intro e he
    obtain ⟨δ,hδ,rfl⟩ := Finset.mem_image.mp he
    have hle : δ ≤ ∑ n ∈ F, n :=
      Finset.single_le_sum (fun n _ => Nat.zero_le n) hδ
    apply Finset.mem_range.mpr
    dsimp only [N]
    omega
  have hsum : (∑ e ∈ F.image (fun δ => δ-q), (1/2 : ℝ)^e) =
      (∑ δ ∈ F, (1/2 : ℝ)^(δ-q)) := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    have hqa := hF a ha
    have hqb := hF b hb
    change a-q = b-q at hab
    omega
  rw [←hsum]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (finite_half_geometric_sum_le_two N)

/-- A pointwise actual low-excess bound therefore sums over all its
finite deficit strata with a factor2, independently of the stratum cutoff. -/
theorem finite_low_excess_mass_le {A : ℝ} (hA : 0 ≤ A) (q : ℕ)
    (F : Finset ℕ) (hF : ∀ δ ∈ F, q ≤ δ) (mass : ℕ → ℝ)
    (hbound : ∀ δ ∈ F, mass δ ≤ A*(1/2 : ℝ)^(δ-q)) :
    (∑ δ ∈ F, mass δ) ≤ 2*A := by
  calc
    _ ≤ ∑ δ ∈ F, A*(1/2 : ℝ)^(δ-q) := Finset.sum_le_sum (fun δ hδ => hbound δ hδ)
    _ = A*∑ δ ∈ F, (1/2 : ℝ)^(δ-q) := (Finset.mul_sum _ _ _).symm
    _ ≤ A*2 := mul_le_mul_of_nonneg_left (finite_excess_geometric_sum_le_two q F hF) hA
    _ = _ := by ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
