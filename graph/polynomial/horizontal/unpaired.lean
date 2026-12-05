import graph.polynomial.horizontal.profile_asymptotics
import graph.polynomial.horizontal.native_moment
import graph.reference.oriented_marked_aggregation
import graph.vertical.tail_variance
import graph.counting
import graph.variance.seminorm
import Mathlib.Algebra.Order.Chebyshev
import graph.orbit_equality
import graph.variance.classes
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import graph.coefficient_contraction
import graph.block.peak_existence
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry
import graph.overlap.rough_count
import graph.trace.overlap
import graph.exact_covariance
import graph.adjacent.deletion
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn
import graph.gaussian.fourier
import graph.polynomial.horizontal.chain_pairs
import quantitative.polynomial
import graph.polynomial.collision.critical_fourth
import graph.supported_wick_deficit_partition

/-!
# Unpaired

The full horizontal collision fourth moment at polynomial tree cost
-/

/-! ## `full_fourth` -/

section

/-! # The full horizontal collision fourth moment at polynomial tree cost -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  ActualMixedCollision HorizontalChainMoments HorizontalJoin

/-- A geometric bound on any selection of physical deficit strata controls the
absolute Wick mass of exactly those strata. -/
theorem native_fourth_filtered_of_strata {d m n : ℕ} (hd : 1 ≤ d) (f : DerivationTree →₀ ℝ)
    (P : ℕ → Prop) {A : ℝ} (hA : 0 ≤ A)
    (hstrata : ∀ (C : Fin 4 → Bool) (z : ℕ), 2 ≤ z → P z →
      16*16^(12*z+36)*(∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
        @ite ℝ (nativeSectorDeficit l=z ∧ NativeSectorLive l) (Classical.propDecidable _) (sectorWeight l) 0) ≤ A*(1/2:ℝ)^(z-2)) :
    (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)), if P (dimensionDeficit X.trees X.pattern).toNat then |collisionFourthTerm d m C X| else 0) ≤
      2*A := by
  let I := SupportedOriginalWickInput f (4*(n+2))
  let D (X : I) := (dimensionDeficit X.trees X.pattern).toNat
  let Z := (Finset.univ.image D).filter fun z => 2 ≤ z ∧ P z
  have hper (C : Fin 4 → Bool) : 16*(∑ X : I, if P (D X) then |collisionFourthTerm d m C X| else 0) ≤ 2*A := by
    let wt (X : I) := |collisionFourthTerm d m C X|
    let part (z : ℕ) := ∑ X : I, if D X=z then wt X else 0
    have hsum : (∑ z ∈ Z, part z) = ∑ X : I, if P (D X) then wt X else 0 := by
      dsimp only [part]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro X _
      by_cases h : collisionFourthTerm d m C X=0
      · simp [wt,h]
      · by_cases hp : P (D X)
        · have hz := collisionFourthTerm_deficit hd C X h
          have hmem : D X ∈ Z := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨X,Finset.mem_univ X,rfl⟩,⟨by dsimp only [D]; omega,hp⟩⟩
          simp [hmem,hp]
        · have hmem : D X ∉ Z := fun h => hp (Finset.mem_filter.mp h).2.2
          simp [hmem,hp]
    change 16*(∑ X : I, if P (D X) then wt X else 0) ≤ _
    rw [←hsum,Finset.mul_sum]
    apply finite_low_excess_mass_le hA 2 Z (fun _ hz => (Finset.mem_filter.mp hz).2.1)
    intro z hz
    let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
    let good (l : L) := nativeSectorDeficit l=z ∧ NativeSectorLive l
    have hstr := hstrata C z (Finset.mem_filter.mp hz).2.1 (Finset.mem_filter.mp hz).2.2
    have he : (∑ l : L, if good l then nativeSectorMass l else 0) =
        16^(12*z+36)*∑ l : L, @ite ℝ (good l) (Classical.propDecidable _) (sectorWeight l) 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : good l
      · simp only [hl,ite_true,nativeSectorMass,hl.1,sectorWeight]
      · simp [hl]
    have raw : part z ≤ ∑ l : L, if good l then nativeSectorMass l else 0 := by
      convert collisionFourthTerm_sum_abs_le_native_sector (f:=f) (n:=n) (m:=m) hd C (fun t => t=z) using 1
      · apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
        intro X _
        split <;> rfl
      · apply Finset.sum_congr rfl
        intro l _
        split <;> rfl
    rw [he] at raw
    exact (mul_le_mul_of_nonneg_left raw (by norm_num : (0:ℝ)≤16)).trans (by simpa only [mul_assoc] using hstr)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun C _ => hper C)
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hc : Fintype.card (Fin 4 → Bool) = 16 := by simp
  rw [hc] at h
  change _ ≤ 2*A
  norm_num only [Nat.cast_ofNat] at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<16)).mp h

/-- A bound for each physical deficit stratum controls the full Wick expansion at
one level. The scale `A` can depend on the degree, word length, and dimension. -/
theorem native_fourth_of_strata {d m n : ℕ} (hd : 1 ≤ d) (f : DerivationTree →₀ ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (hstrata : ∀ (C : Fin 4 → Bool) (z : ℕ), 2 ≤ z →
      16*16^(12*z+36)*(∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
        @ite ℝ (nativeSectorDeficit l=z ∧ NativeSectorLive l) (Classical.propDecidable _) (sectorWeight l) 0) ≤ A*(1/2:ℝ)^(z-2)) :
    (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)), |collisionFourthTerm d m C X|) ≤
      2*A := by
  simpa only [ite_true] using native_fourth_filtered_of_strata hd f (fun _ => True) hA (fun C z hz _ => hstrata C z hz)

end EllipsoidFitting.Graph.HorizontalPins

end
