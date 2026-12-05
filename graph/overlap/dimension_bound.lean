import graph.block.appearances
import random_matrix.hermite_wick
import graph.dimension_deficit

/-!
# Dimension bound

Wick contraction counts and exact dimension homogeneity
-/

/-! ## `homogeneity` -/

section

/-!
# Wick contraction counts and exact dimension homogeneity

Each coordinate class contributes its finite colored Wick pairing count and
one factor `d⁻¹` per contracted pair. A nonzero pairing count forces the
coordinate slot count to be even. For encoded cactus blocks the total slot
count is exactly four times the sum of their costs, so every overlap moment
has the same dimension exponent, independently of its overlap partition.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.Wick

private theorem pairing_card_even_aux {ι : Type*} (N : ℕ) :
    ∀ (α : Type*) [Fintype α], Fintype.card α = N →
      ∀ (color : α → ι), Pairing color → Even N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro α _ hcard color p
    by_cases hz : N = 0
    · simp [hz]
    have hpos : 0 < Fintype.card α := by omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
    let b := p.val a
    have hab : a ≠ b := by
      intro he
      exact p.property.2 a (congrArg color he.symm)
    have htwo : 2 ≤ Fintype.card α := by
      have h := Finset.one_lt_card.mpr
        ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, hab⟩
      have hlt : 1 < Fintype.card α := by simpa only [Finset.card_univ] using h
      omega
    have hlt : Fintype.card (Remaining a b) < N := by
      rw [card_remaining hab, hcard]
      omega
    have heven := ih _ hlt (Remaining a b) rfl (fun x => color x)
      (remove p (show p.val a = b from rfl))
    obtain ⟨r, hr⟩ := heven
    rw [card_remaining hab, hcard] at hr
    refine ⟨r + 1, ?_⟩
    omega

/-- A colored Wick pairing is a fixed-point-free involution, so its slot set
has even cardinality. This is a combinatorial statement, with no Gaussian
or nonzero-moment assumption. -/
theorem pairing_card_even {α ι : Type*} [Fintype α] {color : α → ι}
    (p : Pairing color) : Even (Fintype.card α) :=
  pairing_card_even_aux (Fintype.card α) α rfl color p

end EllipsoidFitting.Graph.Wick

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

abbrev OverlapIncidence {k : ℕ} (τ : Fin k → BipartiteShape) :=
  Σ i : Fin k, Fin (τ i).squares × Fin (τ i).circles

abbrev OverlapCoordinate {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) := Quotient p.square × Quotient p.circle

def overlapCoordinateOf {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (a : OverlapIncidence τ) : OverlapCoordinate p :=
  (Quotient.mk p.square ⟨a.1, a.2.1⟩, Quotient.mk p.circle ⟨a.1, a.2.2⟩)

/-- Hermite degree of an incidence in one coordinate class, including zero
for every incidence belonging to another class. -/
noncomputable def overlapCoordinateDegree {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) (a : OverlapIncidence τ) : ℕ :=
  if overlapCoordinateOf p a = q then (τ a.1).index a.2.1 a.2.2 else 0

noncomputable def overlapCoordinateTotal {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) : ℕ :=
  ∑ a : OverlapIncidence τ, overlapCoordinateDegree p q a

/-- The natural count of all legal Wick contractions within one coordinate
class. Slots within the same original Hermite factor cannot pair. -/
noncomputable def overlapCoordinateContractions {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) : ℕ :=
  Nat.card (Wick.Pairing (fun s : Σ a : OverlapIncidence τ,
    Fin (overlapCoordinateDegree p q a) => s.1))

/-- Coordinate-wise Wick contractions are chosen independently. -/
noncomputable def overlapContractionCount {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : ℕ :=
  ∏ q : OverlapCoordinate p, overlapCoordinateContractions p q

theorem overlapCoordinateMoment_eq_contractions {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) :
    overlapCoordinateMoment d p q.1 q.2 =
      (overlapCoordinateContractions p q : ℝ) * (d : ℝ)⁻¹ ^ (overlapCoordinateTotal p q / 2) := by
  rcases q with ⟨s, c⟩
  calc
    _ = ∫ x : ℝ, ∏ a : OverlapIncidence τ,
        (sampleHermite d (overlapCoordinateDegree p (s, c) a)).eval x
        ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
      simp only [overlapCoordinateMoment, overlapCoordinateDegree, overlapCoordinateOf,
        Fintype.prod_sigma, Fintype.prod_prod_type, Prod.mk.injEq, apply_ite,
        sampleHermite_zero, eval_one]
    _ = _ := Wick.hermite_product_wick_expansion_fintype d (overlapCoordinateDegree p (s, c))

/-- Nonzero contraction count forces an even number of slots in that
coordinate; no parity hypothesis is imposed on the overlap pattern. -/
theorem overlapCoordinateTotal_even_of_contractions_ne_zero
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (q : OverlapCoordinate p) (h : overlapCoordinateContractions p q ≠ 0) :
    Even (overlapCoordinateTotal p q) := by
  obtain ⟨P⟩ := (Nat.card_ne_zero.mp h).1
  have he := Wick.pairing_card_even P
  simpa only [overlapCoordinateTotal, Fintype.card_sigma, Fintype.card_fin] using he

/-- Exact factorization before collapsing the half-degrees. This also covers
odd coordinate totals, whose contraction count is zero. -/
theorem overlapMoment_eq_contraction_product {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) :
    overlapMoment d p = (overlapContractionCount p : ℝ) *
      (d : ℝ)⁻¹ ^ (∑ q : OverlapCoordinate p, overlapCoordinateTotal p q / 2) := by
  calc
    _ = ∏ q : OverlapCoordinate p, overlapCoordinateMoment d p q.1 q.2 := by
      simp only [overlapMoment, overlapCoordinateMoment, Fintype.prod_prod_type]
    _ = ∏ q : OverlapCoordinate p, (overlapCoordinateContractions p q : ℝ) *
        (d : ℝ)⁻¹ ^ (overlapCoordinateTotal p q / 2) := by
      apply Finset.prod_congr rfl
      intro q _
      exact overlapCoordinateMoment_eq_contractions d p q
    _ = (∏ q : OverlapCoordinate p, (overlapCoordinateContractions p q : ℝ)) *
        (∏ q : OverlapCoordinate p, (d : ℝ)⁻¹ ^ (overlapCoordinateTotal p q / 2)) :=
      Finset.prod_mul_distrib
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      simp only [overlapContractionCount, Nat.cast_prod]

theorem overlapCoordinateTotal_even_of_count_ne_zero
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (h : overlapContractionCount p ≠ 0) (q : OverlapCoordinate p) :
    Even (overlapCoordinateTotal p q) := by
  have hc : overlapCoordinateContractions p q ≠ 0 :=
    Finset.prod_ne_zero_iff.mp h q (Finset.mem_univ q)
  exact overlapCoordinateTotal_even_of_contractions_ne_zero p q hc

/-- Summing coordinate degrees counts every original Fourier incidence once. -/
theorem sum_overlapCoordinateTotal {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    (∑ q : OverlapCoordinate p, overlapCoordinateTotal p q) =
      ∑ i, ∑ b : Fin (τ i).squares, ∑ e : Fin (τ i).circles, (τ i).index b e := by
  unfold overlapCoordinateTotal overlapCoordinateDegree
  rw [Finset.sum_comm]
  calc
    _ = ∑ a : OverlapIncidence τ, (τ a.1).index a.2.1 a.2.2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (overlapCoordinateOf p a)]
      · simp
      · intro q hq hne
        simp [hne.symm]
      · simp
    _ = _ := by rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type]

/-- An encoded block of cost `K` has total Hermite degree `4K`. -/
theorem sum_overlapCoordinateTotal_encoded {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    (∑ q : OverlapCoordinate p, overlapCoordinateTotal p q) = 4 * ∑ i, (ts i).cost := by
  rw [sum_overlapCoordinateTotal]
  simp_rw [Cactus.encode_fourierDegree_eq]
  exact (Finset.mul_sum _ _ _).symm

/-- Every encoded overlap has the exact inverse-dimension power `d⁻²ᴷ`,
where `K` is total block cost. Odd coordinate classes vanish automatically. -/
theorem overlapMoment_encoded_eq_contractionCount {k : ℕ} (ts : Fin k → DerivationTree)
    (d : ℕ) (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    overlapMoment d p = (overlapContractionCount p : ℝ) *
      (d : ℝ)⁻¹ ^ (2 * ∑ i, (ts i).cost) := by
  rw [overlapMoment_eq_contraction_product]
  by_cases hz : overlapContractionCount p = 0
  · simp [hz]
  · have hdiv : (∑ q : OverlapCoordinate p, overlapCoordinateTotal p q / 2) =
        (∑ q : OverlapCoordinate p, overlapCoordinateTotal p q) / 2 :=
      (Nat.sum_div (s := Finset.univ) (f := overlapCoordinateTotal p) (n := 2)
        (fun q _ => (overlapCoordinateTotal_even_of_count_ne_zero p hz q).two_dvd)).symm
    have hexp : (∑ q : OverlapCoordinate p, overlapCoordinateTotal p q / 2) =
        2 * ∑ i, (ts i).cost := by
      rw [hdiv, sum_overlapCoordinateTotal_encoded ts p]
      omega
    rw [hexp]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
