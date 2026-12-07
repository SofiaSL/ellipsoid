import refactor.graph_matrices.moments

/-!
# Powers of `d` and the dimension exponent

The expected total value of a shape is exactly (`Shape.integral_value`, `edgeMoment_eq_pairings`)

`(m)_{|S|} · (d)_{|C|} · ∏_{a,b} #Pairings(a,b) · d^(−⌊Σ deg(a,b) / 2⌋)`.

When `m ≍ d²`, a sample vertex is worth `d²`, a coordinate vertex `d`, and an edge of total Hermite
degree `k` costs `d^(−k/2)`. This file records:

* `Shape.totalDegree`, the sum of all Hermite degrees, and `Shape.dimensionExponent`,
  `2|S| + |C| − totalDegree/2`, the power of `d` of a shape at `m ≍ d²`. The **deficit** of a shape
  in a family is the leading exponent of the family minus this one;
* `Shape.pairingCount`, the product of the Wick counts of the edges, and the crude bound
  `card_pairing_le`;
* `Shape.integral_value_le`: `E[value] ≤ pairingCount · m^{|S|} · d^{|C|} · ∏ d^(−⌊k/2⌋)`;
* `Shape.integral_value_le_rpow`: with `m ≤ γ d²` and every edge of even total degree, the bound
  `pairingCount · γ^{|S|} · d^{dimensionExponent}`.
-/

open MeasureTheory
open scoped BigOperators

namespace EllipsoidFitting.GraphMatrix

/-- A crude bound on the number of colored pairings of a finite slot set. -/
theorem card_pairing_le {α ι : Type*} [Fintype α] [DecidableEq α] (color : α → ι) :
    Nat.card (Graph.Wick.Pairing color) ≤ (Fintype.card α).factorial := by
  rw [← Fintype.card_perm]
  have h : Function.Injective (fun p : Graph.Wick.Pairing color => p.val) := Subtype.val_injective
  have := Nat.card_le_card_of_injective _ h
  simpa [Nat.card_eq_fintype_card] using this

namespace Shape

variable (τ : Shape) {m d : ℕ}

/-- The total Hermite degree of a shape. -/
def totalDegree : ℕ := ∑ a, ∑ b, (τ.deg a b).sum

/-- The power of `d` of a shape when `m ≍ d²`: `2|S| + |C| − totalDegree/2`. -/
def dimensionExponent : ℚ := 2 * Fintype.card τ.S + Fintype.card τ.C - (τ.totalDegree : ℚ) / 2

/-- The Wick count of an edge: the number of pairings of its Hermite slots with no pair inside one
factor, for a fixed listing of its degrees. -/
noncomputable def edgePairingCount (M : Multiset ℕ) : ℕ :=
  Nat.card (Graph.Wick.Pairing (fun s : Slots M.toList => s.1))

theorem edgeMoment_eq (d : ℕ) (M : Multiset ℕ) :
    edgeMoment d M = (edgePairingCount M : ℝ) * (d : ℝ)⁻¹ ^ (M.sum / 2) := by
  have h := edgeMoment_eq_pairings d M.toList
  rw [Multiset.coe_toList] at h
  rw [h, edgePairingCount, ← Multiset.sum_toList]

/-- The product of the Wick counts of all edges. -/
noncomputable def pairingCount : ℕ := ∏ a, ∏ b, edgePairingCount (τ.deg a b)

theorem edgeMomentProduct_eq (d : ℕ) :
    τ.edgeMomentProduct d =
      (τ.pairingCount : ℝ) * ∏ a, ∏ b, (d : ℝ)⁻¹ ^ ((τ.deg a b).sum / 2) := by
  simp only [edgeMomentProduct, edgeMoment_eq, pairingCount, Nat.cast_prod, ← Finset.prod_mul_distrib]

/-- **Power counting.** -/
theorem integral_value_le :
    (∫ v, τ.value v ∂gaussianSample d m) ≤
      (τ.pairingCount : ℝ) * (m : ℝ) ^ Fintype.card τ.S * (d : ℝ) ^ Fintype.card τ.C *
        ∏ a, ∏ b, (d : ℝ)⁻¹ ^ ((τ.deg a b).sum / 2) := by
  rw [integral_value, edgeMomentProduct_eq]
  have hP : 0 ≤ ∏ a, ∏ b, (d : ℝ)⁻¹ ^ ((τ.deg a b).sum / 2) := by positivity
  have hm : (m.descFactorial (Fintype.card τ.S) : ℝ) ≤ (m : ℝ) ^ Fintype.card τ.S := by
    exact_mod_cast Nat.descFactorial_le_pow m _
  have hd : (d.descFactorial (Fintype.card τ.C) : ℝ) ≤ (d : ℝ) ^ Fintype.card τ.C := by
    exact_mod_cast Nat.descFactorial_le_pow d _
  calc (m.descFactorial (Fintype.card τ.S) : ℝ) * (d.descFactorial (Fintype.card τ.C) : ℝ) *
        ((τ.pairingCount : ℝ) * ∏ a, ∏ b, (d : ℝ)⁻¹ ^ ((τ.deg a b).sum / 2))
      ≤ (m : ℝ) ^ Fintype.card τ.S * (d : ℝ) ^ Fintype.card τ.C *
        ((τ.pairingCount : ℝ) * ∏ a, ∏ b, (d : ℝ)⁻¹ ^ ((τ.deg a b).sum / 2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hm hd (by positivity) (by positivity)
    _ = _ := by ring

/-- When every edge has even total degree, the edge factors combine into `d^(−totalDegree/2)`. -/
theorem prod_edge_factors_of_even (hd : 0 < d) (heven : ∀ a b, Even (τ.deg a b).sum) :
    (∏ a, ∏ b, (d : ℝ)⁻¹ ^ ((τ.deg a b).sum / 2)) = (d : ℝ) ^ (-((τ.totalDegree : ℝ) / 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hterm : ∀ a b, (d : ℝ)⁻¹ ^ ((τ.deg a b).sum / 2) =
      (d : ℝ) ^ (-(((τ.deg a b).sum : ℝ) / 2)) := by
    intro a b
    obtain ⟨k, hk⟩ := heven a b
    rw [hk, show (k + k) / 2 = k by omega, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le]
    congr 1
    push_cast
    ring
  simp_rw [hterm, ← Real.rpow_sum_of_pos hd0]
  congr 1
  simp only [totalDegree, Nat.cast_sum, Finset.sum_div, Finset.sum_neg_distrib]

/-- **Power counting at `m ≤ γ d²`.** -/
theorem integral_value_le_rpow (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hm : (m : ℝ) ≤ γ * (d : ℝ) ^ 2)
    (heven : ∀ a b, Even (τ.deg a b).sum) :
    (∫ v, τ.value v ∂gaussianSample d m) ≤
      (τ.pairingCount : ℝ) * γ ^ Fintype.card τ.S * (d : ℝ) ^ (τ.dimensionExponent : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine (τ.integral_value_le).trans ?_
  rw [prod_edge_factors_of_even τ hd heven]
  have hpow : (m : ℝ) ^ Fintype.card τ.S ≤ (γ * (d : ℝ) ^ 2) ^ Fintype.card τ.S :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hm _
  calc (τ.pairingCount : ℝ) * (m : ℝ) ^ Fintype.card τ.S * (d : ℝ) ^ Fintype.card τ.C *
        (d : ℝ) ^ (-((τ.totalDegree : ℝ) / 2))
      ≤ (τ.pairingCount : ℝ) * (γ * (d : ℝ) ^ 2) ^ Fintype.card τ.S * (d : ℝ) ^ Fintype.card τ.C *
        (d : ℝ) ^ (-((τ.totalDegree : ℝ) / 2)) := by gcongr
    _ = (τ.pairingCount : ℝ) * γ ^ Fintype.card τ.S * (d : ℝ) ^ (τ.dimensionExponent : ℝ) := by
      rw [mul_pow, ← pow_mul]
      simp only [← Real.rpow_natCast]
      rw [show (τ.dimensionExponent : ℝ) = ((2 * Fintype.card τ.S : ℕ) : ℝ) + (Fintype.card τ.C : ℝ) +
          (-((τ.totalDegree : ℝ) / 2)) by
        simp only [dimensionExponent]; push_cast; ring]
      rw [Real.rpow_add hd0, Real.rpow_add hd0]
      ring

end Shape

end EllipsoidFitting.GraphMatrix
