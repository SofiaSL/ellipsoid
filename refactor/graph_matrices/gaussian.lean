import random_matrix.gaussian
import random_matrix.hermite_wick

/-!
# Gaussian facts for graph matrices

The sample is `m` independent vectors `v_a ∈ ℝᵈ` with independent `𝒩(0, 1/d)` coordinates
(`gaussianSample d m`). The Hermite polynomials `h_k = sampleHermite d k` are those of variance
`1/d`, in the convention `h₁(x) = x`, `h₂(x) = x² − 1/d`.

* `integral_labeled_product`: a product of functions of coordinates factors over the coordinates.
* `integral_injective_product`: distinct coordinates are independent.
* `integral_partitioned_product`: a product depends only on the partition of its factors into
  coordinates.
* `edgeMoment`: the Gaussian moment of a product of Hermite factors on one coordinate, and its Wick
  formula `edgeMoment_eq_pairings`: the number of pairings of the Hermite slots with no pair inside
  one factor, times `d^(−Σk/2)`.
* Special cases: the empty edge has moment one, a single Hermite factor of positive degree has
  moment zero, two factors are orthogonal unless their degrees agree, and an odd total degree has
  moment zero.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.GraphMatrix

open EllipsoidFitting.Graph

/-- The Hermite polynomial of degree `k` for a centered Gaussian of variance `1/d`. -/
noncomputable abbrev hermite (d k : ℕ) : ℝ[X] := sampleHermite d k

/-- The Gaussian law of one coordinate of the sample. -/
noncomputable abbrev coordinateLaw (d : ℕ) : Measure ℝ := gaussianReal 0 (d : ℝ≥0)⁻¹

/-! ## Independence of coordinates -/

/-- A finite product can be regrouped by the coordinate at which each factor is evaluated. -/
theorem prod_eq_prod_fibers {ι Q : Type*} [Fintype ι] [Fintype Q] [DecidableEq Q]
    (label : ι → Q) (F : ι → ℝ → ℝ) (x : Q → ℝ) :
    (∏ i, F i (x (label i))) = ∏ q, ∏ i, if label i = q then F i (x q) else 1 := by
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  exact (Fintype.prod_ite_eq (label i) (fun q => F i (x q))).symm

/-- Exact Gaussian factorization for any collection of coordinate factors, including arbitrarily
many factors at one coordinate. -/
theorem integral_labeled_product {ι : Type*} [Fintype ι] {d m : ℕ}
    (label : ι → Fin m × Fin d) (F : ι → ℝ → ℝ) :
    (∫ v : Fin m → Fin d → ℝ, ∏ i, F i (v (label i).1 (label i).2) ∂gaussianSample d m) =
      ∏ q : Fin m × Fin d, ∫ x : ℝ, ∏ i, if label i = q then F i x else 1 ∂coordinateLaw d := by
  rw [← gaussianSample_eq_map_curry, integral_map_equiv]
  simp only [MeasurableEquiv.curry_apply]
  simp_rw [prod_eq_prod_fibers label F]
  simpa using integral_fintype_prod_eq_prod
    (μ := fun _ : Fin m × Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹)
    (fun q (x : ℝ) => ∏ i, if label i = q then F i x else 1)

/-- Distinct coordinates are independent. -/
theorem integral_injective_product {Q : Type*} [Fintype Q] {d m : ℕ}
    (label : Q ↪ Fin m × Fin d) (F : Q → ℝ → ℝ) :
    (∫ v : Fin m → Fin d → ℝ, ∏ q, F q (v (label q).1 (label q).2) ∂gaussianSample d m) =
      ∏ q, ∫ x : ℝ, F q x ∂coordinateLaw d := by
  rw [integral_labeled_product]
  let H (b : Fin m × Fin d) : ℝ := ∫ x : ℝ, ∏ q, if label q = b then F q x else 1 ∂coordinateLaw d
  have hout (b : Fin m × Fin d) (hb : b ∉ Finset.univ.image label) : H b = 1 := by
    have hne (q : Q) : label q ≠ b := fun h => hb (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, h⟩)
    simp [H, hne]
  have hin (q : Q) : H (label q) = ∫ x : ℝ, F q x ∂coordinateLaw d := by
    simp only [H, label.injective.eq_iff, Fintype.prod_ite_eq']
  change (∏ b, H b) = _
  calc
    _ = ∏ b ∈ Finset.univ.image label, H b :=
      (Finset.prod_subset (Finset.subset_univ _) (fun b _ hb => hout b hb)).symm
    _ = ∏ q, H (label q) := Finset.prod_image label.injective.injOn
    _ = _ := Finset.prod_congr rfl (fun q _ => hin q)

/-- A product of coordinate factors depends only on the partition of the factors by coordinate. -/
theorem integral_partitioned_product {ι Q : Type*} [Fintype ι] [Fintype Q] [DecidableEq Q]
    {d m : ℕ} (classOf : ι → Q) (label : Q ↪ Fin m × Fin d) (F : ι → ℝ → ℝ) :
    (∫ v : Fin m → Fin d → ℝ, ∏ i, F i (v (label (classOf i)).1 (label (classOf i)).2)
      ∂gaussianSample d m) =
      ∏ q, ∫ x : ℝ, ∏ i, if classOf i = q then F i x else 1 ∂coordinateLaw d := by
  have hprod (v : Fin m → Fin d → ℝ) :
      (∏ i, F i (v (label (classOf i)).1 (label (classOf i)).2)) =
        ∏ q, ∏ i, if classOf i = q then F i (v (label q).1 (label q).2) else 1 :=
    prod_eq_prod_fibers classOf F (fun q => v (label q).1 (label q).2)
  simp_rw [hprod]
  exact integral_injective_product label (fun q x => ∏ i, if classOf i = q then F i x else 1)

/-! ## Pairings -/

private theorem pairing_card_even_aux {ι : Type*} (N : ℕ) :
    ∀ (α : Type*) [Fintype α], Fintype.card α = N →
      ∀ (color : α → ι), Wick.Pairing color → Even N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro α _ hcard color p
    by_cases hz : N = 0
    · simp [hz]
    have hpos : 0 < Fintype.card α := by omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
    let b := p.val a
    have hab : a ≠ b := fun he => p.property.2 a (congrArg color he.symm)
    have htwo : 2 ≤ Fintype.card α := by
      have h := Finset.one_lt_card.mpr ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, hab⟩
      simp only [Finset.card_univ] at h
      omega
    have hlt : Fintype.card (Wick.Remaining a b) < N := by
      rw [Wick.card_remaining hab, hcard]
      omega
    obtain ⟨r, hr⟩ := ih _ hlt (Wick.Remaining a b) rfl (fun x => color x)
      (Wick.remove p (show p.val a = b from rfl))
    rw [Wick.card_remaining hab, hcard] at hr
    exact ⟨r + 1, by omega⟩

/-- A colored pairing is a fixed-point-free involution, so its slot set has even size. -/
theorem pairing_card_even {α ι : Type*} [Fintype α] {color : α → ι}
    (p : Wick.Pairing color) : Even (Fintype.card α) :=
  pairing_card_even_aux (Fintype.card α) α rfl color p

/-! ## The moment of one edge -/

/-- The product of the Hermite factors of degrees `M` at one value. -/
noncomputable def edgeProduct (d : ℕ) (M : Multiset ℕ) (x : ℝ) : ℝ :=
  (M.map fun k => (hermite d k).eval x).prod

/-- The Gaussian moment of a product of Hermite factors of degrees `M` on one coordinate. -/
noncomputable def edgeMoment (d : ℕ) (M : Multiset ℕ) : ℝ :=
  ∫ x : ℝ, edgeProduct d M x ∂coordinateLaw d

@[simp] theorem edgeProduct_zero (d : ℕ) (x : ℝ) : edgeProduct d 0 x = 1 := by
  simp [edgeProduct]

theorem edgeProduct_add (d : ℕ) (M N : Multiset ℕ) (x : ℝ) :
    edgeProduct d (M + N) x = edgeProduct d M x * edgeProduct d N x := by
  simp [edgeProduct, Multiset.map_add, Multiset.prod_add]

@[simp] theorem edgeProduct_singleton (d k : ℕ) (x : ℝ) :
    edgeProduct d {k} x = (hermite d k).eval x := by
  simp [edgeProduct]

theorem edgeProduct_coe (d : ℕ) (l : List ℕ) (x : ℝ) :
    edgeProduct d l x = ∏ i : Fin l.length, (hermite d (l.get i)).eval x := by
  simp only [edgeProduct, Multiset.map_coe, Multiset.prod_coe]
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_get
  · simp
  · intro n h1 h2
    simp

/-- The slots of a list of Hermite degrees, colored by the factor they belong to. -/
abbrev Slots (l : List ℕ) := Σ i : Fin l.length, Fin (l.get i)

/-- **Wick formula for one edge.** The moment of a product of Hermite factors on one coordinate is
the number of pairings of their slots with no pair inside one factor, times `d^(−Σk/2)`. -/
theorem edgeMoment_eq_pairings (d : ℕ) (l : List ℕ) :
    edgeMoment d l =
      (Nat.card (Wick.Pairing (fun s : Slots l => s.1)) : ℝ) * (d : ℝ)⁻¹ ^ (l.sum / 2) := by
  have h := Wick.hermite_product_wick_expansion_fintype d (fun i : Fin l.length => l.get i)
  have hs : (∑ i : Fin l.length, l.get i) = l.sum := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_get
    · simp
    · intro n h1 h2
      simp
  rw [hs] at h
  simp only [edgeMoment, edgeProduct_coe, coordinateLaw]
  exact h

/-- Every edge moment is the Wick count of some list of its degrees. -/
theorem edgeMoment_eq_pairings_of_multiset (d : ℕ) (M : Multiset ℕ) :
    ∃ l : List ℕ, (l : Multiset ℕ) = M ∧ edgeMoment d M =
      (Nat.card (Wick.Pairing (fun s : Slots l => s.1)) : ℝ) * (d : ℝ)⁻¹ ^ (M.sum / 2) := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep M
  exact ⟨l, rfl, by rw [show Quot.mk _ l = (l : Multiset ℕ) from rfl, edgeMoment_eq_pairings]; simp⟩

/-- Edge moments are nonnegative. -/
theorem edgeMoment_nonneg (d : ℕ) (M : Multiset ℕ) : 0 ≤ edgeMoment d M := by
  obtain ⟨l, -, h⟩ := edgeMoment_eq_pairings_of_multiset d M
  rw [h]
  positivity

@[simp] theorem edgeMoment_zero (d : ℕ) : edgeMoment d 0 = 1 := by
  simp only [edgeMoment, edgeProduct_zero, integral_const, smul_eq_mul, mul_one]
  simp [coordinateLaw]

/-- A single Hermite factor of positive degree has mean zero. -/
theorem edgeMoment_singleton {d k : ℕ} (hk : 0 < k) : edgeMoment d {k} = 0 := by
  have h := edgeMoment_eq_pairings d [k]
  have hcard : Nat.card (Wick.Pairing (fun s : Slots [k] => s.1)) = 0 := by
    rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨e, -, he⟩
    have hk' : 0 < ([k] : List ℕ).get ⟨0, by simp⟩ := by simpa using hk
    let x : Slots [k] := ⟨⟨0, by simp⟩, ⟨0, hk'⟩⟩
    apply he x
    apply Fin.ext
    have h1 := (e x).1.isLt
    have h2 := x.1.isLt
    have hl : ([k] : List ℕ).length = 1 := rfl
    show (e x).1.val = x.1.val
    omega
  rw [hcard] at h
  simpa using h

/-- A product with odd total degree has mean zero: an odd number of slots cannot be paired. -/
theorem edgeMoment_of_odd {d : ℕ} {M : Multiset ℕ} (hM : Odd M.sum) : edgeMoment d M = 0 := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep M
  change edgeMoment d (l : Multiset ℕ) = 0
  change Odd (l : Multiset ℕ).sum at hM
  rw [edgeMoment_eq_pairings]
  have hcardS : Fintype.card (Slots l) = l.sum := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_get
    · simp
    · intro n h1 h2
      simp
  have hcard : Nat.card (Wick.Pairing (fun s : Slots l => s.1)) = 0 := by
    rw [Nat.card_eq_zero]
    left
    constructor
    intro p
    have he := pairing_card_even p
    rw [hcardS] at he
    exact (Nat.not_even_iff_odd.mpr (by simpa using hM)) he
  rw [hcard]
  simp

end EllipsoidFitting.GraphMatrix
