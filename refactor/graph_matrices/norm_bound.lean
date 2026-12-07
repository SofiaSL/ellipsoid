import refactor.graph_matrices.separator
import refactor.graph_matrices.norm
import refactor.graph_matrices.examples

/-!
# The separator norm bound

For a shape `τ` whose edges have mean zero on their own (`IsProper`; for instance every
`ofBipartite` shape), with probability at least `1 − ε`,

`‖M_τ‖ ≲ polylog · √( m^{|S|−|X_S|+|Iso_S|} · d^{|C|−|X_C|+|Iso_C|} · d^{−totalDegree} )`,

where `X` is a minimum-weight vertex separator between the two boundaries, weighted `m` per sample
vertex and `d` per coordinate vertex, and `Iso` is the set of isolated middle vertices. This is the
norm bound of Ahn–Medarametla–Potechin (*Graph matrices: norm bounds and applications*, Theorem 8.4
and Corollary 8.16), proved here from the exact moment formulas of the library and the
combinatorics of `separator.lean`.

* `trace_pow_succ_eq_sum`, `trace_pow_labelMatrix`: the trace of `(AᵀA)^q` as a sum over the
  `2q` copies of the closure, for any matrix given as a sum of labeled rank-one terms.
* `integral_prod_edgeProduct`: the expectation of a product of edge factors at arbitrary
  (non-injective) labels is the product, over coordinates, of the moments of the merged edges;
  `prod_edgeMoment_le` bounds it by `D^D · d^{−D/2}` with `D` the total degree.
* **Color coding** (`Shape.coloredMatrix`, `Shape.sum_coloredMatrix`): averaging over colorings of
  the labels by vertices, the graph matrix is a constant times an average of matrices in which a
  label determines its vertex. In these, a nonzero moment forces every labeled edge to occur twice
  (`Shape.isPaired_of_integral_ne_zero`).
* `Shape.integral_trace_colored_le`: the trace moment of a colored matrix, by the separator bound.
* `Shape.measure_opNorm_ge_le_separator`: the high-probability norm bound.
-/

open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.GraphMatrix

/-! ## Traces of powers -/

section TracePow

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An entry of a power is a sum over the intermediate vertices of the path. -/
theorem pow_succ_apply_eq_sum (N : Matrix κ κ ℝ) (n : ℕ) (a b : κ) :
    (N ^ (n + 1)) a b = ∑ c : Fin n → κ, ∏ j : Fin (n + 1),
      N (Fin.cons (α := fun _ => κ) a c j) (Fin.snoc (α := fun _ => κ) c b j) := by
  induction n generalizing a with
  | zero =>
    simp only [zero_add, pow_one]
    rw [Fintype.sum_unique, Fin.prod_univ_one]
    simp [Fin.snoc]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    rw [← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Fin.consEquiv_apply, ← Fin.cons_snoc_eq_snoc_cons]
    rw [Fin.prod_univ_succ (n := n + 1)]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- **The trace of a power is a sum over cycles.** -/
theorem trace_pow_succ_eq_sum (N : Matrix κ κ ℝ) (n : ℕ) :
    (N ^ (n + 1)).trace = ∑ r : Fin (n + 1) → κ, ∏ j, N (r j) (r (finRotate (n + 1) j)) := by
  simp only [Matrix.trace, Matrix.diag, pow_succ_apply_eq_sum]
  rw [← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Fin.consEquiv_apply, Fin.snoc_eq_cons_rotate]

variable {ρ Λ : Type*} [Fintype ρ] [Fintype Λ] [DecidableEq ρ]

/-- The matrix of labeled terms: the entry `(r, x)` sums the weights of the terms labeled `(r, x)`. -/
def labelMatrix (lab : Λ → ρ × κ) (w : Λ → ℝ) : Matrix ρ κ ℝ :=
  fun r x => ∑ l, if lab l = (r, x) then w l else 0

theorem transpose_mul_labelMatrix (lab : Λ → ρ × κ) (w : Λ → ℝ) (x y : κ) :
    ((labelMatrix lab w).transpose * labelMatrix lab w) x y =
      ∑ p : Λ × Λ, if (lab p.1).1 = (lab p.2).1 ∧ (lab p.1).2 = x ∧ (lab p.2).2 = y then
        w p.1 * w p.2 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, labelMatrix]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [Finset.sum_eq_single (lab l).1]
  · rw [ite_zero_mul_ite_zero]
    congr 1
    apply propext
    simp only [Prod.ext_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2, h3⟩
      exact ⟨h2.symm, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by simp, h2⟩, h1.symm, h3⟩
  · intro r _ hr
    have : lab l ≠ (r, x) := fun h => hr (by rw [h])
    rw [if_neg this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The trace closure.** The trace of `(AᵀA)^q` for a matrix of labeled terms is the sum, over
`q` pairs of terms, of the products of their weights, restricted to the pairs whose left labels
agree within a pair and whose right labels agree between consecutive pairs. -/
theorem trace_pow_labelMatrix (lab : Λ → ρ × κ) (w : Λ → ℝ) (n : ℕ) :
    (((labelMatrix lab w).transpose * labelMatrix lab w) ^ (n + 1)).trace =
      ∑ P : Fin (n + 1) → Λ × Λ,
        if ∀ j, (lab (P j).1).1 = (lab (P j).2).1 ∧
            (lab (P j).2).2 = (lab (P (finRotate (n + 1) j)).1).2 then
          ∏ j, w (P j).1 * w (P j).2 else 0 := by
  classical
  rw [trace_pow_succ_eq_sum]
  simp_rw [transpose_mul_labelMatrix, Fintype.prod_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun P _ => ?_)
  rw [Fintype.sum_eq_single (fun j => (lab (P j).1).2)]
  · rw [Fintype.prod_ite_zero]
    congr 1
    apply propext
    exact forall_congr' fun j => by simp [eq_comm]
  · intro r hr
    obtain ⟨j, hj⟩ : ∃ j, r j ≠ (lab (P j).1).2 := by
      by_contra h
      push_neg at h
      exact hr (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj])

end TracePow

/-! ## Moments of edge products at arbitrary labels -/

section EdgeMoments

variable {m d : ℕ} {ι : Type*} [Fintype ι]

/-- **Expectation at arbitrary labels.** Edges at the same coordinate merge into one edge. -/
theorem integral_prod_edgeProduct (label : ι → Fin m × Fin d) (M : ι → Multiset ℕ) :
    (∫ v : Fin m → Fin d → ℝ, ∏ i, edgeProduct d (M i) (v (label i).1 (label i).2)
      ∂gaussianSample d m) =
      ∏ q : Fin m × Fin d, edgeMoment d (∑ i ∈ Finset.univ.filter (label · = q), M i) := by
  classical
  rw [integral_labeled_product label fun i => edgeProduct d (M i)]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [edgeMoment]
  congr 1
  funext x
  rw [Shape.edgeProduct_finset_sum, Finset.prod_filter]

theorem multiset_sum_finset_sum {α : Type*} (s : Finset α) (M : α → Multiset ℕ) :
    (∑ i ∈ s, M i).sum = ∑ i ∈ s, (M i).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih]

theorem edgePairingCount_le_factorial (M : Multiset ℕ) :
    Shape.edgePairingCount M ≤ M.sum.factorial := by
  have h := card_pairing_le (fun s : Slots M.toList => s.1)
  have hcard : Fintype.card (Slots M.toList) = M.sum := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Multiset.sum_toList, ← List.sum_ofFn]
    congr 1
    apply List.ext_get
    · simp
    · intro n h1 h2
      simp
  rw [hcard] at h
  exact h

/-- **The moment bound.** With `D` the total degree, `∏ edgeMoment ≤ D^D · d^{−D/2}`. -/
theorem prod_edgeMoment_le (hd : 1 ≤ d) (label : ι → Fin m × Fin d) (M : ι → Multiset ℕ) :
    (∏ q : Fin m × Fin d, edgeMoment d (∑ i ∈ Finset.univ.filter (label · = q), M i)) ≤
      ((∑ i, (M i).sum : ℕ) : ℝ) ^ (∑ i, (M i).sum) *
        ((d : ℝ)⁻¹) ^ ((∑ i, (M i).sum) / 2) := by
  classical
  set D := ∑ i, (M i).sum
  let s : Fin m × Fin d → ℕ := fun q => (∑ i ∈ Finset.univ.filter (label · = q), M i).sum
  have hsum : ∑ q, s q = D := by
    simp only [s, multiset_sum_finset_sum]
    exact Finset.sum_fiberwise Finset.univ label _
  have hsle : ∀ q, s q ≤ D := fun q => by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  by_cases hodd : ∃ q, Odd (s q)
  · obtain ⟨q, hq⟩ := hodd
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (edgeMoment_of_odd hq)]
    positivity
  simp only [not_exists, Nat.not_odd_iff_even] at hodd
  have heven : ∀ q, Even (s q) := hodd
  have hhalf : ∑ q, s q / 2 = D / 2 := by
    have h2 : ∑ q, s q = 2 * ∑ q, s q / 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => (Nat.mul_div_cancel' (even_iff_two_dvd.mp (heven q))).symm
    rw [← hsum, h2, Nat.mul_div_cancel_left _ (by norm_num)]
  calc (∏ q, edgeMoment d (∑ i ∈ Finset.univ.filter (label · = q), M i))
      ≤ ∏ q, ((D : ℝ) ^ s q * ((d : ℝ)⁻¹) ^ (s q / 2)) := by
        refine Finset.prod_le_prod₀ (fun q _ => edgeMoment_nonneg _ _) fun q _ => ?_
        rw [Shape.edgeMoment_eq]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hd0 _)
        have h1 := edgePairingCount_le_factorial (∑ i ∈ Finset.univ.filter (label · = q), M i)
        have h2 : (s q).factorial ≤ D ^ s q :=
          (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (hsle q) _)
        exact_mod_cast h1.trans h2
    _ = (D : ℝ) ^ D * ((d : ℝ)⁻¹) ^ (D / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum,
          hhalf]

end EdgeMoments

/-! ## Colorings -/

namespace Shape

variable (τ : Shape) {m d : ℕ}

/-- A labeling of the vertices of a shape. -/
abbrev Labeling (m d : ℕ) := (τ.S → Fin m) × (τ.C → Fin d)

/-- A coloring of the labels by vertices, or by nothing. -/
abbrev Coloring (m d : ℕ) := (Fin m → Option τ.S) × (Fin d → Option τ.C)

/-- A labeling is a section of a coloring if every vertex gets a label of its own color. Sections
are injective. -/
def IsSection (χ : τ.Coloring m d) (l : τ.Labeling m d) : Prop :=
  (∀ a, χ.1 (l.1 a) = some a) ∧ ∀ b, χ.2 (l.2 b) = some b

/-- The boundary labels of a labeling. -/
def boundaryLabel (l : τ.Labeling m d) : (τ.L → Label m d) × (τ.R → Label m d) :=
  (τ.leftLabel l.1 l.2, τ.rightLabel l.1 l.2)

open Classical in
/-- The **colored graph matrix**: the sum over the sections of a coloring. -/
noncomputable def coloredMatrix (χ : τ.Coloring m d) (v : Fin m → Fin d → ℝ) :
    Matrix (τ.L → Label m d) (τ.R → Label m d) ℝ :=
  labelMatrix τ.boundaryLabel fun l => if τ.IsSection χ l then τ.weight v l.1 l.2 else 0

/-- The colorings of `Fin n` by `β` that are consistent with an injective `s`: they are free off
the image of `s`. -/
theorem card_consistent_colorings {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ} (s : β → Fin n)
    (hs : Function.Injective s) :
    Fintype.card {χ : Fin n → Option β // ∀ b, χ (s b) = some b} =
      (Fintype.card β + 1) ^ (n - Fintype.card β) := by
  classical
  let g : Fin n → Option β := fun i => if h : ∃ b, s b = i then some h.choose else none
  have hiff : ∀ χ : Fin n → Option β,
      (∀ b, χ (s b) = some b) ↔ ∀ i ∈ Finset.univ.image s, χ i = g i := by
    intro χ
    constructor
    · intro h i hi
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hi
      have hex : ∃ b', s b' = s b := ⟨b, rfl⟩
      have hb : hex.choose = b := hs hex.choose_spec
      simp only [g, dite_eq_left hex, hb, h b]
    · intro h b
      have hex : ∃ b', s b' = s b := ⟨b, rfl⟩
      rw [h _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))]
      simp only [g, dite_eq_left hex, hs hex.choose_spec]
  rw [Fintype.card_congr ((Equiv.subtypeEquivRight hiff).trans (pinnedEquiv _ g)),
    Fintype.card_fun, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe,
    Finset.card_image_of_injective _ hs, Fintype.card_fin, Finset.card_univ]

theorem card_consistent_colorings_of_not_injective {β : Type*} [Fintype β] [DecidableEq β]
    {n : ℕ} (s : β → Fin n) (hs : ¬Function.Injective s) :
    Fintype.card {χ : Fin n → Option β // ∀ b, χ (s b) = some b} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨χ, hχ⟩ => hs fun b b' h => ?_⟩
  have := (hχ b).symm.trans ((congrArg χ h).trans (hχ b'))
  exact Option.some_injective _ this

/-- The number of colorings consistent with each injective labeling. -/
noncomputable def colorMultiplicity (τ : Shape) (m d : ℕ) : ℕ :=
  (Fintype.card τ.S + 1) ^ (m - Fintype.card τ.S) * (Fintype.card τ.C + 1) ^ (d - Fintype.card τ.C)

theorem sum_embedding_eq_sum_fun {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (F : (α → β) → ℝ) :
    (∑ e : α ↪ β, F e) = ∑ f : α → β, if Function.Injective f then F f else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter Function.Injective)
    (p := Function.Injective) (by simp)]
  exact (Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding α β).symm _ _ fun _ => rfl)

/-- **Color coding.** The sum of the colored matrices over all colorings is the graph matrix, each
injective labeling counted once for each coloring it is a section of. -/
theorem sum_coloredMatrix (v : Fin m → Fin d → ℝ) :
    ∑ χ : τ.Coloring m d, τ.coloredMatrix χ v = (τ.colorMultiplicity m d : ℝ) • τ.matrix v := by
  classical
  ext r x
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  let B : (τ.S → Fin m) → (τ.C → Fin d) → ℝ := fun s c =>
    if τ.leftLabel s c = r ∧ τ.rightLabel s c = x then τ.weight v s c else 0
  let c1 : (τ.S → Fin m) → ℕ := fun s =>
    Fintype.card {χ : Fin m → Option τ.S // ∀ a, χ (s a) = some a}
  let c2 : (τ.C → Fin d) → ℕ := fun c =>
    Fintype.card {χ : Fin d → Option τ.C // ∀ b, χ (c b) = some b}
  have hM : τ.matrix v r x = ∑ s, if Function.Injective s then
      ∑ c, (if Function.Injective c then B s c else 0) else 0 := by
    refine (sum_embedding_eq_sum_fun fun s => ∑ c : τ.C ↪ Fin d, B s c).trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sum_embedding_eq_sum_fun (B s)]
  have hcount : ∀ s c, (∑ χ : τ.Coloring m d, if τ.IsSection χ (s, c) then (1 : ℝ) else 0) =
      (c1 s : ℝ) * c2 c := by
    intro s c
    rw [Fintype.sum_prod_type]
    have h : ∀ χ1 χ2, (if τ.IsSection (χ1, χ2) (s, c) then (1 : ℝ) else 0) =
        (if ∀ a, χ1 (s a) = some a then 1 else 0) * (if ∀ b, χ2 (c b) = some b then 1 else 0) := by
      intro χ1 χ2
      by_cases h1 : ∀ a, χ1 (s a) = some a <;> by_cases h2 : ∀ b, χ2 (c b) = some b <;>
        simp [IsSection, h1, h2]
    simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole, c1, c2,
      Fintype.card_subtype]
  have hL : (∑ χ : τ.Coloring m d, τ.coloredMatrix χ v r x) =
      ∑ s, ∑ c, B s c * ((c1 s : ℝ) * c2 c) := by
    simp only [coloredMatrix, labelMatrix]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => ?_
    rw [← hcount, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp only [B, boundaryLabel, Prod.mk.injEq]
    split_ifs <;> simp
  rw [hL, hM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : Function.Injective s
  · rw [if_pos hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : Function.Injective c
    · rw [if_pos hc]
      simp only [c1, c2, card_consistent_colorings s hs, card_consistent_colorings c hc,
        colorMultiplicity]
      push_cast
      ring
    · simp only [if_neg hc, c2, card_consistent_colorings_of_not_injective c hc]
      simp
  · rw [if_neg hs, mul_zero]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [c1, card_consistent_colorings_of_not_injective s hs]
    simp

end Shape


/-! ## The trace closure of a colored matrix -/

namespace Shape

variable (τ : Shape) {m d : ℕ}

/-- The copy `(j, e)` of the trace closure given by `q` pairs of labelings. -/
def copyLabeling {q : ℕ} (P : Fin q → τ.Labeling m d × τ.Labeling m d) (k : Fin q × Fin 2) :
    τ.Labeling m d :=
  if k.2 = 0 then (P k.1).1 else (P k.1).2

/-- The labels of the copies of each vertex in the trace closure. -/
def closureLabel {q : ℕ} (P : Fin q → τ.Labeling m d × τ.Labeling m d) (v : τ.S ⊕ τ.C)
    (k : Fin q × Fin 2) : Label m d :=
  τ.vertexLabel (τ.copyLabeling P k).1 (τ.copyLabeling P k).2 v

/-- The coordinate of each edge copy of the trace closure. -/
def closureEdgeLabel {q : ℕ} (P : Fin q → τ.Labeling m d × τ.Labeling m d)
    (i : (Fin q × Fin 2) × τ.S × τ.C) : Fin m × Fin d :=
  ((τ.copyLabeling P i.1).1 i.2.1, (τ.copyLabeling P i.1).2 i.2.2)

/-- The weight of a vertex: `m` for a sample vertex, `d` for a coordinate vertex. -/
def vertexWeight (m d : ℕ) : τ.S ⊕ τ.C → ℕ := Sum.elim (fun _ => m) fun _ => d

/-- Every edge has mean zero on its own: a single copy of an edge is centered. Every `ofBipartite`
shape is proper. -/
def IsProper (d : ℕ) : Prop := ∀ a b, τ.deg a b ≠ 0 → edgeMoment d (τ.deg a b) = 0

variable {τ}

theorem copyLabeling_zero {q : ℕ} (P : Fin q → τ.Labeling m d × τ.Labeling m d) (j : Fin q) :
    τ.copyLabeling P (j, 0) = (P j).1 := rfl

theorem copyLabeling_one {q : ℕ} (P : Fin q → τ.Labeling m d × τ.Labeling m d) (j : Fin q) :
    τ.copyLabeling P (j, 1) = (P j).2 := by
  simp [copyLabeling]

theorem prod_weight_copies {q : ℕ} (P : Fin q → τ.Labeling m d × τ.Labeling m d)
    (v : Fin m → Fin d → ℝ) :
    (∏ j, τ.weight v (P j).1.1 (P j).1.2 * τ.weight v (P j).2.1 (P j).2.2) =
      ∏ i : (Fin q × Fin 2) × τ.S × τ.C, edgeProduct d (τ.deg i.2.1 i.2.2)
        (v (τ.closureEdgeLabel P i).1 (τ.closureEdgeLabel P i).2) := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two]
  simp only [closureEdgeLabel, weight, Fintype.prod_prod_type, copyLabeling_zero, copyLabeling_one]

/-- The total degree of the trace closure. -/
theorem sum_closure_degree (q : ℕ) :
    (∑ i : (Fin q × Fin 2) × τ.S × τ.C, (τ.deg i.2.1 i.2.2).sum) = 2 * q * τ.totalDegree := by
  calc (∑ i : (Fin q × Fin 2) × τ.S × τ.C, (τ.deg i.2.1 i.2.2).sum) =
      ∑ _x : Fin q × Fin 2, τ.totalDegree := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
        rfl
    _ = 2 * q * τ.totalDegree := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]
        ring

/-- **Pairing.** In a closure of sections of one coloring, a nonzero moment forces every labeled
edge to occur in at least two copies. -/
theorem isPaired_of_prod_ne_zero (hproper : τ.IsProper d) (χ : τ.Coloring m d) {q : ℕ}
    (P : Fin q → τ.Labeling m d × τ.Labeling m d)
    (hsec : ∀ k, τ.IsSection χ (τ.copyLabeling P k))
    (hne : (∏ q' : Fin m × Fin d, edgeMoment d
      (∑ i ∈ Finset.univ.filter (τ.closureEdgeLabel P · = q'), τ.deg i.2.1 i.2.2)) ≠ 0) :
    τ.IsPaired (τ.closureLabel P) := by
  classical
  have key : ∀ a b k, τ.deg a b ≠ 0 → ∃ k' ≠ k,
      (τ.copyLabeling P k').1 a = (τ.copyLabeling P k).1 a ∧
        (τ.copyLabeling P k').2 b = (τ.copyLabeling P k).2 b := by
    intro a b k hab
    by_contra hno
    push_neg at hno
    apply hne
    refine Finset.prod_eq_zero (Finset.mem_univ (τ.closureEdgeLabel P (k, a, b))) ?_
    rw [Finset.sum_eq_single (k, a, b)]
    · exact hproper a b hab
    · rintro ⟨k', a', b'⟩ hi hne'
      have hl := (Finset.mem_filter.mp hi).2
      simp only [closureEdgeLabel, Prod.mk.injEq] at hl
      have ha : a' = a := Option.some_injective _ <|
        ((hsec k').1 a').symm.trans ((congrArg χ.1 hl.1).trans ((hsec k).1 a))
      have hb : b' = b := Option.some_injective _ <|
        ((hsec k').2 b').symm.trans ((congrArg χ.2 hl.2).trans ((hsec k).2 b))
      subst ha hb
      have hk : k' ≠ k := fun h => hne' (by rw [h])
      exact absurd hl.2 (hno k' hk hl.1)
    · intro h
      simp at h
  intro v v' hadj k
  rcases v with a | b <;> rcases v' with a' | b'
  · exact absurd hadj (τ.not_graph_adj_inl_inl a a')
  · have hab : τ.deg a b' ≠ 0 := fun h => ((τ.graph_adj_inl_inr a b').mp hadj) (by simp [h])
    obtain ⟨k', hk', h1, h2⟩ := key a b' k hab
    exact ⟨k', hk', by simp [closureLabel, vertexLabel, h1], by simp [closureLabel, vertexLabel, h2]⟩
  · have hab : τ.deg a' b ≠ 0 := fun h => ((τ.graph_adj_inr_inl a' b).mp hadj) (by simp [h])
    obtain ⟨k', hk', h1, h2⟩ := key a' b k hab
    exact ⟨k', hk', by simp [closureLabel, vertexLabel, h2], by simp [closureLabel, vertexLabel, h1]⟩
  · exact absurd hadj (τ.not_graph_adj_inr_inr b b')

/-- The bound on the moment of one closure. -/
noncomputable def closureMomentBound (τ : Shape) (q d : ℕ) : ℝ :=
  ((2 * q * τ.totalDegree : ℕ) : ℝ) ^ (2 * q * τ.totalDegree) *
    ((d : ℝ)⁻¹) ^ (q * τ.totalDegree)

theorem closureMomentBound_nonneg (q d : ℕ) : 0 ≤ τ.closureMomentBound q d := by
  unfold closureMomentBound
  positivity

open Classical in
/-- The weight of a labeling in a colored matrix. -/
noncomputable def coloredWeight (χ : τ.Coloring m d) (v : Fin m → Fin d → ℝ) (l : τ.Labeling m d) :
    ℝ :=
  if τ.IsSection χ l then τ.weight v l.1 l.2 else 0

theorem coloredWeight_isPolyFn (χ : τ.Coloring m d) (l : τ.Labeling m d) :
    IsPolyFn (fun v => τ.coloredWeight χ v l) := by
  unfold coloredWeight
  split_ifs
  · exact τ.weight_isPolyFn l.1 l.2
  · exact IsPolyFn.const 0

open Classical in
/-- **The moment of one closure.** -/
theorem integral_closure_le (hd : 1 ≤ d) (hproper : τ.IsProper d) (χ : τ.Coloring m d) {q : ℕ}
    (P : Fin q → τ.Labeling m d × τ.Labeling m d) :
    (∫ v, ∏ j, τ.coloredWeight χ v (P j).1 * τ.coloredWeight χ v (P j).2 ∂gaussianSample d m) ≤
      if τ.IsPaired (τ.closureLabel P) then τ.closureMomentBound q d else 0 := by
  classical
  by_cases hsec : ∀ k, τ.IsSection χ (τ.copyLabeling P k)
  · have hint : (fun v => ∏ j, τ.coloredWeight χ v (P j).1 * τ.coloredWeight χ v (P j).2) =
        fun v => ∏ i : (Fin q × Fin 2) × τ.S × τ.C, edgeProduct d (τ.deg i.2.1 i.2.2)
          (v (τ.closureEdgeLabel P i).1 (τ.closureEdgeLabel P i).2) := by
      funext v
      rw [← prod_weight_copies]
      refine Finset.prod_congr rfl fun j _ => ?_
      have h0 := hsec (j, 0)
      have h1 := hsec (j, 1)
      rw [copyLabeling_zero] at h0
      rw [copyLabeling_one] at h1
      simp only [coloredWeight, if_pos h0, if_pos h1]
    rw [hint, integral_prod_edgeProduct]
    split_ifs with hpa
    · refine (prod_edgeMoment_le hd _ _).trans (le_of_eq ?_)
      rw [sum_closure_degree, closureMomentBound,
        show 2 * q * τ.totalDegree / 2 = q * τ.totalDegree by
          rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]]
    · by_contra hlt
      push_neg at hlt
      exact hpa (isPaired_of_prod_ne_zero hproper χ P hsec hlt.ne')
  · push_neg at hsec
    obtain ⟨⟨j, e⟩, he⟩ := hsec
    have hzero : (fun v => ∏ j, τ.coloredWeight χ v (P j).1 * τ.coloredWeight χ v (P j).2) =
        fun _ => 0 := by
      funext v
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hw : τ.coloredWeight χ v (τ.copyLabeling P (j, e)) = 0 := by simp [coloredWeight, he]
      by_cases he0 : e = 0
      · have h' : τ.copyLabeling P (j, e) = (P j).1 := by simp [copyLabeling, he0]
        rw [h'] at hw
        rw [hw, zero_mul]
      · have h' : τ.copyLabeling P (j, e) = (P j).2 := by simp [copyLabeling, he0]
        rw [h'] at hw
        rw [hw, mul_zero]
    rw [hzero, integral_zero]
    split_ifs
    · exact closureMomentBound_nonneg _ _
    · exact le_rfl

/-- The trace closure condition of `trace_pow_labelMatrix` makes the labels a closure. -/
theorem isClosure_closureLabel {q : ℕ} (P : Fin q → τ.Labeling m d × τ.Labeling m d)
    (h : ∀ j, (τ.boundaryLabel (P j).1).1 = (τ.boundaryLabel (P j).2).1 ∧
      (τ.boundaryLabel (P j).2).2 = (τ.boundaryLabel (P (finRotate q j)).1).2) :
    τ.IsClosure (τ.closureLabel P) := by
  constructor
  · intro x j
    have := congrFun (h j).1 x
    simp only [closureLabel, copyLabeling_zero, copyLabeling_one]
    exact this
  · intro x j
    have := congrFun (h j).2 x
    simp only [closureLabel, copyLabeling_zero, copyLabeling_one]
    exact this

theorem trace_coloredMatrix_eq (χ : τ.Coloring m d) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    ((((τ.coloredMatrix χ v).transpose * τ.coloredMatrix χ v) ^ (n + 1)).trace) =
      ∑ P : Fin (n + 1) → τ.Labeling m d × τ.Labeling m d,
        if ∀ j, (τ.boundaryLabel (P j).1).1 = (τ.boundaryLabel (P j).2).1 ∧
            (τ.boundaryLabel (P j).2).2 = (τ.boundaryLabel (P (finRotate (n + 1) j)).1).2 then
          ∏ j, τ.coloredWeight χ v (P j).1 * τ.coloredWeight χ v (P j).2 else 0 := by
  classical
  unfold coloredMatrix
  rw [trace_pow_labelMatrix]
  rfl

theorem trace_coloredMatrix_isPolyFn (χ : τ.Coloring m d) (n : ℕ) :
    IsPolyFn (fun v => ((((τ.coloredMatrix χ v).transpose * τ.coloredMatrix χ v) ^ (n + 1)).trace)) := by
  classical
  simp_rw [trace_coloredMatrix_eq]
  refine IsPolyFn.sum _ fun P _ => ?_
  split_ifs
  · exact IsPolyFn.prod _ fun j _ =>
      (coloredWeight_isPolyFn χ (P j).1).mul (coloredWeight_isPolyFn χ (P j).2)
  · exact IsPolyFn.const 0

/-- The number of trace closures whose labels are glued and paired. -/
noncomputable def closureCount (τ : Shape) (m d q : ℕ) : ℕ := by
  classical
  exact ∑ P : Fin q → τ.Labeling m d × τ.Labeling m d,
    if τ.IsClosure (τ.closureLabel P) ∧ τ.IsPaired (τ.closureLabel P) then 1 else 0

/-- **The trace moment of a colored matrix** is at most the number of paired closures times the
moment bound of one closure. -/
theorem integral_trace_coloredMatrix_le (hd : 1 ≤ d) (hproper : τ.IsProper d)
    (χ : τ.Coloring m d) (n : ℕ) :
    (∫ v, ((((τ.coloredMatrix χ v).transpose * τ.coloredMatrix χ v) ^ (n + 1)).trace)
      ∂gaussianSample d m) ≤ (τ.closureCount m d (n + 1) : ℝ) * τ.closureMomentBound (n + 1) d := by
  classical
  simp_rw [trace_coloredMatrix_eq]
  rw [integral_finsetSum]
  · rw [closureCount, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun P _ => ?_
    by_cases hc : ∀ j, (τ.boundaryLabel (P j).1).1 = (τ.boundaryLabel (P j).2).1 ∧
        (τ.boundaryLabel (P j).2).2 = (τ.boundaryLabel (P (finRotate (n + 1) j)).1).2
    · simp only [if_pos hc]
      refine (integral_closure_le hd hproper χ P).trans ?_
      by_cases hp : τ.IsPaired (τ.closureLabel P)
      · simp [hp, isClosure_closureLabel P hc]
      · simp [hp]
    · simp only [if_neg hc, integral_zero]
      exact mul_nonneg (by positivity) (closureMomentBound_nonneg _ _)
  · intro P _
    split_ifs
    · exact (IsPolyFn.prod _ fun j _ =>
        (coloredWeight_isPolyFn χ (P j).1).mul (coloredWeight_isPolyFn χ (P j).2)).integrable
    · exact integrable_const 0

end Shape


/-! ## Counting the paired closures -/

namespace Shape

variable {τ : Shape} {m d : ℕ}

/-- The labels of the closure copies of each vertex, from the sample and coordinate labels of all
copies. -/
def labelOf {q : ℕ} (fS : (Fin q × Fin 2) × τ.S → Fin m) (fC : (Fin q × Fin 2) × τ.C → Fin d)
    (v : τ.S ⊕ τ.C) (k : Fin q × Fin 2) : Label m d :=
  Sum.elim (fun a => Sum.inl (fS (k, a))) (fun b => Sum.inr (fC (k, b))) v

/-- `q` pairs of labelings are the sample and coordinate labels of the `2q` copies. -/
def pairsEquiv (τ : Shape) (m d q : ℕ) :
    (Fin q → τ.Labeling m d × τ.Labeling m d) ≃
      ((Fin q × Fin 2) × τ.S → Fin m) × ((Fin q × Fin 2) × τ.C → Fin d) where
  toFun P := (fun x => (τ.copyLabeling P x.1).1 x.2, fun x => (τ.copyLabeling P x.1).2 x.2)
  invFun F j := ((fun a => F.1 ((j, 0), a), fun b => F.2 ((j, 0), b)),
    (fun a => F.1 ((j, 1), a), fun b => F.2 ((j, 1), b)))
  left_inv P := by
    funext j
    simp only [copyLabeling_zero, copyLabeling_one]
  right_inv F := by
    obtain ⟨fS, fC⟩ := F
    simp only [Prod.mk.injEq]
    constructor
    · funext ⟨⟨j, e⟩, a⟩
      fin_cases e <;> simp [copyLabeling]
    · funext ⟨⟨j, e⟩, b⟩
      fin_cases e <;> simp [copyLabeling]

theorem closureLabel_eq_labelOf {q : ℕ} (P : Fin q → τ.Labeling m d × τ.Labeling m d) :
    τ.closureLabel P = labelOf (τ.pairsEquiv m d q P).1 (τ.pairsEquiv m d q P).2 := by
  funext v k
  rcases v with a | b <;> rfl

theorem labelCount_labelOf_inl {q : ℕ} {β : Type*} (g : β → Fin m)
    (μ : (Fin q × Fin 2) × τ.S → β) (fC : (Fin q × Fin 2) × τ.C → Fin d) (a : τ.S) :
    τ.labelCount (labelOf (g ∘ μ) fC) (Sum.inl a) =
      (Finset.univ.image fun k => g (μ (k, a))).card := by
  unfold labelCount labelOf
  rw [show (fun k => Sum.elim (fun a => Sum.inl ((g ∘ μ) (k, a)))
      (fun b => Sum.inr (fC (k, b))) (Sum.inl a : τ.S ⊕ τ.C)) =
      Sum.inl ∘ fun k => g (μ (k, a)) from rfl, ← Finset.image_image,
    Finset.card_image_of_injective _ Sum.inl_injective]

theorem labelCount_labelOf_inr {q : ℕ} {β : Type*} (fS : (Fin q × Fin 2) × τ.S → Fin m)
    (g : β → Fin d) (μ : (Fin q × Fin 2) × τ.C → β) (b : τ.C) :
    τ.labelCount (labelOf fS (g ∘ μ)) (Sum.inr b) =
      (Finset.univ.image fun k => g (μ (k, b))).card := by
  unfold labelCount labelOf
  rw [show (fun k => Sum.elim (fun a => Sum.inl (fS (k, a)))
      (fun b => Sum.inr ((g ∘ μ) (k, b))) (Sum.inr b : τ.S ⊕ τ.C)) =
      Sum.inr ∘ fun k => g (μ (k, b)) from rfl, ← Finset.image_image,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- The number of classes of a labeling through a surjection is at most the sum, over the vertices,
of their numbers of labels. -/
theorem card_le_sum_labels {q : ℕ} {V β γ : Type*} [Fintype V] [Fintype β] [DecidableEq γ]
    (g : β ↪ γ) (μ : (Fin q × Fin 2) × V → β) (hμ : Function.Surjective μ) :
    Fintype.card β ≤ ∑ a, (Finset.univ.image fun k => g (μ (k, a))).card := by
  classical
  have h1 : (Finset.univ.image fun x => g (μ x)).card = Fintype.card β := by
    rw [show (Finset.univ.image fun x => g (μ x)) = (Finset.univ.image μ).image g by
      rw [Finset.image_image]; rfl, Finset.image_univ_of_surjective hμ,
      Finset.card_image_of_injective _ g.injective, Finset.card_univ]
  rw [← h1]
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro z hz
  obtain ⟨⟨k, a⟩, -, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩

/-- The product of the vertex weights to the label counts. -/
theorem prod_vertexWeight_pow {q : ℕ} (ℓ : τ.S ⊕ τ.C → Fin q × Fin 2 → Label m d) :
    (∏ v, τ.vertexWeight m d v ^ τ.labelCount ℓ v) =
      m ^ (∑ a, τ.labelCount ℓ (Sum.inl a)) * d ^ (∑ b, τ.labelCount ℓ (Sum.inr b)) := by
  rw [Fintype.prod_sum_type]
  simp only [vertexWeight, Sum.elim_inl, Sum.elim_inr, Finset.prod_pow_eq_pow_sum]

open Classical in
/-- **The count of one block of labelings with given patterns.** -/
theorem block_count_le (hm : 1 ≤ m) (hd : 1 ≤ d) {q w0 : ℕ}
    (hw0 : ∀ X, τ.IsSeparator X → w0 ≤ ∏ v ∈ X, τ.vertexWeight m d v)
    {QS QC : Type*} [Fintype QS] [DecidableEq QS] [Fintype QC] [DecidableEq QC]
    (μS : (Fin q × Fin 2) × τ.S → QS) (hμS : Function.Surjective μS)
    (μC : (Fin q × Fin 2) × τ.C → QC) (hμC : Function.Surjective μC) :
    w0 ^ (q - 1) * (∑ gS : QS ↪ Fin m, ∑ gC : QC ↪ Fin d,
      if τ.IsClosure (labelOf (gS ∘ μS) (gC ∘ μC)) ∧ τ.IsPaired (labelOf (gS ∘ μS) (gC ∘ μC))
      then 1 else 0) ≤
      (∏ v, τ.vertexWeight m d v) ^ q * (∏ v ∈ τ.isolatedSet, τ.vertexWeight m d v) ^ q := by
  classical
  by_cases h : ∃ gS : QS ↪ Fin m, ∃ gC : QC ↪ Fin d,
      τ.IsClosure (labelOf (gS ∘ μS) (gC ∘ μC)) ∧ τ.IsPaired (labelOf (gS ∘ μS) (gC ∘ μC))
  · obtain ⟨gS0, gC0, hcl, hpa⟩ := h
    have hsum : (∑ gS : QS ↪ Fin m, ∑ gC : QC ↪ Fin d,
        if τ.IsClosure (labelOf (gS ∘ μS) (gC ∘ μC)) ∧ τ.IsPaired (labelOf (gS ∘ μS) (gC ∘ μC))
        then 1 else 0) ≤ m ^ Fintype.card QS * d ^ Fintype.card QC := by
      calc _ ≤ ∑ _gS : QS ↪ Fin m, ∑ _gC : QC ↪ Fin d, 1 :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
        _ = Fintype.card (QS ↪ Fin m) * Fintype.card (QC ↪ Fin d) := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        _ ≤ m ^ Fintype.card QS * d ^ Fintype.card QC := by
            rw [Fintype.card_embedding_eq, Fintype.card_embedding_eq, Fintype.card_fin,
              Fintype.card_fin]
            exact Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (Nat.descFactorial_le_pow _ _)
    have hS := card_le_sum_labels gS0 μS hμS
    have hC := card_le_sum_labels gC0 μC hμC
    have hbound := separator_bound (τ.vertexWeight m d)
      (fun v => by rcases v with a | b <;> simpa [vertexWeight]) hw0 _ hcl hpa
    rw [prod_vertexWeight_pow] at hbound
    simp only [labelCount_labelOf_inl, labelCount_labelOf_inr] at hbound
    calc w0 ^ (q - 1) * _ ≤ w0 ^ (q - 1) * (m ^ Fintype.card QS * d ^ Fintype.card QC) :=
          Nat.mul_le_mul_left _ hsum
      _ ≤ w0 ^ (q - 1) * (m ^ (∑ a, (Finset.univ.image fun k => gS0 (μS (k, a))).card) *
            d ^ (∑ b, (Finset.univ.image fun k => gC0 (μC (k, b))).card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hm hS)
            (Nat.pow_le_pow_right hd hC))
      _ ≤ _ := hbound
  · have hzero : (∑ gS : QS ↪ Fin m, ∑ gC : QC ↪ Fin d,
        if τ.IsClosure (labelOf (gS ∘ μS) (gC ∘ μC)) ∧ τ.IsPaired (labelOf (gS ∘ μS) (gC ∘ μC))
        then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun gS _ => Finset.sum_eq_zero fun gC _ =>
        if_neg fun hp => h ⟨gS, gC, hp⟩
    rw [hzero, mul_zero]
    exact Nat.zero_le _

/-- **The count of paired closures.** -/
theorem closureCount_le (hm : 1 ≤ m) (hd : 1 ≤ d) {q w0 : ℕ}
    (hw0 : ∀ X, τ.IsSeparator X → w0 ≤ ∏ v ∈ X, τ.vertexWeight m d v) :
    w0 ^ (q - 1) * τ.closureCount m d q ≤
      Fintype.card (Setoid ((Fin q × Fin 2) × τ.S)) *
        Fintype.card (Setoid ((Fin q × Fin 2) × τ.C)) *
        ((∏ v, τ.vertexWeight m d v) ^ q * (∏ v ∈ τ.isolatedSet, τ.vertexWeight m d v) ^ q) := by
  classical
  set Λ := (∏ v, τ.vertexWeight m d v) ^ q * (∏ v ∈ τ.isolatedSet, τ.vertexWeight m d v) ^ q
  let pred : ((Fin q × Fin 2) × τ.S → Fin m) → ((Fin q × Fin 2) × τ.C → Fin d) → ℕ :=
    fun fS fC => if τ.IsClosure (labelOf fS fC) ∧ τ.IsPaired (labelOf fS fC) then 1 else 0
  have hcount : τ.closureCount m d q = ∑ fS, ∑ fC, pred fS fC := by
    rw [closureCount, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (τ.pairsEquiv m d q) _ _ fun P => by
      simp only [pred, closureLabel_eq_labelOf]
  have hsplit : (∑ fS, ∑ fC, pred fS fC) =
      ∑ πS : Setoid ((Fin q × Fin 2) × τ.S), ∑ πC : Setoid ((Fin q × Fin 2) × τ.C),
        ∑ gS : Quotient πS ↪ Fin m, ∑ gC : Quotient πC ↪ Fin d,
          pred (gS ∘ Quotient.mk πS) (gC ∘ Quotient.mk πC) := by
    rw [sum_fun_eq_sum_setoid (fun fS => ∑ fC, pred fS fC)]
    refine Finset.sum_congr rfl fun πS _ => ?_
    refine (Finset.sum_congr rfl fun (gS : Quotient πS ↪ Fin m) _ =>
      sum_fun_eq_sum_setoid (fun fC => pred (⇑gS ∘ Quotient.mk πS) fC)).trans ?_
    exact Finset.sum_comm
  rw [hcount, hsplit, Finset.mul_sum]
  calc _ ≤ ∑ _πS : Setoid ((Fin q × Fin 2) × τ.S), ∑ _πC : Setoid ((Fin q × Fin 2) × τ.C), Λ := by
        refine Finset.sum_le_sum fun πS _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun πC _ => ?_
        exact block_count_le hm hd hw0 (Quotient.mk πS) Quotient.mk_surjective
          (Quotient.mk πC) Quotient.mk_surjective
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring

/-! ## The norm bound -/

/-- **Markov's inequality** for a random variable whose power is dominated by an integrable one. -/
theorem measure_le_of_pow_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Z : Ω → ℝ) (p : ℕ) (hX : ∀ ω, 0 ≤ X ω) (hXZ : ∀ ω, X ω ^ p ≤ Z ω) (hZ : Integrable Z μ)
    {t : ℝ} (ht : 0 < t) :
    μ {ω | t ≤ X ω} ≤ ENNReal.ofReal ((∫ ω, Z ω ∂μ) / t ^ p) := by
  have hε : 0 < t ^ p := pow_pos ht _
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => (pow_nonneg (hX ω) p).trans (hXZ ω)
  have hsub : {ω | t ≤ X ω} ⊆ {ω | t ^ p ≤ Z ω} := fun ω hω =>
    (pow_le_pow_left₀ ht.le hω _).trans (hXZ ω)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall hZ0) hZ
    (t ^ p)
  have hfin : μ {ω | t ^ p ≤ Z ω} ≠ ⊤ := measure_ne_top _ _
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.le_ofReal_iff_toReal_le hfin (div_nonneg (integral_nonneg hZ0) hε.le),
    le_div_iff₀ hε, mul_comm]
  exact hmk

variable (τ)

/-- The color-coding constant `(|S| + 1)^{|S|} (|C| + 1)^{|C|}`. -/
def colorConstant : ℕ :=
  (Fintype.card τ.S + 1) ^ Fintype.card τ.S * (Fintype.card τ.C + 1) ^ Fintype.card τ.C

/-- The moment bound of the separator norm bound, for the trace power `q` and a lower bound `w₀`
on the weight of a separator:
`c^{2q} · #patterns · (∏_V N)^q (∏_{Iso} N)^q / w₀^{q−1} · (2qD)^{2qD} d^{−qD}`. -/
noncomputable def separatorMomentBound (m d q w0 : ℕ) : ℝ :=
  (τ.colorConstant : ℝ) ^ (2 * q) *
    ((Fintype.card (Setoid ((Fin q × Fin 2) × τ.S)) *
      Fintype.card (Setoid ((Fin q × Fin 2) × τ.C)) *
      ((∏ v, τ.vertexWeight m d v) ^ q * (∏ v ∈ τ.isolatedSet, τ.vertexWeight m d v) ^ q) : ℕ) : ℝ) /
    (w0 : ℝ) ^ (q - 1) * τ.closureMomentBound q d

/-- **The separator norm bound.** For a proper shape and any lower bound `w₀ ≥ 1` on the weight of
a vertex separator (weight `m` per sample vertex, `d` per coordinate vertex),
`P(‖M_τ‖ ≥ t) ≤ separatorMomentBound / t^{2q}` with `q = 2^j`. -/
theorem measure_opNorm_ge_le_separator (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hS : Fintype.card τ.S ≤ m) (hC : Fintype.card τ.C ≤ d) (hproper : τ.IsProper d)
    {w0 : ℕ} (hw0pos : 1 ≤ w0) (hw0 : ∀ X, τ.IsSeparator X → w0 ≤ ∏ v ∈ X, τ.vertexWeight m d v)
    (j : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v | t ≤ ‖τ.matrix v‖} ≤
      ENNReal.ofReal (τ.separatorMomentBound m d (2 ^ j) w0 / t ^ (2 * 2 ^ j)) := by
  classical
  set q := 2 ^ j with hq
  obtain ⟨n, hn⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := Nat.one_le_two_pow (n := j); omega⟩
  set K := Fintype.card (τ.Coloring m d)
  set K' := τ.colorMultiplicity m d
  set c := τ.colorConstant
  have hK : (K : ℝ) = K' * c := by
    have : K = K' * c := by
      simp only [K, K', c, colorMultiplicity, colorConstant, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_option, Fintype.card_fin]
      rw [show (Fintype.card τ.S + 1) ^ m = (Fintype.card τ.S + 1) ^ (m - Fintype.card τ.S) *
          (Fintype.card τ.S + 1) ^ Fintype.card τ.S by rw [← pow_add, Nat.sub_add_cancel hS],
        show (Fintype.card τ.C + 1) ^ d = (Fintype.card τ.C + 1) ^ (d - Fintype.card τ.C) *
          (Fintype.card τ.C + 1) ^ Fintype.card τ.C by rw [← pow_add, Nat.sub_add_cancel hC]]
      ring
    exact_mod_cast this
  have hK'pos : (0 : ℝ) < K' := by
    have : 0 < K' := by simp only [K', colorMultiplicity]; positivity
    exact_mod_cast this
  have hcpos : (0 : ℝ) < c := by
    have : 0 < c := by simp only [c, colorConstant]; positivity
    exact_mod_cast this
  have hKpos : (0 : ℝ) < K := by rw [hK]; positivity
  let tr : τ.Coloring m d → (Fin m → Fin d → ℝ) → ℝ := fun χ v =>
    (((τ.coloredMatrix χ v).transpose * τ.coloredMatrix χ v) ^ q).trace
  let Z : (Fin m → Fin d → ℝ) → ℝ := fun v =>
    (c : ℝ) ^ (2 * q) * ∑ χ : τ.Coloring m d, (K : ℝ)⁻¹ * tr χ v
  have hnorm : ∀ v, ‖τ.matrix v‖ ≤
      (c : ℝ) * ∑ χ : τ.Coloring m d, (K : ℝ)⁻¹ * ‖τ.coloredMatrix χ v‖ := by
    intro v
    have hM : τ.matrix v = (K' : ℝ)⁻¹ • ∑ χ, τ.coloredMatrix χ v := by
      rw [sum_coloredMatrix, smul_smul, inv_mul_cancel₀ hK'pos.ne', one_smul]
    have hcoef : (c : ℝ) * (K : ℝ)⁻¹ = (K' : ℝ)⁻¹ := by
      rw [hK]
      field_simp
    calc ‖τ.matrix v‖ = (K' : ℝ)⁻¹ * ‖∑ χ, τ.coloredMatrix χ v‖ := by
          rw [hM, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK'pos.le)]
      _ ≤ (K' : ℝ)⁻¹ * ∑ χ, ‖τ.coloredMatrix χ v‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hK'pos.le)
      _ = (c : ℝ) * ∑ χ : τ.Coloring m d, (K : ℝ)⁻¹ * ‖τ.coloredMatrix χ v‖ := by
          rw [← Finset.mul_sum, ← mul_assoc, hcoef]
  have hXZ : ∀ v, ‖τ.matrix v‖ ^ (2 * q) ≤ Z v := by
    intro v
    have hw : ∑ χ : τ.Coloring m d, (K : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hKpos.ne']
    calc ‖τ.matrix v‖ ^ (2 * q) ≤
          ((c : ℝ) * ∑ χ : τ.Coloring m d, (K : ℝ)⁻¹ * ‖τ.coloredMatrix χ v‖) ^ (2 * q) :=
          pow_le_pow_left₀ (norm_nonneg _) (hnorm v) _
      _ = (c : ℝ) ^ (2 * q) * (∑ χ : τ.Coloring m d, (K : ℝ)⁻¹ * ‖τ.coloredMatrix χ v‖) ^ (2 * q) :=
          mul_pow _ _ _
      _ ≤ (c : ℝ) ^ (2 * q) * ∑ χ : τ.Coloring m d, (K : ℝ)⁻¹ * ‖τ.coloredMatrix χ v‖ ^ (2 * q) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.pow_arith_mean_le_arith_mean_pow Finset.univ _ _
            (fun _ _ => inv_nonneg.mpr hKpos.le) hw (fun _ _ => norm_nonneg _) _
      _ ≤ Z v := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hKpos.le)
          exact opNorm_pow_le_trace _ j
  have htr_int : ∀ χ, Integrable (tr χ) (gaussianSample d m) := by
    intro χ
    have h := (trace_coloredMatrix_isPolyFn χ n).integrable
    simpa only [tr, hn] using h
  have hZ : Integrable Z (gaussianSample d m) := by
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun χ _ => (htr_int χ).const_mul _
  refine (measure_le_of_pow_le _ (fun v => ‖τ.matrix v‖) Z (2 * q) (fun v => norm_nonneg _) hXZ hZ
    ht).trans (ENNReal.ofReal_le_ofReal ?_)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  -- the expectation of `Z`
  set Λ := (∏ v, τ.vertexWeight m d v) ^ q * (∏ v ∈ τ.isolatedSet, τ.vertexWeight m d v) ^ q
  set cnt := Fintype.card (Setoid ((Fin q × Fin 2) × τ.S)) *
    Fintype.card (Setoid ((Fin q × Fin 2) × τ.C)) * Λ
  have hw0R : (0 : ℝ) < (w0 : ℝ) ^ (q - 1) := by
    have : (1 : ℝ) ≤ w0 := by exact_mod_cast hw0pos
    positivity
  have htr_le : ∀ χ, (∫ v, tr χ v ∂gaussianSample d m) ≤
      (cnt : ℝ) / (w0 : ℝ) ^ (q - 1) * τ.closureMomentBound q d := by
    intro χ
    have h1 := integral_trace_coloredMatrix_le hd hproper χ n
    have h2 := closureCount_le (τ := τ) (q := n + 1) hm hd hw0
    rw [← hn] at h1 h2
    have h2' : (τ.closureCount m d q : ℝ) ≤ (cnt : ℝ) / (w0 : ℝ) ^ (q - 1) := by
      rw [le_div_iff₀ hw0R, mul_comm]
      exact_mod_cast h2
    simp only [tr]
    exact h1.trans (mul_le_mul_of_nonneg_right h2' (closureMomentBound_nonneg _ _))
  have hEZ : (∫ v, Z v ∂gaussianSample d m) = (c : ℝ) ^ (2 * q) *
      ∑ χ, (K : ℝ)⁻¹ * ∫ v, tr χ v ∂gaussianSample d m := by
    simp only [Z]
    rw [integral_const_mul, integral_finsetSum _ fun χ _ => (htr_int χ).const_mul _]
    simp only [integral_const_mul]
  rw [hEZ, separatorMomentBound]
  rw [mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ χ, (K : ℝ)⁻¹ * ∫ v, tr χ v ∂gaussianSample d m
      ≤ ∑ _χ : τ.Coloring m d, (K : ℝ)⁻¹ * ((cnt : ℝ) / (w0 : ℝ) ^ (q - 1) *
          τ.closureMomentBound q d) :=
        Finset.sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left (htr_le χ) (inv_nonneg.mpr hKpos.le)
    _ = (cnt : ℝ) / (w0 : ℝ) ^ (q - 1) * τ.closureMomentBound q d := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hKpos.ne', one_mul]

end Shape


/-! ## The minimum separator weight -/

namespace Shape

variable (τ : Shape) {m d : ℕ}

open Classical in
/-- The minimum weight of a vertex separator, with weight `m` per sample vertex and `d` per
coordinate vertex. -/
noncomputable def minSeparatorWeight (m d : ℕ) : ℕ :=
  (Finset.univ.filter τ.IsSeparator).inf' ⟨Finset.univ, by
    simpa [IsSeparator] using isVertexSeparator_univ τ.graph τ.leftSet τ.rightSet⟩
    fun X => ∏ v ∈ X, τ.vertexWeight m d v

theorem minSeparatorWeight_le {X : Finset (τ.S ⊕ τ.C)} (hX : τ.IsSeparator X) :
    τ.minSeparatorWeight m d ≤ ∏ v ∈ X, τ.vertexWeight m d v := by
  classical
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩)

theorem one_le_minSeparatorWeight (hm : 1 ≤ m) (hd : 1 ≤ d) : 1 ≤ τ.minSeparatorWeight m d := by
  classical
  obtain ⟨X, -, hX⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ.filter τ.IsSeparator)
    ⟨Finset.univ, by simpa [IsSeparator] using isVertexSeparator_univ τ.graph τ.leftSet τ.rightSet⟩
    (fun X => ∏ v ∈ X, τ.vertexWeight m d v)
  rw [minSeparatorWeight, hX]
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun v _ => by
    rcases v with a | b <;> simp [vertexWeight] <;> omega)

/-- **The separator norm bound at the minimum separator.** -/
theorem measure_opNorm_ge_le_minSeparator (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hS : Fintype.card τ.S ≤ m) (hC : Fintype.card τ.C ≤ d) (hproper : τ.IsProper d)
    (j : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v | t ≤ ‖τ.matrix v‖} ≤
      ENNReal.ofReal (τ.separatorMomentBound m d (2 ^ j) (τ.minSeparatorWeight m d) /
        t ^ (2 * 2 ^ j)) :=
  τ.measure_opNorm_ge_le_separator hm hd hS hC hproper (τ.one_le_minSeparatorWeight hm hd)
    (fun _ hX => τ.minSeparatorWeight_le hX) j ht

/-- The number of patterns in the moment bound, crudely: `(2q|S|)^{2q|S|} (2q|C|)^{2q|C|}`. -/
theorem card_setoid_closure_le (q : ℕ) :
    Fintype.card (Setoid ((Fin q × Fin 2) × τ.S)) * Fintype.card (Setoid ((Fin q × Fin 2) × τ.C)) ≤
      (2 * q * Fintype.card τ.S) ^ (2 * q * Fintype.card τ.S) *
        (2 * q * Fintype.card τ.C) ^ (2 * q * Fintype.card τ.C) := by
  have hS := card_setoid_le ((Fin q × Fin 2) × τ.S)
  have hC := card_setoid_le ((Fin q × Fin 2) × τ.C)
  rw [Nat.card_eq_fintype_card] at hS hC
  simp only [Fintype.card_prod, Fintype.card_fin] at hS hC
  rw [show 2 * q * Fintype.card τ.S = q * 2 * Fintype.card τ.S by ring,
    show 2 * q * Fintype.card τ.C = q * 2 * Fintype.card τ.C by ring]
  exact Nat.mul_le_mul hS hC

end Shape

/-- **Bipartite shapes are proper**: each edge is a single Hermite factor of positive degree. -/
theorem isProper_ofBipartite (τ : Graph.BipartiteShape) (d : ℕ) : (ofBipartite τ).IsProper d := by
  intro a b h
  change (if τ.index a b = 0 then 0 else {τ.index a b}) ≠ 0 at h
  change edgeMoment d (if τ.index a b = 0 then 0 else {τ.index a b}) = 0
  split_ifs at h ⊢ with h0
  · exact absurd rfl h
  · exact edgeMoment_singleton (Nat.pos_of_ne_zero h0)

end EllipsoidFitting.GraphMatrix
