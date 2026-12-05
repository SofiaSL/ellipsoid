import graph.first.exit
import graph.truncation_variance
import quantitative.variance_chebyshev
import linalg.psd

/-!
# Scaling

This module collects the following parts, each in its own section:

- `assembly`: Proper horizontal and vertical graph operations
- `scaling`: Normalizing proper horizontal concatenations
-/

/-! ## `assembly` -/

section

/-!
# Proper horizontal and vertical graph operations

`properHorizontalChain f j` is the formal combination of horizontal
concatenations of all ordered `j`-tuples of supported children of `f`, and
`properHorizontalPolynomial` sums its arities `j ≥ 2` against the polynomial
coefficients. `properVerticalLift` attaches the terminal square and every
allowed alternating MP stem, and `verticalSeed` is the zero-arity term. A term
of the proper step with a nonempty child tuple encodes exactly as the stem of
the wrapped horizontal chain (`encode_assembled_nonempty`). The last part
bounds the vertex counts of all supported horizontal graphs.

The identity expressing the evaluated step through these operations is
`evaluate_step_eq_lifted_polynomial` in `graph/proper/correction.lean`.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperRecursion

open Quantitative

@[simp] theorem evaluate_derivation_single {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (t : DerivationTree) (a : ℝ) :
    evaluate v (Finsupp.single t a) = a • (Cactus.encode t).toShape.matrix v := by
  simp [evaluate]

/-- The graph term really is the horizontal concatenation of the child graphs,
followed by the terminal wrap and the selected vertical path. -/
theorem encode_assembled_nonempty (f : DerivationTree →₀ ℝ) (l j : ℕ)
    (hj : 0 < j) (children : Fin j → f.support) :
    Cactus.encode (.node l (List.ofFn (fun i => (children i).val))) =
      FramedShape.stem l (FramedShape.wrap (FramedShape.chain
        (List.ofFn (fun i => Cactus.encode (children i).val)))) := by
  rw [Cactus.encode, List.map_ofFn]
  simp only [Function.comp_def]
  have hne : (List.ofFn (fun i => Cactus.encode (children i).val)) ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at hl
    omega
  cases h : List.ofFn (fun i => Cactus.encode (children i).val) with
  | nil => exact (hne h).elim
  | cons q qs => rfl

/-- Formal combinations retain the frame needed for the terminal wrap. -/
abbrev FramedCombination := FramedShape →₀ ℝ

/-- The actual proper horizontal concatenation of `j` copies of a finite
expansion, with every ordered supported child tuple and its product coefficient.

Component: Vertical records. -/
noncomputable def properHorizontalChain (f : DerivationTree →₀ ℝ) (j : ℕ) :
    FramedCombination :=
  ∑ children : Fin j → f.support,
    Finsupp.single (FramedShape.chain (List.ofFn (fun i => Cactus.encode (children i).val)))
      (∏ i, f (children i).val)

/-- Evaluate a formal horizontal graph combination as its actual graph matrix. -/
noncomputable def evaluateFramed {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun q => q.toShape.matrix v)

/-- Add the terminal square and every allowed alternating MP stem. This is
linear in the input graph combination and independent of the size cutoff.

Component: Vertical records. -/
noncomputable def properVerticalLift {d m : ℕ} (v : Fin m → Fin d → ℝ) (L : ℕ) :
    FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun q => ∑ l : Fin (L + 1),
    (-1 : ℝ) ^ l.val • (FramedShape.stem l.val (FramedShape.wrap q)).toShape.matrix v)

/-- The zero-arity seed, with the same alternating MP path truncation.

Component: Vertical records. -/
noncomputable def verticalSeed {d m : ℕ} (v : Fin m → Fin d → ℝ) (L : ℕ) : Mat d :=
  ∑ l : Fin (L + 1),
    (-1 : ℝ) ^ l.val • (FramedShape.stem l.val FramedShape.leaf).toShape.matrix v

/-- The nonlinear proper horizontal polynomial, retaining the geometric
frames on which the vertical lift acts.

Component: Vertical records. -/
noncomputable def properHorizontalPolynomial (b : ℕ → ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) : FramedCombination :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => 2 ≤ j.val),
    b j.val • properHorizontalChain f j.val

/-- The proper horizontal polynomial evaluates to its concrete finite
combination of horizontally concatenated graph matrices. -/
theorem evaluate_properHorizontalPolynomial {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) :
    evaluateFramed v (properHorizontalPolynomial b D f) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => 2 ≤ j.val),
        b j.val • evaluateFramed v (properHorizontalChain f j.val) := by
  simp only [properHorizontalPolynomial, map_sum, map_smul]

/-- The horizontal tuple has exactly the sum of its children's square costs. -/
theorem horizontalChain_squares (f : DerivationTree →₀ ℝ) (j : ℕ)
    (children : Fin j → f.support) :
    (FramedShape.chain (List.ofFn (fun i => Cactus.encode (children i).val))).squares =
      ∑ i, (children i).val.cost := by
  simp only [FramedShape.chain_squares, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, Cactus.encode_squares]

/-- The genuine nonempty horizontal chain has the exact balanced vertex count. -/
theorem horizontalChain_vertexCount (f : DerivationTree →₀ ℝ) (j : ℕ)
    (hj : 0 < j) (children : Fin j → f.support) :
    (FramedShape.chain (List.ofFn (fun i => Cactus.encode (children i).val))).toShape.vertexCount =
      3 * (∑ i, (children i).val.cost) + 1 := by
  have hne : (List.ofFn (fun i => Cactus.encode (children i).val)) ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at hl
    omega
  have hb := FramedShape.chain_balanced hne (by
    simp only [List.forall_mem_ofFn_iff]
    exact fun i => Cactus.encode_balanced (children i).val)
  have hs := horizontalChain_squares f j children
  unfold FramedShape.Balanced at hb
  simp only [BipartiteShape.vertexCount, FramedShape.toShape_squares,
    FramedShape.toShape_circles]
  omega

/-- Every actual child tuple satisfies the inherited total-size budget. -/
theorem tuple_sum_cost_le (f : DerivationTree →₀ ℝ) (S : ℕ)
    (hf : ∀ t ∈ f.support, t.cost ≤ S) (j : ℕ) (children : Fin j → f.support) :
    (∑ i, (children i).val.cost) ≤ j * S := by
  calc
    _ ≤ ∑ _i : Fin j, S := Finset.sum_le_sum (fun i _ => hf _ (children i).property)
    _ = _ := by simp

theorem horizontalChain_vertexCount_le (f : DerivationTree →₀ ℝ) (S : ℕ)
    (hf : ∀ t ∈ f.support, t.cost ≤ S) (j : ℕ) (hj : 0 < j)
    (children : Fin j → f.support) :
    (FramedShape.chain (List.ofFn (fun i => Cactus.encode (children i).val))).toShape.vertexCount ≤
      3 * (j * S) + 1 := by
  rw [horizontalChain_vertexCount f j hj children]
  have h := tuple_sum_cost_le f S hf j children
  omega

/-- All support vertices in a formal horizontal combination come from one
of the actual supported tuples, even when different tuples yield equal graphs. -/
theorem properHorizontalChain_support_exists (f : DerivationTree →₀ ℝ) (j : ℕ)
    (q : FramedShape) (hq : q ∈ (properHorizontalChain f j).support) :
    ∃ children : Fin j → f.support,
      FramedShape.chain (List.ofFn (fun i => Cactus.encode (children i).val)) = q := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp hq
  simp only [properHorizontalChain, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro children hc
  apply Finsupp.single_eq_of_ne'
  exact fun he => hn ⟨children, he⟩

theorem properHorizontalChain_support_vertexCount (f : DerivationTree →₀ ℝ) (S : ℕ)
    (hf : ∀ t ∈ f.support, t.cost ≤ S) (j : ℕ) (hj : 0 < j)
    (q : FramedShape) (hq : q ∈ (properHorizontalChain f j).support) :
    q.toShape.vertexCount ≤ 3 * (j * S) + 1 := by
  obtain ⟨children, rfl⟩ := properHorizontalChain_support_exists f j q hq
  exact horizontalChain_vertexCount_le f S hf j hj children

/-- Summing polynomial arities creates no graph outside an actual horizontal
child tuple; coefficient cancellation can only remove support. -/
theorem properHorizontalPolynomial_support_exists (b : ℕ → ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) (q : FramedShape)
    (hq : q ∈ (properHorizontalPolynomial b D f).support) :
    ∃ j : Fin (D + 1), 2 ≤ j.val ∧ q ∈ (properHorizontalChain f j.val).support := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp hq
  simp only [properHorizontalPolynomial, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have hnot : q ∉ (properHorizontalChain f j.val).support :=
    fun hq => hn ⟨j, (Finset.mem_filter.mp hj).2, hq⟩
  rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]

/-- The entire actual horizontal polynomial has the same quadratic vertex
bound as its individual tuple terms. -/
theorem properHorizontalPolynomial_support_vertexCount (b : ℕ → ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) (S : ℕ) (hf : ∀ t ∈ f.support, t.cost ≤ S)
    (q : FramedShape) (hq : q ∈ (properHorizontalPolynomial b D f).support) :
    q.toShape.vertexCount ≤ 3 * (D * S) + 1 := by
  obtain ⟨j, hj, hq⟩ := properHorizontalPolynomial_support_exists b D f q hq
  have h := properHorizontalChain_support_vertexCount f S hf j.val (by omega) q hq
  have hm := Nat.mul_le_mul_right S (Nat.le_of_lt_succ j.isLt)
  omega

end EllipsoidFitting.Graph.ProperRecursion

end

/-! ## `scaling` -/

section

/-!
# Normalizing proper horizontal concatenations

The actual finite tuple construction is homogeneous in its child expansion.
Together with the variance-polynomial normalization this transports the original
unit-variance semicircle estimate to an arbitrary positive retained variance.
-/

open Polynomial Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative

theorem leadingVariance_smul (γ c : ℝ) (f : DerivationTree →₀ ℝ) :
    leadingVariance γ (c • f) = c ^ 2 * leadingVariance γ f := by
  by_cases hc : c = 0
  · simp [hc, leadingVariance]
  · simp only [leadingVariance, Finsupp.support_smul_eq hc, Finsupp.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro u hu
    ring

end EllipsoidFitting.Graph.ProperRecursion

end
