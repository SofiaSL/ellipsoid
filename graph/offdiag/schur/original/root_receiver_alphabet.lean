import graph.vertical.root.pair.reduced_continuation_charge
import graph.vertical.offdiag.actual_witness
import Mathlib.Algebra.BigOperators.Pi
import graph.offdiag.schur.root.h2_angular_receiver

/-!
# Root receiver alphabet

This module collects the following parts, each in its own section:

- `source_sample_opening`
- `root_receiver_alphabet`: For an actual original horizontal source, an output-root entering mate has an alphabet depending only on its original Hermite source rows and copy count. Free Gram length never enters this alphabet.
-/

/-! ## `source_sample_opening` -/

section

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick.OriginalSourceOpening
open CompressedLiftGram ProperRecursion WrapProductBridge

variable {d m : ℕ}

private theorem source_double_sum_fintype_transport {A B V : Type*} [AddCommMonoid V]
    {FA GA : Fintype A} {FB GB : Fintype B} (f : A → B → V) (t : V)
    (h : t=∑a∈@Finset.univ A FA,∑b∈@Finset.univ B FB,f a b) :
    t=∑a∈@Finset.univ A GA,∑b∈@Finset.univ B GB,f a b := by
  have ha : FA=GA := Subsingleton.elim _ _
  have hb : FB=GB := Subsingleton.elim _ _
  cases ha
  cases hb
  exact h

/-- This is the actual head/tail embedding bijection; the tail is the
unchanged original source sample labeling. -/
private def sourceHeadTailEquiv (n : ℕ) (α : Type*) :
    (Fin (n+1) ↪ α) ≃ Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s} where
  toFun S := ⟨S 0, Fin.Embedding.tail S, by
    rintro ⟨b, hb⟩
    have hh := congrArg Fin.val (S.injective hb)
    change (b : ℕ)+1=0 at hh
    omega⟩
  invFun p := Fin.Embedding.cons p.2.val p.2.property
  left_inv S := by
    apply Function.Embedding.ext
    intro b
    refine Fin.cases ?_ (fun r => ?_) b <;> rfl
  right_inv p := by
    rcases p with ⟨a,s,hs⟩
    rfl

private theorem source_sum_head_tail {n : ℕ} {α V : Type*}
    [Fintype α] [DecidableEq α] [AddCommMonoid V] (F : α → (Fin n ↪ α) → V) :
    (∑ S : Fin (n+1) ↪ α, F (S 0) (Fin.Embedding.tail S))=
      ∑ a : α, ∑ s : Fin n ↪ α,
        if a ∉ Set.range s then F a s else 0 := by
  calc
    _=∑ p : Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s},
        F p.1 p.2.val := by
      apply Fintype.sum_equiv (sourceHeadTailEquiv n α)
      intro S
      rfl
    _=∑ a : α, ∑ s : {s : Fin n ↪ α // a ∉ Set.range s},
        F a s.val := by rw [Fintype.sum_sigma]
    _=_ := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _=∑ s ∈ Finset.univ.filter (fun s : Fin n ↪ α => a ∉ Set.range s),
            F a s :=
          (Finset.sum_subtype _ (by intro s; simp) _).symm
        _=_ := by rw [Finset.sum_filter]

/-- The original source column with its two actual boundary coordinates. -/
noncomputable def sourceColumnScalar (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) : ℝ :=
  v a (c 0)*v a (c 1)*τ.toShape.labelingWeight v s c

noncomputable def sourceFreshSampleWeight (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m) : ℝ :=
  ∑ s : Fin τ.squares ↪ Fin m,
    if a ∉ Set.range s then
      ∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v a s c
    else 0

noncomputable def sourceOccupiedSampleWeight (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m) : ℝ :=
  ∑ s : Fin τ.squares ↪ Fin m,
    if a ∈ Set.range s then
      ∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v a s c
    else 0

/-- The fresh ROOT-PAIR sample vector is identified before applying any
matrix lift. This is stronger than equality of the offdiagonal lifts. -/
theorem rootPairFreshSampleWeight_eq_sourceFresh (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    rootPairFreshSampleWeight τ v=sourceFreshSampleWeight τ v := by
  change (∑ S : Fin (τ.squares+1) ↪ Fin m,
    (∑ c : Fin (τ.interior+2) ↪ Fin d,
      sourceColumnScalar τ v (S 0) (Fin.Embedding.tail S) c) • Pi.single (S 0) 1)=_
  calc
    _=∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
        if a ∉ Set.range s then
          (∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v a s c) • Pi.single a 1
        else 0 := by
      exact source_sum_head_tail
        (fun (a : Fin m) (s : Fin τ.squares ↪ Fin m) =>
          (∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v a s c) • Pi.single a (1 : ℝ))
    _=∑ a : Fin m, sourceFreshSampleWeight τ v a • Pi.single a 1 := by
      apply Finset.sum_congr rfl
      intro a _
      unfold sourceFreshSampleWeight
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro s _
      by_cases ha : a ∉ Set.range s <;> simp [ha]
    _=_ := (pi_eq_sum_univ' (sourceFreshSampleWeight τ v)).symm

/-- Pointwise source opening. Occupied samples are retained exactly; all
original coordinate collisions and source Hermite factors remain literal. -/
theorem constraint_source_sample_opening (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m) :
    constraintMap v (τ.toShape.matrix v) a=
      rootPairFreshSampleWeight τ v a+sourceOccupiedSampleWeight τ v a := by
  have hl : τ.toShape.left=(0 : Fin (τ.interior+2)) := by
    apply Fin.ext
    rfl
  have hr : τ.toShape.right=(1 : Fin (τ.interior+2)) := by
    apply Fin.ext
    change 1=1%(τ.interior+2)
    rw [Nat.mod_eq_of_lt (by omega : 1 < τ.interior+2)]
  have hfull : constraintMap v (τ.toShape.matrix v) a=
      ∑ s : Fin τ.squares ↪ Fin m,
        ∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v a s c := by
    have hh:=constraint_graph_labeling_sum τ.toShape v a
    simp only [hl,hr] at hh
    exact source_double_sum_fintype_transport
      (fun (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) =>
        sourceColumnScalar τ v a s c) _ hh
  rw [hfull,rootPairFreshSampleWeight_eq_sourceFresh]
  unfold sourceFreshSampleWeight sourceOccupiedSampleWeight
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases ha : a ∈ Set.range s <;> simp [ha]

/-- The requested SAMPLE VECTOR identity, valid even when d=0 or m=0. -/
theorem constraint_source_vector_opening (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    constraintMap v (τ.toShape.matrix v)=
      rootPairFreshSampleWeight τ v+sourceOccupiedSampleWeight τ v := by
  funext a
  exact constraint_source_sample_opening τ v a

/-- Polynomiality is proved on the literal original Hermite labeling. -/
theorem sourceColumnScalar_isPolyFn (τ : FramedShape) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => sourceColumnScalar τ v a s c) :=
  ((IsPolyFn.coord a (c 0)).mul (IsPolyFn.coord a (c 1))).mul
    (τ.toShape.labelingWeight_isPolyFn s c)

theorem sourceFreshSampleWeight_isPolyFn (τ : FramedShape) (a : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => sourceFreshSampleWeight τ v a) := by
  unfold sourceFreshSampleWeight
  apply IsPolyFn.sum
  intro s _
  by_cases ha : a ∉ Set.range s
  · simp only [ite_eq_left ha]
    exact IsPolyFn.sum _ (fun c _ => sourceColumnScalar_isPolyFn τ a s c)
  · simp only [ite_eq_right ha]
    exact IsPolyFn.const 0

theorem rootPairFreshSampleWeight_isPolyFn (τ : FramedShape) (a : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => rootPairFreshSampleWeight τ v a) := by
  simpa only [rootPairFreshSampleWeight_eq_sourceFresh] using
    (sourceFreshSampleWeight_isPolyFn (d:=d) τ a)

end EllipsoidFitting.Graph.VerticalRootPairWick.OriginalSourceOpening

end
