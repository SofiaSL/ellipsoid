import graph.vertical.initial.hermite_wick
import graph.original.interval_kernel
import graph.exact_horizontal_chain_labels
import graph.tuple_chain_boundary_links
import graph.vertical.stem.row_depth_split

/-!
# Mp defect

This module collects the following parts, each in its own section:

- `child_transport`: Original proper child labels and slots of an initial vertical collision
- `mp_defect`: The initial MP forcing and both orientations of its horizontal input
-/

/-! ## `child_transport` -/

section

/-!
# Original proper child labels and slots of an initial vertical collision

Actual source labels restrict along the checked chain embeddings. Every child
remains injective; four separate root factors can repeat old sample or circle
labels. The source chain remains open, with both outer ports retained.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.InitialWrapHermite.ChildTransport

open Quantitative BipartiteShape FramedShape HorizontalChainGeometry
  HorizontalChainMoments HorizontalChainLabelsExact OriginalEstimatesProof
  HorizontalSpaceSupport

abbrev childShapes {n : ℕ} (ts : Fin (n + 2) → DerivationTree) :
    Fin (n + 2) → FramedShape := fun b => Cactus.encode (ts b)

abbrev source {n : ℕ} (ts : Fin (n + 2) → DerivationTree) : FramedShape :=
  chain (List.ofFn (childShapes ts))

theorem exists_children {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    ∃ (n : ℕ) (ts : Fin (n + 2) → DerivationTree),
      (∀ b, Cactus.Proper (ts b)) ∧ τ = source ts := by
  obtain ⟨j, hj, ts, hp, he⟩ := hτ
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm] at hn
  subst j
  exact ⟨n, ts, hp, he⟩

/-- The first actual join separates the two global source endpoints. -/
theorem source_row_endpoint_nonincidence {n : ℕ}
    (ts : Fin (n + 2) → DerivationTree) (a : ℕ) :
    (source ts).edge a 0 = 0 ∨ (source ts).edge a 1 = 0 := by
  have he : source ts = join (Cactus.encode (ts 0))
      (chain (List.ofFn (fun b : Fin (n + 1) => Cactus.encode (ts b.succ)))) := by
    have heta : Fin.cons (Cactus.encode (ts 0))
        (fun b : Fin (n + 1) => Cactus.encode (ts b.succ)) = childShapes ts := by
      funext b
      refine Fin.cases ?_ (fun u => ?_) b <;> rfl
    simpa only [heta] using chain_cons_eq n (Cactus.encode (ts 0))
      (fun b : Fin (n + 1) => Cactus.encode (ts b.succ))
  rw [he]
  by_cases ha : a < (Cactus.encode (ts 0)).squares
  · right
    simp [join, ha]
  · left
    simp [join, ha]

theorem row_endpoint_nonincidence {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (a : ℕ) : τ.edge a 0 = 0 ∨ τ.edge a 1 = 0 := by
  obtain ⟨n, ts, hp, rfl⟩ := exists_children hτ
  exact source_row_endpoint_nonincidence ts a

end EllipsoidFitting.Graph.InitialWrapHermite.ChildTransport

end

/-! ## `mp_defect` -/

section

/-!
# The initial MP forcing and both orientations of its horizontal input

The explicit initial error keeps the two actual boundary orientations.  Its
symmetry specialization agrees exactly with the later vertical MP error;
no estimate on either error is assumed.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalRepeatedRowSplit

open WrapTelescope MPForcedRecurrence

/-- The finite coefficient corrections and literal collision remainder at
the initial level, before requiring symmetry of its horizontal source. -/
noncomputable def generalInitialMPError (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat d :=
  (1 + γ - (rootPairCoefficient τ d + boundaryPairCoefficient τ.wrap d γ)) •
      τ.wrap.toShape.matrix v +
    ((γ - rootPairCoefficient τ d * boundaryPairCoefficient τ d γ) / 2) •
      (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) -
    verticalContractionRemainder τ v

/-- The actual initial forcing is the preceding MP mode plus its explicit
finite-label error, retaining both source boundary orientations. -/
theorem actualStemInitialDefect_eq_general (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hm : τ.squares + 1 ≤ m) (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    actualStemInitialDefect τ v γ =
      -(γ / 2) • (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) +
        generalInitialMPError τ v γ := by
  unfold actualStemInitialDefect
  change τ.wrap.wrap.toShape.matrix v -
    (offdiagLiftConstraint v (τ.wrap.toShape.matrix v) -
      (1 + γ) • τ.wrap.toShape.matrix v) = _
  rw [actual_wrap_mp_recurrence_general τ v γ hm hratio]
  ext i j
  simp only [generalInitialMPError, boundaryPairCoefficient, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end EllipsoidFitting.Graph.VerticalRepeatedRowSplit

end
