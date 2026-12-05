import graph.horizontal.interval_labels
import graph.partially_centered_trace_overlap
import graph.horizontal.backtrack
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Copy support excess

This module collects the following parts, each in its own section:

- `backtrack_centering_groups`: The matched original pair is exactly its marked Gaussian group
- `copy_hitting_support`: Actual S supports inherit the one-local-position-per-copy count
- `copy_support_excess`: Actual S support spends global positions only above the copy gap
-/

/-! ## `backtrack_centering_groups` -/

section

/-!
# The matched original pair is exactly its marked Gaussian group

A two-block group uses the original factor labelings. On an actual full
backtrack its product is the square of the first tail factor, and its mean
is that factor's exact Hermite norm. Thus partial centering acts on the
matched pair while all other original groups stay random.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open BipartiteShape FramedShape HorizontalJoin

noncomputable def TraceOccurrenceLabeling.factorWeight {K d m : ℕ}
    {τ : Fin K → BipartiteShape} (l : TraceOccurrenceLabeling τ d m)
    (i : Fin K) (v : Fin m → Fin d → ℝ) : ℝ :=
  (τ i).labelingWeight v ⟨fun a => l.square ⟨i,a⟩,l.square_injective i⟩
    ⟨fun b => l.circle ⟨i,b⟩,l.circle_injective i⟩

theorem TraceOccurrenceLabeling.copyWeight_eq_factorProduct {K d m : ℕ}
    {τ : Fin K → BipartiteShape} (l : TraceOccurrenceLabeling τ d m)
    {G : Type*} (group : Fin K → G) (g : G) (v : Fin m → Fin d → ℝ) :
    l.copyWeight group g v=∏ i, if group i=g then l.factorWeight i v else 1 := by
  unfold TraceOccurrenceLabeling.copyWeight
  simp only [Fintype.prod_sigma,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : group i=g
  · simp only [hi,ite_true,TraceOccurrenceLabeling.factorWeight,BipartiteShape.labelingWeight,
      Function.Embedding.coeFn_mk]
  · simp only [hi,ite_false,Finset.prod_const_one]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `copy_hitting_support` -/

section

/-! # Actual S supports inherit the one-local-position-per-copy count -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MarkedCopyWords

abbrev AddressedCopyHittingSet (k n e : ℕ) (copy : Fin k → Fin n) :=
  {S : Finset (Fin k) // S.card = n+e ∧ ∀ c, ∃ i ∈ S, copy i = c}

/-- The actual middle support supplies the required copy-hitting set,
using the already proved genuine S gap on each minimal marked copy. -/
noncomputable def actualMiddleCopySupport {k n : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (copy : Fin k → Fin n)
    (hgap : ∀ c, ∃ i, copy i = c ∧ MiddleBlockStep p i) :
    AddressedCopyHittingSet k n (middleStepCount p-n) copy := by
  have hc := card_copies_le_middleStepCount p copy hgap
  simp only [Fintype.card_fin] at hc
  refine ⟨Finset.univ.filter (MiddleBlockStep p),?_,?_⟩
  · change middleStepCount p = n+(middleStepCount p-n)
    omega
  · intro c
    obtain ⟨i,hic,hi⟩ := hgap c
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,hic⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.MarkedCopyWords

end

/-! ## `copy_support_excess` -/

section

/-! # Actual S support spends global positions only above the copy gap -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MarkedCopyWords

/-- The copy gap supplies 2q local primary positions. Every remaining S
position is paid by excess deficit, with no extra q-degree at zero excess. -/
theorem actualMiddleCopySupport_excess_le {k q δ : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) (h : overlapMoment d p ≠ 0)
    (hδ : dimensionDeficit ts p ≤ (δ : ℤ))
    (copy : Fin k → Fin (2*q))
    (hgap : ∀ c, ∃ i, copy i = c ∧ MiddleBlockStep p i) :
    middleStepCount p-2*q ≤ 2*(δ-q) := by
  have hc := card_copies_le_middleStepCount p copy hgap
  simp only [Fintype.card_fin] at hc
  have hs := middleStepCount_le_twice_deficit ts d p h
  have hn : (middleStepCount p : ℤ) ≤ 2*(δ : ℤ) := by omega
  have hn' : middleStepCount p ≤ 2*δ := by exact_mod_cast hn
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.MarkedCopyWords

end
