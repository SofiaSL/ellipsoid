import refactor.graph_matrices.examples
import graph.trace.overlap

/-!
# Test: the horizontal trace moment, re-derived from the library

`integral_matrixProduct_trace_overlap` (`graph/trace/overlap.lean`) is the exact overlap formula of
the horizontal trace world:

`E tr(M_{τ₀} ⋯ M_{τ_{k-1}}) = Σ_p overlapWeight d m p`,

summed over the trace overlap patterns `p`, with `overlapWeight` two descending factorials times a
product of scalar Gaussian moments, one for each pair of a square class and a circle class.

Here the same statement is proved through the library:

1. the vertices of the word form one shape, the disjoint union `traceWord τ` of the factors
   (`Shape.sigma`), and the weight of a trace labeling is its weight (`traceOccurrenceLabeling_weight`);
2. grouping labelings by pattern, the trace is the sum of the values of the quotient shapes
   (`trace_word_eq_sum_values`, from `Shape.sum_overlapLabelings_value`);
3. each value has expectation `(m)_{|S/p|} (d)_{|C/p|} ∏ edgeMoment` (`integral_trace_word`, from
   `Shape.integral_value`);
4. the existing scalar moment of a pattern is the edge-moment product of its quotient shape
   (`overlapMoment_eq`), so the two statements agree (`integral_matrixProduct_trace_overlap'`).

Only the deterministic expansion of the trace into trace labelings,
`matrixProduct_trace_eq_occurrenceLabelings`, is taken from the existing code: the library's own
word expansion (`Comb.mul` iterated, then `Comb.trace_matrix`) groups patterns factor by factor and
gives the same total with a different indexing.
-/

open MeasureTheory
open scoped BigOperators NNReal

namespace EllipsoidFitting.GraphMatrix

open EllipsoidFitting.Graph EllipsoidFitting.Graph.OriginalEstimatesProof

variable {k d m : ℕ}

/-- The vertices of a trace word: the disjoint union of its factors. -/
abbrev traceWord (τ : Fin k → BipartiteShape) : Shape := Shape.sigma fun i => ofBipartite (τ i)

/-- The weight of a trace labeling is its weight as a labeling of `traceWord τ`. -/
theorem traceOccurrenceLabeling_weight (τ : Fin k → BipartiteShape)
    (l : TraceOccurrenceLabeling τ d m) (v : Fin m → Fin d → ℝ) :
    l.weight v = (traceWord τ).weight v l.square l.circle := by
  rw [Shape.weight_sigma]
  refine Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  exact (edgeProduct_ofBipartite d _ _).symm

/-- **The trace of a word is a sum of quotient values.** -/
theorem trace_word_eq_sum_values (τ : Fin k → BipartiteShape) (v : Fin m → Fin d → ℝ)
    (hk : 0 < k) :
    (List.ofFn (fun i => (τ i).matrix v)).prod.trace =
      ∑ p : TraceOverlapPattern τ, ((traceWord τ).quotient p.square p.circle).value v := by
  rw [matrixProduct_trace_eq_occurrenceLabelings τ v hk]
  simp_rw [traceOccurrenceLabeling_weight]
  exact (traceWord τ).sum_overlapLabelings_value (traceConstraints τ) v

/-- **The expected trace of a word**, in the library's terms. -/
theorem integral_trace_word (τ : Fin k → BipartiteShape) (hk : 0 < k) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i => (τ i).matrix v)).prod.trace
      ∂gaussianSample d m) =
      ∑ p : TraceOverlapPattern τ, (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) *
        ((traceWord τ).quotient p.square p.circle).edgeMomentProduct d := by
  simp_rw [trace_word_eq_sum_values τ _ hk]
  rw [integral_finsetSum _ fun p _ => Shape.value_integrable _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Shape.integral_value]
  simp only [← Nat.card_eq_fintype_card]
  rfl

/-- **The existing scalar moment of a pattern is the edge-moment product of its quotient.** -/
theorem overlapMoment_eq (τ : Fin k → BipartiteShape) (p : TraceOverlapPattern τ) :
    overlapMoment d p = ((traceWord τ).quotient p.square p.circle).edgeMomentProduct d := by
  classical
  unfold overlapMoment Shape.edgeMomentProduct
  refine Finset.prod_congr rfl fun A _ => Finset.prod_congr rfl fun B _ => ?_
  show _ = ∫ x, edgeProduct d (((traceWord τ).quotient p.square p.circle).deg A B) x ∂coordinateLaw d
  congr 1
  funext x
  -- Both integrands are the product, over all pairs of vertices, of the factors on the class pair.
  let H : (traceWord τ).S → (traceWord τ).C → ℝ := fun a y =>
    if Quotient.mk p.square a = A ∧ Quotient.mk p.circle y = B then
      edgeProduct d ((traceWord τ).deg a y) x else 1
  have hR : edgeProduct d (((traceWord τ).quotient p.square p.circle).deg A B) x =
      ∏ a, ∏ y, H a y := by
    show edgeProduct d (∑ a ∈ Finset.univ.filter (fun a => Quotient.mk p.square a = A),
      ∑ y ∈ Finset.univ.filter (fun y => Quotient.mk p.circle y = B), (traceWord τ).deg a y) x = _
    simp_rw [Shape.edgeProduct_finset_sum, Finset.prod_filter]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases hA : Quotient.mk p.square a = A <;> simp [H, hA]
  have hL : (∏ a, ∏ y, H a y) =
      ∏ i, ∏ b : Fin (τ i).squares, ∏ e : Fin (τ i).circles,
        if Quotient.mk p.square ⟨i, b⟩ = A ∧ Quotient.mk p.circle ⟨i, e⟩ = B
        then (sampleHermite d ((τ i).index b e)).eval x else 1 := by
    change (∏ a : Σ i, Fin (τ i).squares, ∏ y : Σ i, Fin (τ i).circles, H a y) = _
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun b _ => ?_
    rw [Fintype.prod_sigma, Finset.prod_eq_single i]
    · refine Finset.prod_congr rfl fun e _ => ?_
      show (if _ then edgeProduct d ((traceWord τ).deg ⟨i, b⟩ ⟨i, e⟩) x else 1) = _
      rw [Shape.sigma_deg_self, edgeProduct_ofBipartite]
    · intro j _ hj
      exact Finset.prod_eq_one fun e _ => by
        show (if _ then edgeProduct d ((traceWord τ).deg ⟨i, b⟩ ⟨j, e⟩) x else 1) = 1
        rw [Shape.sigma_deg_of_ne _ (Ne.symm hj), edgeProduct_zero, ite_self]
    · exact fun h => (h (Finset.mem_univ i)).elim
  rw [hR, hL]

/-- **The existing theorem, re-derived.** The same statement as
`integral_matrixProduct_trace_overlap`, proved through the library. -/
theorem integral_matrixProduct_trace_overlap' (τ : Fin k → BipartiteShape) (hk : 0 < k) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i => (τ i).matrix v)).prod.trace
      ∂gaussianSample d m) =
      ∑ p : TraceOverlapPattern τ, overlapWeight d m p := by
  rw [integral_trace_word τ hk]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← overlapMoment_eq]
  rfl

end EllipsoidFitting.GraphMatrix
