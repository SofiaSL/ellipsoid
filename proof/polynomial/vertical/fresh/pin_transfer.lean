import graph.polynomial.vertical.masked_coefficient_bound
import proof.polynomial.vertical.recurrent.used
import proof.vertical.fresh_split

/-! # Testing a signed framed source on the fresh rows of the original sample -/
open Filter MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open Quantitative ProperRecursion OriginalEstimatesProof RadialRowDecoupling
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal GramRankOne
  VerticalLongNormalOccupied VerticalRepeatedRowSplit FreshBoundaryCovariance MPInsertion.GaussianIBP
  VerticalRootPairWick HorizontalSourceMoments VerticalLongFiniteCoefficients VerticalTailVariance
variable {d m n k : ℕ}

/-- Disjoint row selections from the same Gaussian sample have the product
law, even when neither set of row labels is contiguous. -/
theorem selected_blocks_preserving (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m) (hef : ∀a b,e a≠f b) :
    MeasurePreserving (fun v : Fin m → Fin d → ℝ => (fun a => v (e a),fun b => v (f b)))
      (gaussianSample d m) ((gaussianSample d n).prod (gaussianSample d k)) := by
  let g : Fin n ⊕ Fin k → Fin m := Sum.elim e f
  have hg : Function.Injective g := by
    intro a b h
    cases a with
    | inl a => cases b with
      | inl b => exact congrArg _ (e.injective h)
      | inr b => exact (hef a b h).elim
    | inr a => cases b with
      | inl b => exact (hef b a h.symm).elim
      | inr b => exact congrArg _ (f.injective h)
  have hi : iIndepFun (fun i (v : Fin m → Fin d → ℝ) => v i) (gaussianSample d m) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hh := iIndepFun.map_fun_eq_pi_map
    (fun i : Fin n ⊕ Fin k => (measurable_pi_apply (g i)).aemeasurable) (hi.precomp hg)
  have hmarg (i : Fin n ⊕ Fin k) : (gaussianSample d m).map (fun v => v (g i))=gaussianPoint d :=
    (measurePreserving_eval (fun _ : Fin m => gaussianPoint d) (g i)).map_eq
  simp_rw [hmarg] at hh
  have hsel : MeasurePreserving (fun v : Fin m → Fin d → ℝ => fun i => v (g i)) (gaussianSample d m)
      (Measure.pi fun _ : Fin n ⊕ Fin k => gaussianPoint d) := ⟨by fun_prop,hh⟩
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => gaussianPoint d)).comp hsel

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
