import graph.vertical.fresh.split_coefficient_measurable
import graph.horizontal.source
import proof.vertical.long_single

/-!
# Fresh split

This module collects the following parts, each in its own section:

- `fresh_split_source`
- `fresh_split_source_probability`
- `fresh_split_source_proxy`
- `fresh_split_variance`
-/

/-! ## `fresh_split_source` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof HorizontalSourceMoments HorizontalSpaceSupport
  VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening RadialRowDecoupling
  MPInsertion.GaussianIBP WrapProductBridge
variable {d m n k Dv : ℕ}

noncomputable def passiveEmbeddingEquiv (e : Fin n ↪ Fin m)
    (b : Fin m → Bool) (he : ∀i,b i=false ↔ i∈Set.range e) :
    (Fin k ↪ Fin n) ≃ {s : Fin k ↪ Fin m // ∀i,b (s i)=false} where
  toFun s := ⟨s.trans e,fun i=>(he _).mpr ⟨s i,rfl⟩⟩
  invFun s := ⟨fun i=>(Equiv.ofInjective e e.injective).symm
    ⟨s.val i,(he _).mp (s.property i)⟩,by
      intro i j hij
      have hh := congrArg (fun t=>((Equiv.ofInjective e e.injective) t).val) hij
      apply s.val.injective
      simpa only [Equiv.apply_symm_apply] using hh⟩
  left_inv s := by
    apply Function.Embedding.ext
    intro i
    change (Equiv.ofInjective e e.injective).symm
      ((Equiv.ofInjective e e.injective) (s i))=s i
    exact (Equiv.ofInjective e e.injective).symm_apply_apply (s i)
  right_inv s := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact congrArg Subtype.val ((Equiv.ofInjective e e.injective).apply_symm_apply _)

/-- Exact passive-label reindexing. No row is replaced by zero, and all
original Hermite factors remain evaluated on the selected passive sample. -/
theorem splitFreshSampleWeight_eq_passive_quadratic (τ : FramedShape)
    (e : Fin n ↪ Fin m) (b : Fin m → Bool)
    (he : ∀i,b i=false ↔ i∈Set.range e)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (hr : b r=true) :
    splitFreshSampleWeight τ v b r=
      v r ⬝ᵥ (τ.toShape.matrix (fun i=>v (e i)) *ᵥ v r) := by
  unfold splitFreshSampleWeight
  simp only [hr,true_and]
  rw [quadratic_graph_labeling_sum]
  calc
    _ = ∑s : {s : Fin τ.squares ↪ Fin m // ∀i,b (s i)=false},
        ∑c : Fin (τ.interior+2) ↪ Fin d,sourceColumnScalar τ v r s.val c := by
      calc
        _ = ∑s∈Finset.univ.filter (fun s : Fin τ.squares ↪ Fin m=>∀i,b (s i)=false),
            ∑c : Fin (τ.interior+2) ↪ Fin d,sourceColumnScalar τ v r s c := by
          rw [Finset.sum_filter]
        _ = _ := Finset.sum_subtype _ (by intro s;simp) _
    _ = _ := by
      symm
      apply Fintype.sum_equiv (passiveEmbeddingEquiv (k:=τ.squares) e b he)
      intro s
      apply Finset.sum_congr rfl
      intro c _
      rfl

/-- A finite enumeration of precisely the passive rows exists for every mask. -/
theorem exists_passiveSampleEmbedding (b : Fin m → Bool) :
    ∃n : ℕ, ∃e : Fin n ↪ Fin m, ∀i,b i=false ↔ i∈Set.range e := by
  let P := {i : Fin m // b i=false}
  let e : Fin (Fintype.card P) ↪ Fin m :=
    (Fintype.equivFin P).symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨Fintype.card P,e,?_⟩
  intro i
  constructor
  · intro hi
    refine ⟨(Fintype.equivFin P) ⟨i,hi⟩,?_⟩
    simp [e]
  · rintro ⟨j,rfl⟩
    exact ((Fintype.equivFin P).symm j).property

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `fresh_split_source_probability` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSourceMoments HorizontalSpaceSupport FreshBoundaryCovariance
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients
variable {d m n Dv T : ℕ}

/-- Selecting distinct original rows preserves the literal Gaussian sample
law. The selected sample need not use a contiguous interval of row indices. -/
theorem gaussianSample_select_measurePreserving (e : Fin n ↪ Fin m) :
    MeasurePreserving (fun v : Fin m → Fin d → ℝ=>fun i=>v (e i))
      (gaussianSample d m) (gaussianSample d n) := by
  have hi : iIndepFun (fun i (v : Fin m → Fin d → ℝ)=>v i) (gaussianSample d m) :=
    iIndepFun_pi (fun _=>measurable_id.aemeasurable)
  have hh := iIndepFun.map_fun_eq_pi_map
    (fun i : Fin n=>(measurable_pi_apply (e i)).aemeasurable) (hi.precomp e.injective)
  have hmarg (i : Fin n) :
      (gaussianSample d m).map (fun v=>v (e i))=gaussianPoint d :=
    (measurePreserving_eval (fun _ : Fin m=>gaussianPoint d) (e i)).map_eq
  simp_rw [hmarg] at hh
  exact ⟨by fun_prop,hh⟩

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end
