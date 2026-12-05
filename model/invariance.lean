import model.basic
import graph.construction_parameters

/-!
# Invariance

This module collects the following parts, each in its own section:

- `gaussian_sample_event`: Events holding with high probability for Gaussian sample-size sequences
- `basic`: Basic facts about the random model
- `measurable`: Measurability of the fitting event
- `invariance`: Invariances of the fitting property and equivalent random models
-/

/-! ## `gaussian_sample_event` -/

section

/-! # Events holding with high probability for Gaussian sample-size sequences -/

open Filter Topology MeasureTheory
namespace EllipsoidFitting

/-- The probability of failure of a dimension-dependent Gaussian sample event tends to zero. -/
def GaussianSampleGood {m : ℕ → ℕ} (e : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Prop) : Prop :=
  Tendsto (fun d => gaussianSample d (m d) {v | ¬ e d v}) atTop (𝓝 0)

theorem GaussianSampleGood.and {m : ℕ → ℕ} {e f : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Prop}
    (he : GaussianSampleGood e) (hf : GaussianSampleGood f) : GaussianSampleGood (fun d v => e d v ∧ f d v) := by
  have h := he.add hf
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _ => zero_le)
  apply Eventually.of_forall
  intro d
  apply le_trans (measure_mono ?_) (measure_union_le {v | ¬e d v} {v | ¬f d v})
  intro v hv
  by_cases he : e d v
  · exact Or.inr fun hf => hv ⟨he,hf⟩
  · exact Or.inl he

theorem GaussianSampleGood.mono {m : ℕ → ℕ} {e f : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Prop}
    (he : GaussianSampleGood e) (h : ∀ᶠ d in atTop, ∀ v, e d v → f d v) : GaussianSampleGood f := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (Eventually.of_forall fun _ => zero_le)
  exact h.mono (fun d hd => measure_mono fun v hv => fun hgood => hv (hd v hgood))

end EllipsoidFitting

end

/-! ## `basic` -/

section

/-!
# Basic facts about the random model

The Gaussian laws of `model/basic.lean` are probability measures, and `noFitProb` is the
probability of the complementary event (no fitting ellipsoid).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EllipsoidFitting

instance (d : ℕ) : IsProbabilityMeasure (gaussianPoint d) := by
  unfold gaussianPoint; infer_instance

instance (d m : ℕ) : IsProbabilityMeasure (gaussianSample d m) := by
  unfold gaussianSample; infer_instance

/-- The probability that `m` i.i.d. `𝒩(0, I_d / d)` points in `ℝᵈ` do **not** lie on any
common centered ellipsoid. -/
noncomputable def noFitProb (d m : ℕ) : ℝ≥0∞ :=
  gaussianSample d m {v | ¬ HasEllipsoidFit v}

end EllipsoidFitting

end

/-! ## `measurable` -/

section

/-!
# Measurability of the fitting event

The event `{v | HasEllipsoidFit v}` is the projection of the closed set
`{(v, Λ) | Λ ⪰ 0, ∀ i, vᵢᵀ Λ vᵢ = 1}`; the ambient space is σ-compact, so the projection is
σ-compact, hence Borel. Consequently `noFitProb = 1 − fitProb`.

## Main statements

* `measurableSet_hasEllipsoidFit`
* `noFitProb_eq : noFitProb d m = 1 - fitProb d m`
* `tendsto_fitProb_one_iff`
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-- `Mat d` (with the product topology) is σ-compact. -/
instance instSigmaCompactSpaceMat : SigmaCompactSpace (Mat d) :=
  inferInstanceAs (SigmaCompactSpace (Fin d → Fin d → ℝ))

/-- σ-compact sets in a Hausdorff space with opens-measurable σ-algebra are measurable. -/
private theorem isSigmaCompact_measurableSet {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] {s : Set X}
    (hs : IsSigmaCompact s) : MeasurableSet s := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- The fitting event is (Borel) measurable.

Paper: Measurability of the fit event, implicit in Theorems 1.1/1.2. -/
theorem measurableSet_hasEllipsoidFit (d m : ℕ) :
    MeasurableSet {v : Fin m → Fin d → ℝ | HasEllipsoidFit v} := by
  set C : Set ((Fin m → Fin d → ℝ) × Mat d) :=
    {p | p.2.PosSemidef} ∩ ⋂ i, {p | p.1 i ⬝ᵥ (p.2 *ᵥ p.1 i) = 1} with hC
  have hCc : IsClosed C := by
    refine IsClosed.inter (isClosed_setOfPred_posSemidef.preimage continuous_snd)
      (isClosed_iInter fun i => isClosed_eq ?_ continuous_const)
    have h1 : Continuous fun p : (Fin m → Fin d → ℝ) × Mat d => p.1 i :=
      (continuous_apply i).comp continuous_fst
    exact h1.dotProduct (continuous_snd.matrix_mulVec h1)
  have hS : {v : Fin m → Fin d → ℝ | HasEllipsoidFit v} = Prod.fst '' C := by
    ext v
    simp [HasEllipsoidFit, IsFittingEllipsoid, hC]
  rw [hS]
  exact isSigmaCompact_measurableSet
    ((isSigmaCompact_univ.of_isClosed_subset hCc (Set.subset_univ _)).image continuous_fst)

/-- `noFitProb = 1 − fitProb`. -/
theorem noFitProb_eq (d m : ℕ) : noFitProb d m = 1 - fitProb d m :=
  prob_compl_eq_one_sub (measurableSet_hasEllipsoidFit d m)

/-- `fitProb ≤ 1`. -/
theorem fitProb_le_one (d m : ℕ) : fitProb d m ≤ 1 := prob_le_one

/-- `noFitProb ≤ 1`. -/
theorem noFitProb_le_one (d m : ℕ) : noFitProb d m ≤ 1 := prob_le_one

/-- For a sequence `x` in `[0, 1] ⊆ ℝ≥0∞`, `1 - x → 1` iff `x → 0`. -/
private theorem tendsto_one_sub_iff_of_le_one {α : Type*} {l : Filter α} {x : α → ℝ≥0∞}
    (hx : ∀ a, x a ≤ 1) :
    Tendsto (fun a => 1 - x a) l (𝓝 1) ↔ Tendsto x l (𝓝 0) := by
  constructor
  · intro h
    have h' := ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl ENNReal.one_ne_top)
    simp only [tsub_self] at h'
    refine h'.congr fun a => ?_
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (hx a)
  · intro h
    have h' := ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl ENNReal.one_ne_top)
    simpa only [tsub_zero] using h'

/-- The fit probability tends to `1` iff the no-fit probability tends to `0`. -/
theorem tendsto_fitProb_one_iff (m : ℕ → ℕ) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) ↔
      Tendsto (fun d => noFitProb d (m d)) atTop (𝓝 0) := by
  have h : ∀ d, fitProb d (m d) = 1 - noFitProb d (m d) := fun d => by
    rw [noFitProb_eq, ENNReal.sub_sub_cancel ENNReal.one_ne_top (fitProb_le_one d (m d))]
  simp_rw [h]
  exact tendsto_one_sub_iff_of_le_one fun d => noFitProb_le_one d (m d)

end EllipsoidFitting

end

/-! ## `invariance` -/

section

/-!
# Invariances of the fitting property and equivalent random models

* Fitting is invariant under nonzero scaling, and the symmetry requirement in `PosSemidef`
  costs nothing.
* Hence `fitProb` can be computed with i.i.d. *standard* Gaussian points (the first sentence of
  Section 1 says "standard normal", while Theorems 1.1 and 1.2 use `𝒩(0, I_d/d)`).
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-! ### Invariances of the fitting property -/

/-- `𝒩(0, I_d / d)` is the image of `𝒩(0, I_d)` under `x ↦ x / √d` (for every `d`; at `d = 0`
both sides are the Dirac mass at `0`). -/
theorem gaussianPoint_eq_map_smul :
    gaussianPoint d = (Measure.pi fun _ : Fin d => gaussianReal 0 1).map
      (fun x => (Real.sqrt d)⁻¹ • x) := by
  have hf : (fun x : Fin d → ℝ => (Real.sqrt d)⁻¹ • x) =
      fun x i => (fun y : ℝ => (Real.sqrt d)⁻¹ * y) (x i) := by
    funext x i
    rfl
  rw [hf, Measure.pi_map_pi (fun _ => by fun_prop)]
  unfold gaussianPoint
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

end EllipsoidFitting

end
