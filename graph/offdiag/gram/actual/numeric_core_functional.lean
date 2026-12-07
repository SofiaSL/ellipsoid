import graph.offdiag.gram.numeric.strip_local_equiv
import graph.finite.strip
import graph.offdiag.gram.numeric.dirty_step_metadata
import graph.offdiag.gram.actual.strip_source_counts
import graph.offdiag.gram.tagged.short_core_mass
import graph.offdiag.gram.marked.source_card_kernel
import graph.offdiag.gram.actual.local_strip_detector

/-!
# Numeric core functional

This module collects the following parts, each in its own section:

- `numeric_strip_codec`: The actual original-word strip codec
- `strip_native_equiv`: Actual graph inputs and the full independent native strip family
- `numeric_core_series`: The genuine finite weighted core series is multiplicative under strips
- `numeric_codec_series`: The whole actual original-word core series through its proved codec
- `numeric_core_functional`: The literal marked source kernel is the actual weighted core series
-/

/-! ## `numeric_strip_codec` -/

section

/-! # The actual original-word strip codec

The local system is instantiated by the genuine clean/dirty original
slot primitives. The terminal and orientation lists reconstruct a unique
actual original minimum, and every actual input has a unique such code.
All list masks and unit arrays are computed from literal physical strips.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramNumericActualStripSystem (N : ℕ) (r : Fin N) :
    FiniteStripSystem (GramNumericStripState N r) (Equiv.Perm (Fin 2)) N where
  units X i := X.unit i
  allowed X i := X.allowed i
  step i := gramNumericActualStripStepEquiv r i
  units_step i b a j := gramNumericActualStripStepEquiv_unit r i (b,a) j
  allowed_step i b a j := gramNumericActualStripStepEquiv_allowed_iff r i (b,a) j

abbrev GramNumericActualStripCode (N : ℕ) (r : Fin N) :=
  (gramNumericActualStripSystem N r).Code

noncomputable def gramNumericActualStripCodeEquiv (N : ℕ) (r : Fin N) :
    GramNumericActualStripCode N r ≃ GramNumericStripState N r :=
  (gramNumericActualStripSystem N r).codeEquiv

theorem gramNumericActualStripCodeEquiv_relation {N : ℕ} (r : Fin N)
    (c : GramNumericActualStripCode N r) :
    (gramNumericActualStripSystem N r).Relation c.1.val c.2.val
      (gramNumericActualStripCodeEquiv N r c) :=
  (gramNumericActualStripSystem N r).codeEquiv_relation c

theorem gramNumericActualStripCodeEquiv_deficit {N : ℕ} (r : Fin N)
    (c : GramNumericActualStripCode N r) :
    (gramNumericActualStripCodeEquiv N r c).deficit = c.1.val.deficit :=
  (gramNumericActualStripCodeEquiv_relation r c).invariant
    (fun X => X.deficit) (fun i b a => gramNumericActualStripStepEquiv_deficit r i (b,a))

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `strip_native_equiv` -/

section

/-! # Actual graph inputs and the full independent native strip family

The graph codec is restricted to the exact true deficit, then its genuine
terminal/list fields are regrouped through the checked native bridge.
The actual raw word is reconstructed by local original-slot inverses;
the independent record contains a bounded terminal and orientation lists.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramNumericActualStripDefectState (δ : ℕ) :=
  Σ L : ℕ, {X : GramNumericStripState (L+1) (0 : Fin (L+1)) // X.deficit.toNat=δ}

abbrev GramNumericActualStripDefectCode (δ : ℕ) :=
  Σ L : ℕ, {c : GramNumericActualStripCode (L+1) (0 : Fin (L+1)) //
    c.1.val.deficit.toNat=δ}

noncomputable def gramNumericActualStripDefectCodeEquiv (δ : ℕ) :
    GramNumericActualStripDefectCode δ ≃ GramNumericActualStripDefectState δ :=
  Equiv.sigmaCongrRight (fun L =>
    Equiv.subtypeEquiv (gramNumericActualStripCodeEquiv (L+1) (0 : Fin (L+1)))
      (fun c => (Iff.of_eq (congrArg (fun d : ℤ => d.toNat=δ)
        (gramNumericActualStripCodeEquiv_deficit (0 : Fin (L+1)) c))).symm))

noncomputable def gramNumericActualStripCodeTerminalEquiv (δ : ℕ) :
    GramNumericActualStripDefectCode δ ≃ GramNumericAllShortAllowedStripFamily δ where
  toFun x :=
    ⟨⟨x.1,⟨x.2.val.1.val,
      (x.2.val.1.val.units_eq_zero_iff).mpr x.2.val.1.property,x.2.property⟩⟩,
      ⟨x.2.val.2.val,x.2.val.2.property⟩⟩
  invFun x :=
    ⟨x.1.1,⟨⟨⟨x.1.2.val,(x.1.2.val.units_eq_zero_iff).mp x.1.2.property.1⟩,
      ⟨x.2.val,x.2.property⟩⟩,x.1.2.property.2⟩⟩
  left_inv x := by
    rcases x with ⟨L,⟨⟨⟨t,ht⟩,⟨ls,hls⟩⟩,hd⟩⟩
    rfl
  right_inv x := by
    rcases x with ⟨⟨L,⟨t,hz,hd⟩⟩,⟨ls,hls⟩⟩
    rfl

noncomputable def gramNumericActualStripNativeEquiv (δ : ℕ) :
    GramNumericActualStripDefectState δ ≃ GramActualLabeledStripFamily δ :=
  (gramNumericActualStripDefectCodeEquiv δ).symm.trans
    ((gramNumericActualStripCodeTerminalEquiv δ).trans
      (gramNumericAllowedNativeStripFamilyEquiv δ))

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `numeric_core_series` -/

section

/-! # The genuine finite weighted core series is multiplicative under strips

The weight is the actual finite-color weight times its actual original
length and covered/dirty gap series. All local exponents and factors below
are derived from the real clean/dirty readers, rather than supplied as
kernel assumptions. This is the CommMonoid weight for the proved codec.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramStripCoreSeriesCounts (d m q c b : ℕ) (W : ℝ) : PowerSeries ℝ:=
  PowerSeries.C W*PowerSeries.X^q*(gramIndependentGapWeightSeries d m)^c*
    (gramLocalTreeWeightSeries d m)^b

noncomputable def gramNumericStateCoreSeries {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (d m : ℕ) : PowerSeries ℝ:=
  gramStripCoreSeriesCounts d m (X.index+1) (gramIntrinsicCoveredEdges X.pattern).card
    (gramIntrinsicDirtyOriginalEdges X.pattern).card (gramMinimalColorWeight X.word.val.1 d m)

noncomputable def gramNumericCleanCoreSeriesFactor (d m : ℕ) : PowerSeries ℝ:=
  PowerSeries.C ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*PowerSeries.X^2*
    (gramIndependentGapWeightSeries d m)^2

noncomputable def gramNumericDirtyCoreSeriesFactor (d m : ℕ) : PowerSeries ℝ:=
  PowerSeries.C ((m : ℝ)*(d : ℝ)⁻¹^2)*PowerSeries.X*gramLocalTreeWeightSeries d m

/-- A step of any kind multiplies the core series by its weight, `X` to its length, and its new
covered and dirty gap series. -/
theorem GramNumericStepKind.stripStepRead_coreSeries (K : GramNumericStepKind) {N : ℕ} (r i : Fin N)
    (u : K.StepInput r i) (d m : ℕ) :
    gramNumericStateCoreSeries (K.stripStepRead r i u).val d m =
      gramNumericStateCoreSeries u.2.val d m*(PowerSeries.C (K.weightFactor d m)*
        PowerSeries.X^K.shift*(gramIndependentGapWeightSeries d m)^K.coveredGain*
          (gramLocalTreeWeightSeries d m)^K.dirtyGain):=by
  unfold gramNumericStateCoreSeries gramStripCoreSeriesCounts
  rw [K.stripStepRead_covered_card,K.stripStepRead_dirty_card,K.stripStepRead_weight,
    K.stripStepRead_index]
  simp only [map_mul,pow_add]
  ring

theorem gramNumericCleanCoreSeriesFactor_calibrated {d m : ℕ} (hd:1 < d) {γ : ℝ}
    (hcal:2*((m : ℝ)/(d : ℝ)^2)=γ) :
    gramNumericCleanCoreSeriesFactor d m=
      PowerSeries.C (gramFiniteFeatureScale d*γ/2)*PowerSeries.X^2*
        (gramIndependentGapWeightSeries d m)^2:=by
  unfold gramNumericCleanCoreSeriesFactor
  rw [gramActualCleanStripUnitWeight hd hcal]

theorem gramNumericDirtyCoreSeriesFactor_calibrated {d m : ℕ} (hd:0 < d) {γ : ℝ}
    (hcal:2*((m : ℝ)/(d : ℝ)^2)=γ) :
    gramNumericDirtyCoreSeriesFactor d m=
      PowerSeries.C (γ/2)*PowerSeries.X*gramLocalTreeWeightSeries d m:=by
  unfold gramNumericDirtyCoreSeriesFactor
  rw [gramActualDirtyStripUnitWeight hd hcal]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `numeric_codec_series` -/

section

/-! # The whole actual original-word core series through its proved codec

The canonical relation's multiplicative-weight theorem is applied to
PowerSeries with the actual finite weighted source series. Its local laws
come from real clean/dirty readers. This identifies the whole actual
kernel with a terminal and independent streams, without a raw-kernel
identity or reconstruction theorem supplied as a hypothesis.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramNumericStateCoreSeriesFactor {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (d m : ℕ) (i : Fin N) : PowerSeries ℝ:=
  if X.clean i then gramNumericCleanCoreSeriesFactor d m else gramNumericDirtyCoreSeriesFactor d m

theorem gramNumericActualStripStepEquiv_coreSeries {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) (d m : ℕ) :
    gramNumericStateCoreSeries (gramNumericActualStripStepEquiv r i u).val d m=
      gramNumericStateCoreSeries u.2.val d m*gramNumericStateCoreSeriesFactor u.2.val d m i:=by
  by_cases hc:u.2.val.clean i
  · have h:=(congrArg (fun X : GramNumericStripState N r=>gramNumericStateCoreSeries X d m)
      (gramNumericActualStripStepEquiv_val_clean r i u hc)).trans
        (gramCleanStepKind.stripStepRead_coreSeries r i _ d m)
    simpa only [gramNumericStateCoreSeriesFactor,ite_eq_left hc,gramNumericCleanCoreSeriesFactor,
      gramCleanStepKind,pow_zero,mul_one] using h
  · have h:=(congrArg (fun X : GramNumericStripState N r=>gramNumericStateCoreSeries X d m)
      (gramNumericActualStripStepEquiv_val_dirty r i u hc)).trans
        (gramDirtyStepKind.stripStepRead_coreSeries r i _ d m)
    simpa only [gramNumericStateCoreSeriesFactor,ite_eq_right hc,gramNumericDirtyCoreSeriesFactor,
      gramDirtyStepKind,pow_zero,pow_one,mul_one] using h

theorem gramNumericActualStripStepEquiv_coreSeriesFactor {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i})
    (d m : ℕ) (j : Fin N) :
    gramNumericStateCoreSeriesFactor (gramNumericActualStripStepEquiv r i u).val d m j=
      gramNumericStateCoreSeriesFactor u.2.val d m j:=by
  have hc:=gramNumericActualStripStepEquiv_clean_iff r i u j
  by_cases h:u.2.val.clean j
  · simp only [gramNumericStateCoreSeriesFactor,ite_eq_left h,ite_eq_left (hc.mpr h)]
  · simp only [gramNumericStateCoreSeriesFactor,ite_eq_right h,ite_eq_right (fun hn=>h (hc.mp hn))]

theorem gramNumericActualStripCodeEquiv_coreSeries {N : ℕ} (r : Fin N)
    (c : GramNumericActualStripCode N r) (d m : ℕ) :
    gramNumericStateCoreSeries (gramNumericActualStripCodeEquiv N r c) d m=
      gramNumericStateCoreSeries c.1.val d m*
        ∏j,(gramNumericStateCoreSeriesFactor c.1.val d m j)^(c.2.val j).length:=by
  exact (gramNumericActualStripCodeEquiv_relation r c).weight
    (fun X=>gramNumericStateCoreSeries X d m) (fun X j=>gramNumericStateCoreSeriesFactor X d m j)
    (fun i b a=>gramNumericActualStripStepEquiv_coreSeries r i (b,a) d m)
    (fun i b a j=>gramNumericActualStripStepEquiv_coreSeriesFactor r i (b,a) d m j)

theorem GramNumericStripState.segment_dirty_iff_not_clean {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (i : Fin N) :
    gramIntrinsicSegmentIsDirty X.pattern X.pairing
      (gramIntrinsicTaggedCorePortSegment X.pattern (X.word.val.2 i)) ↔ ¬X.clean i:=by
  rw [gramIntrinsicTaggedCorePort_segment_dirty_iff]
  change (gramIntrinsicTaggedCorePort_original (X.word.val.2 i)).1∈
    gramIntrinsicDirtyOriginalEdges X.pattern ↔ ¬X.clean i
  simp only [gramIntrinsicDirtyOriginalEdges,Finset.mem_sdiff,Finset.mem_univ,true_and]
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `numeric_core_functional` -/

section

/-! # The literal marked source kernel is the actual weighted core series

The real dirty/covered original partition identifies the actual gap
exponents. Applying the original signed polynomial functional then gives
exactly its marked all-core kernel; every original polynomial sign is
retained and no coefficient estimate is imposed.
-/

open Polynomial
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

theorem gramNumericStateCoreSeries_eq_weighted_base {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (d m : ℕ) :
    gramNumericStateCoreSeries X d m=PowerSeries.C (gramMinimalColorWeight X.word.val.1 d m)*
      (PowerSeries.X^(X.index+1)*gramActualCoreDecorationSeries X.word.val.1 d m):=by
  have hb:(gramIntrinsicDirtyOriginalEdges X.pattern).card=
      X.index+1-(gramIntrinsicCoveredEdges X.pattern).card:=by
    have h:=gramIntrinsicDirtyOriginalEdges_card_add_covered X.pattern
    omega
  unfold gramNumericStateCoreSeries gramStripCoreSeriesCounts gramActualCoreDecorationSeries
  rw [hb]
  ring

theorem gramNumericStateCoreSeries_rootFunctional {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (d m : ℕ) (p : ℝ[X]) :
    mpSeriesRootFunctional p (gramNumericStateCoreSeries X d m)=
      gramMinimalColorWeight X.word.val.1 d m*gramActualCoreRootKernelFunctional X.word.val.1 d m p:=by
  rw [gramNumericStateCoreSeries_eq_weighted_base,gramSeriesRootFunctional_C_mul]
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
