import graph.exact_horizontal_chain_labels
import graph.horizontal.join
import graph.actual.copy_support_excess
import graph.horizontal.interval_labels

/-!
# Interval kernel

This module collects the following parts, each in its own section:

- `pair_chain_atoms`: Actual source/chain atoms retain all original graph factors
- `factor_trace_regrouping`: Literal original-label trace regrouping with compensated groups
- `factor_concatenation`: Literal ordered concatenation of original factor-label words
- `interval_kernel`: Original trace kernels construct the actual interval labeling
-/

/-! ## `pair_chain_atoms` -/

section

/-!
# Actual source/chain atoms retain all original graph factors

The source and the injectively labeled positive tail are represented exactly
by their individual original labels.  The only conditions are the actual
tail kernel and the literal intermediate matrix-index equality.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape HorizontalChainGeometry HorizontalChainMoments
  HorizontalChainLabelsExact OriginalEstimatesProof

abbrev SourceTailLabels {n : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape) (d m : ℕ) :=
  EllipsoidFitting.Graph.BipartiteShape.Labeling σ.toShape d m × FactorLabels (d := d) (m := m) τ

def SourceTailCompatible {n d m : ℕ} {σ : FramedShape}
    (τ : Fin (n+1) → FramedShape) (L : SourceTailLabels σ τ d m) : Prop :=
  HasChainKernel τ L.2 ∧ (L.1).2 σ.toShape.right=(L.2 0).2 (τ 0).toShape.left

noncomputable def sourceTailLabelingEquiv {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape) :
    PairLabeling σ (chain (List.ofFn τ)) d m ≃
      {L : SourceTailLabels σ τ d m // SourceTailCompatible τ L} where
  toFun L := ⟨((L.leftSquare,L.leftCircle),
    restrictChainLabels τ (L.rightSquare,L.rightCircle)),
      restrict_hasChainKernel τ _,
      L.glue.trans (congrArg L.rightCircle (actual_zero_left n τ)).symm⟩
  invFun L := {
    leftSquare := L.val.1.1
    rightSquare := (descendFactorLabels τ L.val.2 L.property.1).1
    leftCircle := L.val.1.2
    rightCircle := (descendFactorLabels τ L.val.2 L.property.1).2
    glue := by
      have hT := restrict_descendFactorLabels τ L.val.2 L.property.1
      calc
        _ = (L.val.2 0).2 (τ 0).toShape.left := L.property.2
        _ = (restrictChainLabels τ (descendFactorLabels τ L.val.2 L.property.1) 0).2
            (τ 0).toShape.left := (congrArg (fun F => (F 0).2 (τ 0).toShape.left) hT).symm
        _ = _ := congrArg (descendFactorLabels τ L.val.2 L.property.1).2
          (actual_zero_left n τ) }
  left_inv L := by
    have hT := (chainFactorLabelingEquiv τ).left_inv (L.rightSquare,L.rightCircle)
    apply PairLabeling.ext
    · rfl
    · exact congrArg Prod.fst hT
    · rfl
    · exact congrArg Prod.snd hT
  right_inv L := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact restrict_descendFactorLabels τ L.val.2 L.property.1

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `factor_trace_regrouping` -/

section

/-!
# Literal original-label trace regrouping with compensated groups

An arbitrary scalar attached to a complete original labeling can be retained
while eliminating intermediate matrix indices. This includes products of
centered matched pairs and uncentered tail factors; centering is applied only
to the explicitly marked original groups.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open HorizontalChainMoments

abbrev OriginalFactorLabels {k : ℕ} (τ : Fin k → BipartiteShape) (d m : ℕ) :=
  ∀ i, EllipsoidFitting.Graph.BipartiteShape.Labeling (τ i) d m

def TraceOccurrenceLabeling.originalFactorLabels {k d m : ℕ}
    {τ : Fin k → BipartiteShape} (l : TraceOccurrenceLabeling τ d m) :
    OriginalFactorLabels τ d m :=
  fun i => (⟨fun a => l.square ⟨i,a⟩,l.square_injective i⟩,
    ⟨fun b => l.circle ⟨i,b⟩,l.circle_injective i⟩)

/-- The scalar may depend jointly on all original labels. Every cyclic
boundary equality is imposed by actual multiplication of the matrix units. -/
theorem trace_sum_original_units {k d m : ℕ} (τ : Fin k → BipartiteShape)
    (Φ : OriginalFactorLabels τ d m → ℝ) (hk : 0 < k) :
    (∑ L : OriginalFactorLabels τ d m,
      Φ L • (List.ofFn (fun i => Matrix.single
        ((L i).2 (τ i).left) ((L i).2 (τ i).right) (1 : ℝ))).prod).trace=
      ∑ l : TraceOccurrenceLabeling τ d m,Φ l.originalFactorLabels := by
  classical
  calc
    _ = ∑ L : OriginalFactorLabels τ d m,
        if traceFactorCondition τ L then Φ L else 0 := by
      rw [Matrix.trace_sum]
      simp_rw [Matrix.trace_smul,matrixUnits_trace _ _ hk]
      simp only [smul_eq_mul,mul_ite,mul_one,mul_zero,traceFactorCondition]
      apply Finset.sum_congr rfl
      intro L _
      by_cases hb : traceFactorCondition τ L
      · have hb' : ∀ i,(L i).2 (τ i).right=(L (nextIndex i)).2 (τ (nextIndex i)).left := hb
        simp only [hb']
      · have hb' : ¬∀ i,(L i).2 (τ i).right=(L (nextIndex i)).2 (τ (nextIndex i)).left := hb
        simp only [hb',ite_false]
    _ = ∑ L : TraceFactorLabeling τ d m,Φ L.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter (traceFactorCondition τ))
        (p := traceFactorCondition τ)
        (by intro L; simp only [Finset.mem_filter,Finset.mem_univ,true_and]) Φ
    _ = _ := by
      apply Fintype.sum_equiv (traceFactorOccurrenceEquiv τ d m)
      intro L
      rfl

/-- Original group weights before imposing the trace boundary. -/
noncomputable def originalCopyWeight {k d m : ℕ} {τ : Fin k → BipartiteShape}
    (L : OriginalFactorLabels τ d m) {C : Type*} (copy : Fin k → C) (r : C)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ i,if copy i=r then (τ i).labelingWeight v (L i).1 (L i).2 else 1

noncomputable def originalPartiallyCenteredProduct {k d m : ℕ}
    {τ : Fin k → BipartiteShape} (L : OriginalFactorLabels τ d m)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  (∏ r ∈ marked,(originalCopyWeight L copy r v-
    ∫ w : Fin m → Fin d → ℝ,originalCopyWeight L copy r w ∂gaussianSample d m)) *
  (∏ r ∈ (Finset.univ : Finset C) \ marked,originalCopyWeight L copy r v)

theorem TraceOccurrenceLabeling.originalCopyWeight_eq {k d m : ℕ}
    {τ : Fin k → BipartiteShape} (l : TraceOccurrenceLabeling τ d m)
    {C : Type*} (copy : Fin k → C) (r : C) (v : Fin m → Fin d → ℝ) :
    originalCopyWeight l.originalFactorLabels copy r v=l.copyWeight copy r v := by
  rw [l.copyWeight_eq_factorProduct]
  rfl

theorem TraceOccurrenceLabeling.originalPartiallyCenteredProduct_eq {k d m : ℕ}
    {τ : Fin k → BipartiteShape} (l : TraceOccurrenceLabeling τ d m)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C)
    (v : Fin m → Fin d → ℝ) :
    originalPartiallyCenteredProduct l.originalFactorLabels copy marked v=
      l.partiallyCenteredCopyProduct copy marked v := by
  simp only [originalPartiallyCenteredProduct,TraceOccurrenceLabeling.originalCopyWeight_eq,
    TraceOccurrenceLabeling.partiallyCenteredCopyProduct]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `factor_concatenation` -/

section

/-!
# Literal ordered concatenation of original factor-label words

The word lengths may differ.  Concatenation preserves the complete joint
scalar and original-label filters, and keeps the noncommutative matrix order.
It applies successively to a prefix, the source, the first factor and the tail,
and then to the residual copies themselves.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open HorizontalChainMoments

noncomputable def originalUnitWord {K d m : ℕ} (τ : Fin K → BipartiteShape)
    (L : OriginalFactorLabels τ d m) : Mat d :=
  (List.ofFn (fun i => Matrix.single ((L i).2 (τ i).left)
    ((L i).2 (τ i).right) (1 : ℝ))).prod

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `interval_kernel` -/

section

/-!
# Original trace kernels construct the actual interval labeling

The tail condition is a literal restriction of the original overlap pattern.
It is equivalent to the actual chain-label kernel, so descent constructs the
injective tail labels and the source/tail glue. No separate interval-labeling
witness is assumed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.HorizontalInterval

open BipartiteShape FramedShape HorizontalJoin HorizontalChainGeometry
  HorizontalChainMoments HorizontalChainLabelsExact

variable {K d m : ℕ} (ts : Fin K → Quantitative.DerivationTree)
  (l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m)
  (start n : ℕ) (hend : start+n+1 < K)

def originalTailLabels : FactorLabels (d := d) (m := m) (tailShapes ts start n hend) :=
  fun i => (⟨fun a => l.square ⟨tailBlock start n hend i,a⟩,
      l.square_injective (tailBlock start n hend i)⟩,
    ⟨fun b => l.circle ⟨tailBlock start n hend i,b⟩,
      l.circle_injective (tailBlock start n hend i)⟩)

/-- The predicate depends only on original vertex equalities, and includes
both required chain glues and every forbidden extra tail collision. -/
def OriginalTailKernel
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) : Prop :=
  (∀ a b : SquareOccurrence (fun i => (tailShapes ts start n hend i).toShape),
    p.square.r ⟨tailBlock start n hend a.1,a.2⟩ ⟨tailBlock start n hend b.1,b.2⟩ ↔
      squarePlacement n (tailShapes ts start n hend) a=
        squarePlacement n (tailShapes ts start n hend) b) ∧
  (∀ a b : CircleOccurrence (fun i => (tailShapes ts start n hend i).toShape),
    p.circle.r ⟨tailBlock start n hend a.1,a.2⟩ ⟨tailBlock start n hend b.1,b.2⟩ ↔
      circlePlacement n (tailShapes ts start n hend) a=
        circlePlacement n (tailShapes ts start n hend) b)

theorem originalTailLabels_kernel_iff :
    HasChainKernel (tailShapes ts start n hend) (originalTailLabels ts l start n hend) ↔
      OriginalTailKernel ts start n hend l.pattern := Iff.rfl

/-- Exact descent of the tail labels, including the actual intermediate
matrix index of the source/tail product. -/
noncomputable def IntervalLabeling.of_originalTailKernel
    (h : OriginalTailKernel ts start n hend l.pattern) :
    IntervalLabeling ts l start n hend := by
  let T := descendFactorLabels (tailShapes ts start n hend)
    (originalTailLabels ts l start n hend)
    ((originalTailLabels_kernel_iff ts l start n hend).mpr h)
  have hT : restrictChainLabels (tailShapes ts start n hend) T=
      originalTailLabels ts l start n hend :=
    restrict_descendFactorLabels (tailShapes ts start n hend)
      (originalTailLabels ts l start n hend)
      ((originalTailLabels_kernel_iff ts l start n hend).mpr h)
  have hs (i : Fin (n+1)) (a : Fin (tailShapes ts start n hend i).toShape.squares) :
      chainSquareLabels (n+1) (tailShapes ts start n hend) T.1 i a=
        l.square ⟨tailBlock start n hend i,a⟩ := by
    exact congrArg (fun F => (F i).1 a) hT
  have hc (i : Fin (n+1)) (b : Fin (tailShapes ts start n hend i).toShape.circles) :
      chainCircleLabels (n+1) (tailShapes ts start n hend) T.2 i b=
        l.circle ⟨tailBlock start n hend i,b⟩ := by
    exact congrArg (fun F => (F i).2 b) hT
  refine {
    labels := {
      leftSquare := ⟨fun a => l.square ⟨sourceBlock start n hend,a⟩,
        l.square_injective (sourceBlock start n hend)⟩
      rightSquare := T.1
      leftCircle := ⟨fun b => l.circle ⟨sourceBlock start n hend,b⟩,
        l.circle_injective (sourceBlock start n hend)⟩
      rightCircle := T.2
      glue := ?_ }
    sourceSquare := fun _ => rfl
    sourceCircle := fun _ => rfl
    tailSquare := hs
    tailCircle := hc }
  have hn : nextIndex (sourceBlock start n hend)=firstBlock start n hend := by
    apply Fin.ext
    change (start+1)%K=start+1
    exact Nat.mod_eq_of_lt (by omega)
  calc
    _ = l.circle ⟨firstBlock start n hend,
        (Cactus.encode (ts (firstBlock start n hend))).toShape.left⟩ := by
      exact (l.trace_boundary (sourceBlock start n hend)).trans
        (congrArg (fun i : Fin K => l.circle ⟨i,(Cactus.encode (ts i)).toShape.left⟩) hn)
    _ = chainCircleLabels (n+1) (tailShapes ts start n hend) T.2 0
        (tailShapes ts start n hend 0).toShape.left := (hc 0 _).symm
    _ = _ := congrArg T.2 (actual_zero_left n (tailShapes ts start n hend))

/-- Conversely the literal restrictions of any actual product labeling
force precisely this original-word sector predicate. -/
theorem IntervalLabeling.originalTailKernel
    (L : IntervalLabeling ts l start n hend) :
    OriginalTailKernel ts start n hend l.pattern := by
  constructor
  · intro a b
    change l.square ⟨tailBlock start n hend a.1,a.2⟩=
      l.square ⟨tailBlock start n hend b.1,b.2⟩ ↔ _
    rw [← L.tailSquare a.1 a.2,← L.tailSquare b.1 b.2]
    exact L.labels.rightSquare.injective.eq_iff
  · intro a b
    change l.circle ⟨tailBlock start n hend a.1,a.2⟩=
      l.circle ⟨tailBlock start n hend b.1,b.2⟩ ↔ _
    rw [← L.tailCircle a.1 a.2,← L.tailCircle b.1 b.2]
    exact L.labels.rightCircle.injective.eq_iff

end EllipsoidFitting.Graph.OriginalEstimatesProof.HorizontalInterval

end
