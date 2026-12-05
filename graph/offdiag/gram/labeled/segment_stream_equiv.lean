import graph.offdiag.gram.actual.labeled_strip_family

/-!
# Segment stream equiv

Exact finite deficit slices of the literal labeled marked moment
-/

/-! ## `low_defect_slices` -/

section

/-! # Exact finite deficit slices of the literal labeled marked moment

Every polynomial coefficient keeps its sign. The actual all-core and
cutoff support is derived from the literal kernel. Its genuine root-tag
cardinality and all-label factorial are retained inside each finite fiber.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem finite_positive_supported_fibers {α : Type*} [baseFintype : Fintype α]
    (D : ℕ) (P : α → Prop) (f : α → ℕ)
    [fiberFintype : ∀ δ : ℕ, Fintype {a : α // P a ∧ f a=δ}] (w : α → ℝ)
    (hw : ∀ a, w a ≠ 0 → P a ∧ 0 < f a ∧ f a < D) :
    (∑ a, w a) = ∑ δ ∈ Finset.range D,
      if 0 < δ then ∑ a : {a : α // P a ∧ f a=δ}, w a.val else 0 := by
  have point (a : α) : w a = ∑ δ ∈ Finset.range D,
      if 0 < δ then if P a ∧ f a=δ then w a else 0 else 0 := by
    by_cases hz : w a=0
    · simp only [hz,ite_self,Finset.sum_const_zero]
    · obtain ⟨hp,hpos,hD⟩ := hw a hz
      symm
      calc
        _ = if 0 < f a then if P a ∧ f a=f a then w a else 0 else 0 := by
          apply Finset.sum_eq_single (f a)
          · intro b hb hne
            have hn : f a ≠ b := Ne.symm hne
            simp [hn]
          · intro hn
            exact False.elim (hn (Finset.mem_range.mpr hD))
        _ = w a := by simp [hpos,hp]
  calc
    _ = ∑ a : α, ∑ δ ∈ Finset.range D,
        if 0 < δ then if P a ∧ f a=δ then w a else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact point a
    _ = ∑ δ ∈ Finset.range D, ∑ a : α,
        if 0 < δ then if P a ∧ f a=δ then w a else 0 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro δ hδ
      by_cases hp : 0 < δ
      · simp only [ite_eq_left hp]
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (p := fun a : α => P a ∧ f a=δ)
          (F := inferInstance) (by simp) _
      · simp only [ite_eq_right hp,Finset.sum_const_zero]

noncomputable def gramActualLabeledLowCoreWeight (n d m D : ℕ) (p : ℝ[X])
    (Y : GramActualLabeledLastRootConfiguration n) : ℝ :=
  (gramActualMarkedCoreKernelWeight (n+1) d m (gramLowDefectMultiplier D) p Y.1.1 /
    (Nat.card (GramIntrinsicTaggedCorePort Y.1.1.1) : ℝ)) /
      ((Nat.card (GramIntrinsicTaggedCorePort Y.1.1.1)-1).factorial : ℝ)

private theorem gramActualLabeledLowCoreWeight_support (n d m D : ℕ) (p : ℝ[X])
    (Y : GramActualLabeledLastRootConfiguration n)
    (h : gramActualLabeledLowCoreWeight n d m D p Y ≠ 0) :
    (∀ v : GramIntrinsicDamagedVertex Y.1.1.1, GramIntrinsicBridgeCore Y.1.1.1 v) ∧
      0 < (gramDimensionDeficit Y.1.1.1).toNat ∧
        (gramDimensionDeficit Y.1.1.1).toNat < D := by
  have hk : gramActualMarkedCoreKernelWeight (n+1) d m (gramLowDefectMultiplier D) p Y.1.1 ≠ 0 := by
    intro hz
    apply h
    simp only [gramActualLabeledLowCoreWeight,hz,zero_div]
  have hc : (∀ v : GramIntrinsicDamagedVertex Y.1.1.1,
      GramIntrinsicBridgeCore Y.1.1.1 v) ∧
        (gramIntrinsicCoreAttachments Y.1.1.1).Nonempty := by
    by_contra hn
    exact hk (ite_eq_right hn)
  have hd : 0 < gramDimensionDeficit Y.1.1.1 ∧ gramDimensionDeficit Y.1.1.1 < (D : ℤ) := by
    by_contra hn
    have hz : gramLowDefectMultiplier D (gramDimensionDeficit Y.1.1.1)=0 := ite_eq_right hn
    apply hk
    simp only [gramActualMarkedCoreKernelWeight,ite_eq_left hc,hz,zero_mul]
  exact ⟨hc.1,by omega,by omega⟩

theorem gramActualLabeledLowCoreWeight_sum_deficit_fibers (n d m D : ℕ) (p : ℝ[X]) :
    (∑ Y : GramActualLabeledLastRootConfiguration n, gramActualLabeledLowCoreWeight n d m D p Y) =
      ∑ δ ∈ Finset.range D, if 0 < δ then
        ∑ Y : GramActualLabeledAllCoreConfiguration δ n,
          gramActualLabeledLowCoreWeight n d m D p Y.val else 0 :=
  finite_positive_supported_fibers (α := GramActualLabeledLastRootConfiguration n)
    (baseFintype := gramActualLabeledLastRootConfigurationFintype n) D
    (fun Y => ∀ v : GramIntrinsicDamagedVertex Y.1.1.1, GramIntrinsicBridgeCore Y.1.1.1 v)
    (fun Y => (gramDimensionDeficit Y.1.1.1).toNat)
    (fiberFintype := fun δ => gramActualLabeledAllCoreConfigurationFintype δ n)
    (gramActualLabeledLowCoreWeight n d m D p)
    (gramActualLabeledLowCoreWeight_support n d m D p)

theorem gramActualMarkedLowPolynomialMoment_eq_labeled_deficit_slices
    (d m D : ℕ) (p : ℝ[X]) :
    gramActualMarkedLowPolynomialMoment d m D p =
      ∑ δ ∈ Finset.range D, if 0 < δ then
        ∑ n ∈ Finset.range p.natDegree, ∑ Y : GramActualLabeledAllCoreConfiguration δ n,
          gramActualLabeledLowCoreWeight n d m D p Y.val else 0 := by
  rw [gramActualMarkedLowPolynomialMoment_eq_labeled_last_core_kernels]
  change (∑ n ∈ Finset.range p.natDegree, ∑ Y : GramActualLabeledLastRootConfiguration n,
      gramActualLabeledLowCoreWeight n d m D p Y) = _
  simp_rw [gramActualLabeledLowCoreWeight_sum_deficit_fibers]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro δ hδ
  by_cases hp : 0 < δ
  · simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp,Finset.sum_const_zero]

theorem gramActualLabeledLowCoreWeight_eq_unfiltered {δ n : ℕ}
    (d m D : ℕ) (p : ℝ[X]) (hδ : 0 < δ) (hD : δ < D)
    (Y : GramActualLabeledAllCoreConfiguration δ n) :
    gramActualLabeledLowCoreWeight n d m D p Y.val =
      (gramMinimalColorWeight Y.val.1.1 d m *
        gramActualCoreRootKernelFunctional Y.val.1.1 d m p /
          (Nat.card (GramIntrinsicTaggedCorePort Y.val.1.1.1) : ℝ)) /
            ((Nat.card (GramIntrinsicTaggedCorePort Y.val.1.1.1)-1).factorial : ℝ) := by
  have hd := Y.property.2
  have hi : 0 < gramDimensionDeficit Y.val.1.1.1 ∧
      gramDimensionDeficit Y.val.1.1.1 < (D : ℤ) := by omega
  have hm : (gramIntrinsicCoreAttachments Y.val.1.1.1).Nonempty :=
    ⟨Y.val.1.2.val.1.val,Y.val.1.2.val.1.property⟩
  have hc : (∀ v : GramIntrinsicDamagedVertex Y.val.1.1.1,
      GramIntrinsicBridgeCore Y.val.1.1.1 v) ∧
        (gramIntrinsicCoreAttachments Y.val.1.1.1).Nonempty := ⟨Y.property.1,hm⟩
  simp only [gramActualLabeledLowCoreWeight,gramActualMarkedCoreKernelWeight,
    ite_eq_left hc,gramLowDefectMultiplier,ite_eq_left hi,one_mul]

noncomputable def gramActualLabeledDefectCoreMoment (δ n d m : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ Y : GramActualLabeledAllCoreConfiguration δ n,
    (gramMinimalColorWeight Y.val.1.1 d m *
      gramActualCoreRootKernelFunctional Y.val.1.1 d m p /
        (Nat.card (GramIntrinsicTaggedCorePort Y.val.1.1.1) : ℝ)) /
          ((Nat.card (GramIntrinsicTaggedCorePort Y.val.1.1.1)-1).factorial : ℝ)

noncomputable def gramActualLabeledDefectPolynomialMoment (δ d m : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ n ∈ Finset.range p.natDegree, gramActualLabeledDefectCoreMoment δ n d m p

theorem gramActualMarkedLowPolynomialMoment_eq_sum_deficit (d m D : ℕ) (p : ℝ[X]) :
    gramActualMarkedLowPolynomialMoment d m D p =
      ∑ δ ∈ Finset.range D,
        if 0 < δ then gramActualLabeledDefectPolynomialMoment δ d m p else 0 := by
  rw [gramActualMarkedLowPolynomialMoment_eq_labeled_deficit_slices]
  apply Finset.sum_congr rfl
  intro δ hδ
  by_cases hp : 0 < δ
  · simp only [ite_eq_left hp,gramActualLabeledDefectPolynomialMoment,
      gramActualLabeledDefectCoreMoment]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro Y hY
    exact gramActualLabeledLowCoreWeight_eq_unfiltered d m D p hp (Finset.mem_range.mp hδ) Y
  · simp only [ite_eq_right hp]

end EllipsoidFitting.Graph.CompressedLiftGram

end
