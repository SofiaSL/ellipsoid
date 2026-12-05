import proof.initial.pair_rsc_split
import proof.geometric.word_combination
import proof.framed_family
import proof.geometric.word_traversal
import proof.shape.iso
import proof.wrap_traversal
import proof.lift.pattern_order
import proof.lift.pattern_traversal
import proof.family_events
import proof.jacobi_kernel_events
import proof.vertical.long_single_created
import proof.horizontal_source
import graph.vertical.tail_variance
import graph.vertical.normal.occupied
import graph.vertical.initial.derivative.terminal

/-!
# The source-derivative family of the initial pair

Write `A = offdiagLift v`, `G = offdiagGram v`, `𝓡 = A G⁻² L` (`offdiagReceiver`),
`s = sourceDerivativeInitialCoordinates H v` and `N(H) = signedNormalOccupiedSampleWeight H v`.
Since `repeatedSampleCollision τ v = A n(τ) + A w(τ)` (`repeatedSample_eq_normal_add_derivatives`),
`A s = A N(H) − Σ_τ H τ • repeatedSampleCollision τ v`, and on `IsUnit (det G)`, since
`𝓡 (A u) = A G⁻¹ u`,

  `A G⁻¹ s = A G⁻¹ N(H) − 𝓡 Y₀ − 𝓡 R`        (`sourceDerivativeReceiver_eq`),

where the old-lift split of `initial_pair_rsc_split` gives the two signed families:

* the **leading family** `rscLeadSequence H v = familyWrap v (rscLeadFrame H) (rscLeadCoefficient
  H d m)`, indexed by a source `τ ∈ supp H` and a leading root of `τ`; its members are the framed
  shapes `λ_L τ`, `λ_R τ`, rooted with root row sum six, its first member `Y₀` is the leading part
  `𝔇₀^lead` of the repeated-sample collision, and its base mass is first order;
* the **remaining field** `rscRestField H v = Σ_{τ, j} H τ termCoeff_j • M(termShape_j)`, whose
  terms are second order.

The family data (roots, admissibility of every stem pattern term, no zeroable row, traversals,
weights, masses) are public, so that the depth-zero mixed term can reuse them.
-/

open Matrix MeasureTheory Filter
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.InitialSourceDerivative

open BipartiteShape PatternExpansion GeometricWord
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof JacobiKernel CompressedLiftGram
  SeedFirstWrapContractions VerticalLongNormalOccupied MPInsertion.GaussianIBP

variable {d m : ℕ}

/-! ## The leading shapes -/

/-- The leading shape `λ` of a root `p` is rooted: its two outputs are `h₁`-leaves of the image of
the lift square `p.2` and meet no other square, and the root row sum is the row sum of `p.2` in
`σ` plus two. -/
theorem exists_rscLeadShape_root (σ : BipartiteShape) (p : RscLeadRoot σ) :
    ∃ t : Fin (rscLeadShape σ p).squares,
      (rscLeadShape σ p).index t (rscLeadShape σ p).left = 1 ∧
      (rscLeadShape σ p).index t (rscLeadShape σ p).right = 1 ∧
      (∀ u, u ≠ t → (rscLeadShape σ p).index u (rscLeadShape σ p).left = 0 ∧
        (rscLeadShape σ p).index u (rscLeadShape σ p).right = 0) ∧
      ∑ w, (rscLeadShape σ p).index t w = (∑ w, σ.index p.val.2 w) + 2 := by
  obtain ⟨⟨c, t⟩, hp⟩ := p
  have hv := termValid_rscLeadPattern σ ⟨(c, t), hp⟩
  have hπ : (rscLeadPattern σ ⟨(c, t), hp⟩) = ((some t, none, none), mixedChoice c) := rfl
  rw [hπ] at hv
  have hcol : ∀ (w : Fin (σ.circles + 1 + 1)), (w = 0 ∨ w = 1) → ∀ u : Fin σ.squares,
      (termRaw σ (some t, none, none) (mixedChoice c)).index u w = if u = t then 1 else 0 := by
    intro w hw u
    by_cases hu : u = t
    · subst hu
      rw [termRaw_index_of_eq σ (some u, none, none) (mixedChoice c) (u := u) rfl w]
      have e := termRow_eq_add_of_valid σ (some u, none, none) (mixedChoice c) hv w
      have d0 : ((decorated σ (some u, none, none)).dec 0 : ℕ) = 0 := rfl
      have d1 : ((decorated σ (some u, none, none)).dec 1 : ℕ) = 1 := Fin.val_one _
      have d2 : ((decorated σ (some u, none, none)).dec 2 : ℕ) = (σ.left : ℕ) + 2 := rfl
      have d3 : ((decorated σ (some u, none, none)).dec 3 : ℕ) = (σ.right : ℕ) + 2 := rfl
      have hz : (decorated σ (some u, none, none)).shape.index
          (decorated σ (some u, none, none)).sq w = 0 := by rcases hw with rfl | rfl <;> rfl
      rw [hz] at e
      have hwv : (w : ℕ) = 0 ∨ (w : ℕ) = 1 := by
        rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Fin.val_one _)
      rw [d0, d1, d2, d3] at e
      have hb0 : mixedChoice c 0 = true := by cases c <;> rfl
      have hb1 : mixedChoice c 1 = true := by cases c <;> rfl
      simp only [choiceSign, hb0, hb1, ite_true] at e
      simp only [ite_true]
      rcases hwv with h | h <;> rw [h] at e <;> simp at e <;> omega
    · rw [termRaw_index_of_ne σ (some t, none, none) (mixedChoice c) u w hu]
      simp only [hu, ite_false]
      rcases hw with rfl | rfl <;> rfl
  -- the pruned shape
  change ∃ t' : Fin (termRaw σ (some t, none, none) (mixedChoice c)).prune.squares,
    (termRaw σ (some t, none, none) (mixedChoice c)).prune.index t'
        (termRaw σ (some t, none, none) (mixedChoice c)).prune.left = 1 ∧
      (termRaw σ (some t, none, none) (mixedChoice c)).prune.index t'
        (termRaw σ (some t, none, none) (mixedChoice c)).prune.right = 1 ∧
      (∀ u, u ≠ t' →
        (termRaw σ (some t, none, none) (mixedChoice c)).prune.index u
          (termRaw σ (some t, none, none) (mixedChoice c)).prune.left = 0 ∧
        (termRaw σ (some t, none, none) (mixedChoice c)).prune.index u
          (termRaw σ (some t, none, none) (mixedChoice c)).prune.right = 0) ∧
      ∑ w, (termRaw σ (some t, none, none) (mixedChoice c)).prune.index t' w =
        (∑ w, σ.index t w) + 2
  set ρ := termRaw σ (some t, none, none) (mixedChoice c) with hρ
  have ht : t ∈ ρ.keptSquares := by
    by_contra hn
    have h := hcol 0 (Or.inl rfl) t
    rw [ite_eq_left rfl] at h
    have h0 := (notMem_keptSquares_iff ρ t).mp hn (0 : Fin (σ.circles + 1 + 1))
    exact one_ne_zero (h.symm.trans h0)
  set es := ρ.keptSquares.orderEmbOfFin rfl with hes
  set ec := ρ.keptCircles.orderEmbOfFin rfl with hec
  set t' := (ρ.keptSquares.orderIsoOfFin rfl).symm ⟨t, ht⟩ with ht'
  have hest : es t' = t :=
    congrArg Subtype.val ((ρ.keptSquares.orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)
  have hL : ec ρ.prune.left = ρ.left := orderEmbOfFin_keptCircles_prune_left ρ
  have hR : ec ρ.prune.right = ρ.right := orderEmbOfFin_keptCircles_prune_right ρ
  have hLv : ρ.left = (0 : Fin (σ.circles + 1 + 1)) := rfl
  have hRv : ρ.right = (1 : Fin (σ.circles + 1 + 1)) := rfl
  have hidxL : ∀ u, ρ.prune.index u ρ.prune.left = if es u = t then 1 else 0 := by
    intro u
    show ρ.index (es u) (ec ρ.prune.left) = _
    rw [hL, hLv]
    convert hcol 0 (Or.inl rfl) (es u) using 2
    exact Iff.rfl
  have hidxR : ∀ u, ρ.prune.index u ρ.prune.right = if es u = t then 1 else 0 := by
    intro u
    show ρ.index (es u) (ec ρ.prune.right) = _
    rw [hR, hRv]
    convert hcol 1 (Or.inr rfl) (es u) using 2
    exact Iff.rfl
  have hiff : ∀ u, es u = t ↔ u = t' := fun u =>
    ⟨fun h => es.injective (h.trans hest.symm), fun h => h ▸ hest⟩
  refine ⟨t', ?_, ?_, ?_, ?_⟩
  · exact (hidxL t').trans (ite_eq_left hest)
  · exact (hidxR t').trans (ite_eq_left hest)
  · intro u hu
    have : ¬ es u = t := fun h => hu ((hiff u).mp h)
    rw [hidxL, hidxR, ite_eq_right this]
    exact ⟨rfl, rfl⟩
  · have hrow : ∑ w : Fin ρ.prune.circles, ρ.prune.index t' w =
        ∑ w : Fin ρ.circles, ρ.index t w := by
      show ∑ w : Fin ρ.keptCircles.card, ρ.index (es t') (ec w) = _
      rw [hest]
      have hsub : ∑ w : Fin ρ.keptCircles.card, ρ.index t (ec w) =
          ∑ w ∈ Finset.univ.map ec.toEmbedding, ρ.index t w := by
        rw [Finset.sum_map]
        rfl
      rw [hsub, Finset.map_orderEmbOfFin_univ]
      exact Finset.sum_subset (Finset.subset_univ _)
        (fun w _ hw => ((notMem_keptCircles_iff ρ w).mp hw).1 t)
    rw [hrow]
    have h1 : ∀ w : Fin ρ.circles, ρ.index t w =
        termRow σ (some t, none, none) (mixedChoice c) w := fun w =>
      termRaw_index_of_eq σ (some t, none, none) (mixedChoice c) (u := t) rfl w
    simp only [h1]
    have hs := sum_linIndex ((decorated σ (some t, none, none)).shape.index
      (decorated σ (some t, none, none)).sq) (decorated σ (some t, none, none)).dec
      (mixedChoice c) hv
    have hdec : ∑ w : Fin (decorated σ (some t, none, none)).shape.circles,
        (decorated σ (some t, none, none)).shape.index
          (decorated σ (some t, none, none)).sq w = ∑ w, σ.index t w := by
      show ∑ w : Fin (σ.circles + 1 + 1), Fin.cases (motive := fun _ => ℕ) 0
        (fun w' => Fin.cases (motive := fun _ => ℕ) 0 (fun w'' => σ.index t w'') w') w = _
      simp only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_add]
    have ht3 : (Finset.univ.filter fun k => mixedChoice c k = true).card = 3 := by
      cases c <;> decide
    have hf1 : (Finset.univ.filter fun k => mixedChoice c k = false).card = 1 := by
      cases c <;> decide
    rw [ht3, hf1] at hs
    have hfin : ((∑ w, termRow σ (some t, none, none) (mixedChoice c) w : ℕ) : ℤ) =
        ((∑ w, σ.index t w + 2 : ℕ) : ℤ) := by
      have h1 : ((∑ w, termRow σ (some t, none, none) (mixedChoice c) w : ℕ) : ℤ) =
          ((∑ w : Fin (decorated σ (some t, none, none)).shape.circles,
            (decorated σ (some t, none, none)).shape.index
              (decorated σ (some t, none, none)).sq w : ℕ) : ℤ) + ((3 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) :=
        hs
      rw [h1, hdec]
      push_cast
      ring
    exact_mod_cast hfin

/-- The root of the leading shape of `p`: the image of the lift square `p.2`. -/
noncomputable def rscLeadShapeRoot (σ : BipartiteShape) (p : RscLeadRoot σ) :
    Fin (rscLeadShape σ p).squares :=
  (exists_rscLeadShape_root σ p).choose

/-! ## The leading family -/

/-- The index of the leading family of a signed source `H`: a source `τ ∈ supp H` and a leading
root of `τ`. -/
abbrev RscLeadIndex (H : FramedCombination) :=
  Σ τ : {τ // τ ∈ H.support}, RscLeadRoot τ.val.toShape

/-- The framed leading shape of `p` (boundary renumbered to `0, 1`). -/
noncomputable def rscLeadFrame (H : FramedCombination) (p : RscLeadIndex H) : FramedShape :=
  (rscLeadShape p.1.val.toShape p.2).toFramed

/-- The renumbering isomorphism of the framed leading shape. -/
noncomputable def rscLeadFrameIso (H : FramedCombination) (p : RscLeadIndex H) :
    Iso (rscLeadFrame H p).toShape (rscLeadShape p.1.val.toShape p.2) :=
  (rscLeadShape p.1.val.toShape p.2).toFramedIso (rscLeadShape_left_ne_right _ _)

/-- The signed coefficient of `p`: the source coefficient times the exact pattern coefficient of
the leading term. -/
noncomputable def rscLeadCoefficient (H : FramedCombination) (d m : ℕ) (p : RscLeadIndex H) :
    ℝ :=
  H p.1.val * termCoeff p.1.val.toShape d m (rscLeadPattern _ p.2).1 (rscLeadPattern _ p.2).2

/-- The leading family as one wrap sequence; its first member is `𝔇₀^lead`. -/
noncomputable def rscLeadSequence (H : FramedCombination) (v : Fin m → Fin d → ℝ) : ℕ → Mat d :=
  familyWrap v (rscLeadFrame H) (rscLeadCoefficient H d m)

/-- The root of the framed leading shape of `p`. -/
noncomputable def rscLeadRoot (H : FramedCombination) (p : RscLeadIndex H) :
    Fin (rscLeadFrame H p).toShape.squares :=
  (rscLeadFrameIso H p).square.symm (rscLeadShapeRoot _ p.2)

/-- Rootedness transports along an isomorphism of shapes. -/
private theorem rootBoundary_of_iso {σ τ : BipartiteShape} (e : Iso σ τ) (t : Fin τ.squares)
    (hL : τ.index t τ.left = 1) (hR : τ.index t τ.right = 1)
    (hu : ∀ u, u ≠ t → τ.index u τ.left = 0 ∧ τ.index u τ.right = 0) :
    σ.index (e.square.symm t) σ.left = 1 ∧ σ.index (e.square.symm t) σ.right = 1 ∧
      (∀ u, u ≠ e.square.symm t → σ.index u σ.left = 0 ∧ σ.index u σ.right = 0) ∧
      ∑ w, σ.index (e.square.symm t) w = ∑ w, τ.index t w := by
  have hedge : ∀ a b, σ.index a b = τ.index (e.square a) (e.circle b) := fun a b =>
    (e.edge a b).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hedge, Equiv.apply_symm_apply, e.left]
    exact hL
  · rw [hedge, Equiv.apply_symm_apply, e.right]
    exact hR
  · intro u hu'
    have hne : e.square u ≠ t := fun h => hu' (by rw [← h, Equiv.symm_apply_apply])
    rw [hedge, hedge, e.left, e.right]
    exact hu _ hne
  · simp only [hedge, Equiv.apply_symm_apply]
    exact Equiv.sum_comp e.circle (fun w => τ.index t w)

/-- The first member of the framed wrap sequence of a framed leading shape is its matrix: the
two boundary circles meet exactly the root, so the matrix is symmetric. -/
private theorem framedWrap_rscLeadFrame_zero (H : FramedCombination) (p : RscLeadIndex H)
    (v : Fin m → Fin d → ℝ) :
    framedWrap v (rscLeadFrame H p) 0 = (rscLeadShape p.1.val.toShape p.2).matrix v := by
  obtain ⟨h1, h2, h3, -⟩ := (exists_rscLeadShape_root p.1.val.toShape p.2).choose_spec
  obtain ⟨a, b, c, -⟩ := rootBoundary_of_iso (rscLeadFrameIso H p) _ h1 h2 h3
  have hsymm : ((rscLeadFrame H p).toShape.matrix v).IsSymm :=
    matrix_isSymm_of_index_left_eq _ (fun s => by
      by_cases hs : s = (rscLeadFrameIso H p).square.symm
          (exists_rscLeadShape_root p.1.val.toShape p.2).choose
      · rw [hs, a, b]
      · rw [(c s hs).1, (c s hs).2]) v
  rw [← (rscLeadFrameIso H p).matrix_eq v]
  show (1 / 2 : ℝ) • ((rscLeadFrame H p).toShape.matrix v +
    ((rscLeadFrame H p).toShape.matrix v)ᵀ) = _
  rw [hsymm.eq, ← two_smul ℝ, smul_smul]
  norm_num

/-- The first member of the leading family is the leading part of the signed repeated-sample
collision. -/
theorem rscLeadSequence_zero (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    rscLeadSequence H v 0 = ∑ τ ∈ H.support, H τ • ∑ p : RscLeadRoot τ.toShape,
      termCoeff τ.toShape d m (rscLeadPattern _ p).1 (rscLeadPattern _ p).2 •
        (rscLeadShape τ.toShape p).matrix v := by
  unfold rscLeadSequence familyWrap
  simp only [framedWrap_rscLeadFrame_zero]
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort H.support]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [smul_smul]
  rfl

/-- Both boundary circles of a framed leading shape are `h₁`-leaves of its root and meet no
other square. -/
theorem rscLeadFrame_root_boundary (H : FramedCombination) (p : RscLeadIndex H) :
    (rscLeadFrame H p).toShape.index (rscLeadRoot H p) (rscLeadFrame H p).toShape.left = 1 ∧
      (rscLeadFrame H p).toShape.index (rscLeadRoot H p) (rscLeadFrame H p).toShape.right = 1 ∧
      ∀ u, u ≠ rscLeadRoot H p →
        (rscLeadFrame H p).toShape.index u (rscLeadFrame H p).toShape.left = 0 ∧
          (rscLeadFrame H p).toShape.index u (rscLeadFrame H p).toShape.right = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := (exists_rscLeadShape_root p.1.val.toShape p.2).choose_spec
  obtain ⟨a, b, c, -⟩ := rootBoundary_of_iso (rscLeadFrameIso H p) _ h1 h2 h3
  exact ⟨a, b, c⟩

/-- For a horizontal source the root row of a framed leading shape has sum six. -/
theorem rscLeadFrame_root_row_sum (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscLeadIndex H) :
    ∑ w, (rscLeadFrame H p).toShape.index (rscLeadRoot H p) w = 6 := by
  obtain ⟨h1, h2, h3, h4⟩ := (exists_rscLeadShape_root p.1.val.toShape p.2).choose_spec
  obtain ⟨-, -, -, h5⟩ := rootBoundary_of_iso (rscLeadFrameIso H p) _ h1 h2 h3
  exact h5.trans (h4.trans (by rw [(hH p.1.val p.1.property).row_sum]))

/-- GW data of a framed leading shape: admissible, active degrees `≤ 8`, indices `≤ 6`, and at
most three more vertices than its source. -/
theorem rscLeadFrame_metadata (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscLeadIndex H) :
    GeometricWord.Admissible (rscLeadFrame H p).toShape ∧
      (∀ x, activeDegree (rscLeadFrame H p).toShape x ≤ 8) ∧
      (∀ u w, (rscLeadFrame H p).toShape.index u w ≤ 6) ∧
      (rscLeadFrame H p).toShape.vertexCount ≤ p.1.val.toShape.vertexCount + 3 := by
  have hτ := hH p.1.val p.1.property
  have hv := termValid_rscLeadPattern p.1.val.toShape p.2
  have hnd := rscLeadShape_left_ne_right p.1.val.toShape p.2
  obtain ⟨hr, hc⟩ := GeometricWord.ProperHorizontalShape.boundaryParity hτ
  have hadm : GeometricWord.Admissible (rscLeadShape p.1.val.toShape p.2) :=
    admissible_termShape_of_boundaryParity _ hr hc _ _ hv (by
      change (0 : Fin (p.1.val.toShape.circles + 1 + 1)) ≠ 1
      exact Fin.zero_ne_one)
  have he := (rscLeadFrameIso H p).symm
  have hsq := Fintype.card_congr (rscLeadFrameIso H p).square
  have hci := Fintype.card_congr (rscLeadFrameIso H p).circle
  simp only [Fintype.card_fin] at hsq hci
  refine ⟨he.admissible hadm, he.activeDegree_le ?_, he.index_le ?_, ?_⟩
  · exact termShape_activeDegree_le _ (fun x => hτ.activeDegree_le x) _ _
  · exact termShape_index_le _ (fun u w => hτ.boundedIndex u w) _ _
  · have : (rscLeadShape p.1.val.toShape p.2).squares +
        (rscLeadShape p.1.val.toShape p.2).circles ≤
        p.1.val.toShape.squares + p.1.val.toShape.circles + 3 :=
      termShape_size_le p.1.val.toShape (rscLeadPattern _ p.2).1 (rscLeadPattern _ p.2).2
    unfold BipartiteShape.vertexCount
    change (rscLeadFrame H p).toShape.squares + (rscLeadFrame H p).toShape.circles ≤ _
    omega

/-! ## The remaining family -/

/-- The index of the remaining old-lift terms of a signed source `H`. -/
abbrev RscRestIndex (H : FramedCombination) :=
  Σ τ : {τ // τ ∈ H.support},
    {j : Pattern τ.val.toShape × (Fin 4 → Bool) // j ∈ rscRestTerms τ.val.toShape}

/-- The shape of a remaining old-lift term. -/
noncomputable def rscRestShape (H : FramedCombination) (p : RscRestIndex H) : BipartiteShape :=
  termShape p.1.val.toShape p.2.val.1 p.2.val.2

/-- The remaining field `R^rsc = Σ_τ H τ • (repeatedSampleCollision τ v − leading part)`. -/
noncomputable def rscRestField (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ p : RscRestIndex H,
    H p.1.val • termCoeff p.1.val.toShape d m p.2.val.1 p.2.val.2 • (rscRestShape H p).matrix v

/-- The remaining field as a double sum over the sources and their remaining terms. -/
theorem rscRestField_eq_sum (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    rscRestField H v = ∑ τ ∈ H.support, H τ • ∑ j ∈ rscRestTerms τ.toShape,
      termCoeff τ.toShape d m j.1 j.2 • (termShape τ.toShape j.1 j.2).matrix v := by
  unfold rscRestField
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort H.support]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Finset.smul_sum, ← Finset.sum_coe_sort (rscRestTerms τ.val.toShape)]
  rfl

/-! ## Exact identities -/

/-- **The signed repeated-sample collision splits** into the first member of the leading family
and the remaining field (exact, any signed source). -/
theorem sum_repeatedSampleCollision_eq (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    ∑ τ ∈ H.support, H τ • repeatedSampleCollision τ v =
      rscLeadSequence H v 0 + rscRestField H v := by
  simp only [repeatedSampleCollision_eq_lead_add_rest, smul_add, Finset.sum_add_distrib]
  rw [rscLeadSequence_zero, rscRestField_eq_sum]

/-- The repeated-sample collision of a framed shape has zero diagonal. -/
private theorem repeatedSampleCollision_offDiag (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    offdiagProjection d (repeatedSampleCollision τ v) = repeatedSampleCollision τ v := by
  rw [repeatedSample_eq_normal_add_derivatives, map_add]
  have h : ∀ w, offdiagProjection d (offdiagLift v w) = offdiagLift v w := fun w =>
    offdiagProjection_idempotent (liftMap v w)
  rw [h, h]

/-- The remaining field has zero diagonal. -/
theorem rscRestField_offDiag (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    offdiagProjection d (rscRestField H v) = rscRestField H v := by
  have hR : rscRestField H v =
      ∑ τ ∈ H.support, H τ • repeatedSampleCollision τ v - rscLeadSequence H v 0 := by
    rw [sum_repeatedSampleCollision_eq]
    abel
  rw [hR, map_sub, map_sum]
  simp only [map_smul, repeatedSampleCollision_offDiag]
  rw [show offdiagProjection d (rscLeadSequence H v 0) = rscLeadSequence H v 0 from
    familyWrap_offDiag v _ _ 0]

/-- **Route B at the lift level**: `A s = A N(H) − Σ_τ H τ • repeatedSampleCollision τ v`. -/
theorem offdiagLift_sourceDerivativeInitialCoordinates (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    offdiagLift v (sourceDerivativeInitialCoordinates H v) =
      offdiagLift v (signedNormalOccupiedSampleWeight H v) -
        ∑ τ ∈ H.support, H τ • repeatedSampleCollision τ v := by
  simp only [sourceDerivativeInitialCoordinates, signedNormalWeight_eq_sum,
    repeatedSample_eq_normal_add_derivatives, map_neg, map_sum, map_smul, smul_add,
    Finset.sum_add_distrib]
  abel

/-- **The source-derivative receiver** (exact on `IsUnit (det G)`):
`A G⁻¹ s = A G⁻¹ N(H) − 𝓡 Y₀ − 𝓡 R^rsc`. -/
theorem sourceDerivativeReceiver_eq (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) :
    offdiagLift v ((offdiagGram v)⁻¹ *ᵥ sourceDerivativeInitialCoordinates H v) =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ signedNormalOccupiedSampleWeight H v) -
        offdiagReceiver v (rscLeadSequence H v 0) - offdiagReceiver v (rscRestField H v) := by
  have h := offdiagLift_sourceDerivativeInitialCoordinates H v
  have hs : ∑ τ ∈ H.support, H τ • repeatedSampleCollision τ v =
      rscLeadSequence H v 0 + rscRestField H v := sum_repeatedSampleCollision_eq H v
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_eq_offdiagReceiver v
  rw [← offdiagReceiver_offdiagLift v hG, ← offdiagReceiver_offdiagLift v hG, h, hs,
    ← hΦ, ← hΦ, ← hΦ, ← hΦ, map_sub, map_add]
  abel

/-! ## Events -/

end EllipsoidFitting.Graph.InitialSourceDerivative
