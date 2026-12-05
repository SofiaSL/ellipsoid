import graph.offdiag.gram.zero.deficit
import graph.offdiag.gram.glued.support_degrees
import graph.offdiag.gram.exact_finite_trace_split
import graph.offdiag.gram.fresh.core_source_ports

/-!
# Local word family

This module collects the following parts, each in its own section:

- `leading_weight`: The actual rooted leading attachment has the finite MP moment
- `local_word_family`: Genuine independent local tree-word and whole-unit families
-/

/-! ## `leading_weight` -/

section

/-! # The actual rooted leading attachment has the finite MP moment

Removing one root label divides the positive-length leading trace by the
sample alphabet size. The finite coordinate scale is retained exactly.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open FiniteNoncrossing MPInverse

theorem gramMinimalColorWeight_eq_generated {k : ℕ} (C : GramMinimalConfiguration k)
    (d m : ℕ) :
    gramMinimalColorWeight C d m=gramGeneratedColorWeight (gramMinimalConfigurationRaw C) d m := by
  have hs : C.1.sample=gramSampleSetoid (gramMinimalConfigurationRaw C) :=
    (congrArg GramWickPattern.sample C.2.property).symm
  have hc : C.1.coordinate=gramCoordinateSetoid (gramMinimalConfigurationRaw C) :=
    (congrArg GramWickPattern.coordinate C.2.property).symm
  have hcard := Nat.card_congr
    (gramCoordinateClassLabels_generatedEquiv (d := d) C.1 (gramMinimalConfigurationRaw C) hc)
  unfold gramMinimalColorWeight gramGeneratedColorWeight
  rw [gramGeneratedClassLabels_card,Nat.cast_mul,Nat.cast_pow,hs,hcard]

theorem gramGeneratedColorWeight_eq_m_mul_rooted {k : ℕ} (P : GramRawPairing k)
    (hk : 0 < k) (d m : ℕ) :
    gramGeneratedColorWeight P d m=(m : ℝ)*gramRootedGeneratedColorWeight P hk d m := by
  have hC : 1 ≤ Nat.card (Quotient (gramSampleSetoid P)) := by
    let : Nonempty (Quotient (gramSampleSetoid P)) :=
      ⟨Quotient.mk _ (⟨0,hk⟩ : Fin k)⟩
    exact Nat.card_pos
  have hp : (m : ℝ)^Nat.card (Quotient (gramSampleSetoid P))=
      (m : ℝ)^(Nat.card (Quotient (gramSampleSetoid P))-1)*(m : ℝ) := by
    conv_lhs => rw [←Nat.sub_add_cancel hC]
    rw [pow_succ]
  unfold gramGeneratedColorWeight gramRootedGeneratedColorWeight
  rw [gramGeneratedClassLabels_card,gramRootedGeneratedClassLabels_card,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,hp]
  ring

noncomputable def gramRootedLeadingTraceMoment {k : ℕ} (hk : 0 < k) (d m : ℕ) : ℝ :=
  ∑ C : GramMinimalConfiguration k,
    if gramDimensionDeficit C.1=0 then
      gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C) hk d m else 0

theorem gramFiniteLeadingTraceMoment_eq_m_mul_rooted {k : ℕ}
    (hk : 0 < k) (d m : ℕ) :
    gramFiniteLeadingTraceMoment k d m=(m : ℝ)*gramRootedLeadingTraceMoment hk d m := by
  rw [gramFiniteLeadingTraceMoment_eq_minimal_color_zero hk,
    gramRootedLeadingTraceMoment,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hC : gramDimensionDeficit C.1=0
  · simp only [ite_eq_left hC,gramMinimalColorWeight_eq_generated]
    exact gramGeneratedColorWeight_eq_m_mul_rooted _ hk d m
  · simp only [ite_eq_right hC,mul_zero]

/-- Summing genuine leading local words gives the exact rooted MP
coefficient. The root has no independent numerical sample label. -/
theorem gramRootedLeadingTraceMoment_eq_ncMPMoment {k d m : ℕ}
    (hk : 0 < k) (hd : 1 < d) (hm : 0 < m) :
    gramRootedLeadingTraceMoment hk d m=
      (gramFiniteFeatureScale d)^k*ncMPMoment (gramFiniteFeatureAspect d m) k := by
  have hh := gramFiniteLeadingTraceMoment_eq_ncMPMoment k (m := m) hd
  rw [gramFiniteLeadingTraceMoment_eq_m_mul_rooted hk] at hh
  have hm0 : (m : ℝ)≠0 := by exact_mod_cast hm.ne'
  apply mul_left_cancel₀ hm0
  simpa only [mul_assoc] using hh

/-- The empty attachment is one rooted unit. It does not acquire a new
ordinary sample class from the empty cyclic word. -/
noncomputable def gramSampleAttachmentCoefficient (k d m : ℕ) : ℝ :=
  if hk : 0 < k then gramRootedLeadingTraceMoment hk d m else 1

theorem gramSampleAttachmentCoefficient_eq_ncMPMoment (k : ℕ) {d m : ℕ}
    (hd : 1 < d) (hm : 0 < m) :
    gramSampleAttachmentCoefficient k d m=
      (gramFiniteFeatureScale d)^k*ncMPMoment (gramFiniteFeatureAspect d m) k := by
  by_cases hk : 0 < k
  · rw [gramSampleAttachmentCoefficient,dite_eq_left hk,
      gramRootedLeadingTraceMoment_eq_ncMPMoment hk hd hm]
  · have hk0 : k=0 := by omega
    subst k
    simp [gramSampleAttachmentCoefficient,ncMPMoment_zero]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `local_word_family` -/

section

/-! # Genuine independent local tree-word and whole-unit families

A positive word is an actual generated minimum of deficit zero. M0 is
one empty rooted decoration. A complete offcore sample unit retains its
actual Fin2 orientation and an independent rooted word, with its exact
finite-label weight. No global gap-family equivalence is asserted here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open FiniteNoncrossing MPInverse

def GramRootedLeadingWord : ℕ → Type
  | 0 => Unit
  | n+1 => GramZeroDefectSlice (n+1)

noncomputable instance gramRootedLeadingWordFintype (n : ℕ) :
    Fintype (GramRootedLeadingWord n) := by
  cases n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n => exact inferInstanceAs (Fintype (GramZeroDefectSlice (n+1)))

noncomputable def gramRootedLeadingWordWeight (d m : ℕ) :
    (n : ℕ) → GramRootedLeadingWord n → ℝ
  | 0,_ => 1
  | n+1,C => gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C.val)
      (by omega : 0 < n+1) d m

theorem gramRootedLeadingWordWeight_sum (n d m : ℕ) :
    (∑ C : GramRootedLeadingWord n,gramRootedLeadingWordWeight d m n C) =
      gramSampleAttachmentCoefficient n d m := by
  cases n with
  | zero =>
    change (∑ _C : Unit,(1 : ℝ)) = 1
    simp
  | succ n =>
    change (∑ C : GramZeroDefectSlice (n+1),
      gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C.val) (by omega) d m) = _
    rw [gramSampleAttachmentCoefficient,dite_eq_left (by omega : 0 < n+1),gramRootedLeadingTraceMoment]
    rw [←Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter (fun C : GramMinimalConfiguration (n+1) =>
      gramDimensionDeficit C.1 = 0)) (by simp)
        (fun C => gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C) (by omega) d m)).symm

/-- Index is total original length, including the retained singleton edge. -/
def GramCompleteOffcoreUnit : ℕ → Type
  | 0 => Empty
  | n+1 => Equiv.Perm (Fin 2) × GramRootedLeadingWord n

noncomputable instance gramCompleteOffcoreUnitFintype (n : ℕ) :
    Fintype (GramCompleteOffcoreUnit n) := by
  cases n with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n => exact inferInstanceAs (Fintype (Equiv.Perm (Fin 2) × GramRootedLeadingWord n))

noncomputable def gramCompleteOffcoreUnitWeight (d m : ℕ) :
    (n : ℕ) → GramCompleteOffcoreUnit n → ℝ
  | 0,C => nomatch C
  | n+1,C => ((m : ℝ)*(d : ℝ)⁻¹^2)*gramRootedLeadingWordWeight d m n C.2

theorem gramCompleteOffcoreUnitWeight_sum_succ (n d m : ℕ) :
    (∑ C : GramCompleteOffcoreUnit (n+1),gramCompleteOffcoreUnitWeight d m (n+1) C) =
      (2*(m : ℝ)*(d : ℝ)⁻¹^2)*gramSampleAttachmentCoefficient n d m := by
  change (∑ C : Equiv.Perm (Fin 2) × GramRootedLeadingWord n,
    ((m : ℝ)*(d : ℝ)⁻¹^2)*gramRootedLeadingWordWeight d m n C.2) = _
  rw [Fintype.sum_prod_type]
  simp only [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,show Nat.factorial 2 = 2 from rfl,nsmul_eq_mul,Nat.cast_ofNat]
  rw [gramRootedLeadingWordWeight_sum]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
