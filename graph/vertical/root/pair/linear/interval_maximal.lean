import graph.vertical.root.pair.linear.interval

/-!
# Interval maximal

This module collects the following parts, each in its own section:

- `interval_span`: Exact original-position geometry of an ordered interval union.
- `interval_maximal`: The genuine maximal leading intervals of an actual mixed word. Every leading interval has one maximal owner. Distinct maximal owners in one original walk are strictly separated, including a retained e
-/

/-! ## `interval_span` -/

section

/-! Exact original-position geometry of an ordered interval union. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable {l : B → ℕ}

omit [Fintype B] in
theorem site_ext (I J : LinearSite l) (hc : I.1=J.1)
    (hs : I.start=J.start) (ht : I.stop=J.stop) : I=J := by
  rcases I with ⟨b,I⟩
  rcases J with ⟨c,J⟩
  dsimp only at hc
  subst c
  apply congrArg (Sigma.mk b)
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    exact hs
  · apply Fin.ext
    exact ht

omit [Fintype B] in
noncomputable def span (I J : LinearSite l) (hc : I.1=J.1) (hs : I.start ≤ J.start) : LinearSite l :=
  ⟨I.1,⟨(I.2.val.1,Fin.cast (congrArg (fun b => l b+1) hc.symm) J.2.val.2),by
    have hJ := J.2.property
    change I.start < J.stop
    change J.start < J.stop at hJ
    omega⟩⟩

omit [Fintype B] in
theorem span_start (I J : LinearSite l) (hc : I.1=J.1) (hs : I.start ≤ J.start) :
    (span I J hc hs).start=I.start := rfl

omit [Fintype B] in
theorem span_stop (I J : LinearSite l) (hc : I.1=J.1) (hs : I.start ≤ J.start) :
    (span I J hc hs).stop=J.stop := rfl

noncomputable def spanFirstEnd (I J : LinearSite l) (hc : I.1=J.1)
    (hs : I.start ≤ J.start) (ht : I.stop ≤ J.stop) : Fin ((span I J hc hs).length+1) :=
  ⟨I.length,by
    have hspan := start_add_length (span I J hc hs)
    have hI := start_add_length I
    rw [span_start,span_stop] at hspan
    omega⟩

noncomputable def spanSecondStart (I J : LinearSite l) (hc : I.1=J.1)
    (hs : I.start ≤ J.start) : Fin ((span I J hc hs).length+1) :=
  ⟨J.start-I.start,by
    have hspan := start_add_length (span I J hc hs)
    have hJ := J.2.property
    rw [span_start,span_stop] at hspan
    change J.start < J.stop at hJ
    omega⟩

omit [Fintype B] in
theorem spanSecondStart_lt (I J : LinearSite l) (hc : I.1=J.1)
    (hs : I.start ≤ J.start) : (spanSecondStart I J hc hs).val < (span I J hc hs).length := by
  have hspan := start_add_length (span I J hc hs)
  have hJ := J.2.property
  rw [span_start,span_stop] at hspan
  change J.start < J.stop at hJ
  change J.start-I.start < (span I J hc hs).length
  omega

omit [Fintype B] in
theorem span_subsite_first (I J : LinearSite l) (hc : I.1=J.1)
    (hs : I.start ≤ J.start) (ht : I.stop ≤ J.stop) :
    subsite (span I J hc hs) 0 (spanFirstEnd I J hc hs ht) I.length_pos=I := by
  apply site_ext
  · rfl
  · change I.start+0=I.start
    omega
  · change I.start+I.length=I.stop
    exact start_add_length I

omit [Fintype B] in
theorem span_subsite_second (I J : LinearSite l) (hc : I.1=J.1)
    (hs : I.start ≤ J.start) :
    subsite (span I J hc hs) (spanSecondStart I J hc hs)
      (Fin.last (span I J hc hs).length) (spanSecondStart_lt I J hc hs)=J := by
  apply site_ext
  · exact hc
  · change I.start+(J.start-I.start)=J.start
    omega
  · change I.start+(span I J hc hs).length=J.stop
    have hspan := start_add_length (span I J hc hs)
    simpa only [span_start,span_stop] using hspan

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_maximal` -/

section

/-! The genuine maximal leading intervals of an actual mixed word.
Every leading interval has one maximal owner. Distinct maximal owners in
one original walk are strictly separated, including a retained edge
between them. This is an original-position partition, not an ear history. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable {l : B → ℕ}

def Inside (I J : LinearSite l) : Prop := I.1=J.1 ∧ J.start ≤ I.start ∧ I.stop ≤ J.stop

omit [Fintype B] in
theorem inside_refl (I : LinearSite l) : Inside I I := ⟨rfl,le_refl _,le_refl _⟩

omit [Fintype B] in
theorem Inside.trans {I J K : LinearSite l} (h : Inside I J) (h' : Inside J K) : Inside I K :=
  ⟨h.1.trans h'.1,h'.2.1.trans h.2.1,h.2.2.trans h'.2.2⟩

omit [Fintype B] in
theorem Inside.eq_of_length_eq {I J : LinearSite l} (h : Inside I J)
    (he : I.length=J.length) : I=J := by
  have hI := start_add_length I
  have hJ := start_add_length J
  have hs := h.2.1
  have ht := h.2.2
  apply site_ext I J h.1 <;> omega

omit [Fintype B] in
theorem Inside.length_le {I J : LinearSite l} (h : Inside I J) : I.length ≤ J.length := by
  have hI := start_add_length I
  have hJ := start_add_length J
  have hs := h.2.1
  have ht := h.2.2
  omega

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
