import graph.offdiag.gram.labeled.segment_representatives
import graph.finite.quotient.boundary_merge
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

/-!
# Single class merge

This module collects the following parts, each in its own section:

- `segment_schedule`: A computed schedule in the unchanged full tag-label set
- `single_class_merge`: One genuine class identification and its complete numerical-label fiber. The class map removes exactly one of two distinct current classes. Every signed weight is pulled back literally, before taking 
-/

/-! ## `segment_schedule` -/

section

/-! # A computed schedule in the unchanged full tag-label set

The idempotent projection sends every label to the least label of its
actual segment. Its fixed labels are in genuine bijection with segments.
Processing the fixed ambient Fin N order requires no independent sorting
address, and all nonrepresentative streams can be empty.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {T U C D : Type*} {N : ℕ}

noncomputable def finiteLabelSegmentRepresentative (e : Fin N≃T) (s : T→ C)
    (hs : Function.Surjective s) (i : Fin N) : Fin N:=
  finiteLabelSegmentFirst e s hs (s (e i))

theorem finiteLabelSegmentRepresentative_segment (e : Fin N≃T) (s : T→ C)
    (hs : Function.Surjective s) (i : Fin N) :
    s (e (finiteLabelSegmentRepresentative e s hs i))=s (e i):=
  finiteLabelSegmentFirst_segment e s hs (s (e i))

theorem finiteLabelSegmentRepresentative_idempotent (e : Fin N≃T) (s : T→ C)
    (hs : Function.Surjective s) :
    ∀ i,finiteLabelSegmentRepresentative e s hs (finiteLabelSegmentRepresentative e s hs i)=
      finiteLabelSegmentRepresentative e s hs i := by
  intro i
  unfold finiteLabelSegmentRepresentative
  rw [finiteLabelSegmentFirst_segment e s hs]

noncomputable def finiteLabelSegmentRepresentativeEquiv (e : Fin N≃T) (s : T→ C)
    (hs : Function.Surjective s) :
    {i : Fin N // finiteLabelSegmentRepresentative e s hs i=i} ≃ C where
  toFun i:=s (e i.val)
  invFun c:=⟨finiteLabelSegmentFirst e s hs c,by
    unfold finiteLabelSegmentRepresentative
    rw [finiteLabelSegmentFirst_segment e s hs c]⟩
  left_inv i:=Subtype.ext i.property
  right_inv c:=finiteLabelSegmentFirst_segment e s hs c

theorem finiteLabelSegmentRepresentative_transport (e : Fin N≃T)
    (et : T≃U) (ec : C≃D) (s : T→ C) (t : U→ D)
    (hs : Function.Surjective s) (hnat : ∀ a,t (et a)=ec (s a)) (i : Fin N) :
    finiteLabelSegmentRepresentative (e.trans et) t
      (fun d=>by obtain ⟨a,ha⟩:=hs (ec.symm d);exact ⟨et a,by rw [hnat,ha,ec.apply_symm_apply]⟩) i=
      finiteLabelSegmentRepresentative e s hs i := by
  unfold finiteLabelSegmentRepresentative
  change finiteLabelSegmentFirst (e.trans et) t _ (t (et (e i)))=_
  rw [hnat]
  exact finiteLabelSegmentFirst_transport e et ec s t hs hnat (s (e i))

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `single_class_merge` -/

section

/-! One genuine class identification and its complete numerical-label fiber.
The class map removes exactly one of two distinct current classes. Every
signed weight is pulled back literally, before taking an absolute value. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v w
variable {A : Type u} {V : Type v} {C : Type w}

section Sums
variable [Finite A] [Fintype C]
noncomputable local instance quotientFintype (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

end Sums
end EllipsoidFitting.Graph.FiniteCollision

end
