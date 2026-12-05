import graph.quartic.paired_cover_code_injective
import graph.local_group_support_code
import Mathlib.Data.Vector.Basic
import graph.seeded_quartic_row_map_count

/-!
# Row cycle splice

Literal contraction of one entered row in a quartic mate cycle
-/

/-! ## `row_cycle_splice` -/

section

/-! # Literal contraction of one entered row in a quartic mate cycle

An entire angular pair is swapped with the known entering pair. The
conjugated matching isolates the visited quartic row and joins its two
outside neighbors. The original matching is recovered by the SAME swap;
there is no chosen residual matching or whole-row-transport premise.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
namespace QuarticCycle
variable {R : Type*}

abbrev Slot (R : Type*) := (R×Fin 2)×Fin 2
abbrev Pairing (R : Type*) := Wick.Pairing (id : Slot R→ Slot R)

def flip (z : Slot R) : Slot R:=(z.1,z.2.rev)

noncomputable def angleSwap (a b : R×Fin 2) : Equiv.Perm (Slot R):=
  Equiv.prodCongr (Equiv.swap a b) (Equiv.refl (Fin 2))

theorem angleSwap_involutive (a b : R×Fin 2) : Function.Involutive (angleSwap a b):=by
  rintro ⟨c,u⟩
  change (Equiv.swap a b (Equiv.swap a b c),u)=(c,u)
  rw [Equiv.swap_apply_self]

theorem angleSwap_flip (a b : R×Fin 2) (z : Slot R) :
    angleSwap a b (flip z)=flip (angleSwap a b z):=rfl

noncomputable def conjugate (P : Pairing R) (a b : R×Fin 2) : Pairing R:=by
  let S:=angleSwap a b
  refine ⟨(S.trans P.val).trans S,?_,?_⟩
  · intro z
    change S (P.val (S (S (P.val (S z)))))=z
    rw [angleSwap_involutive,P.property.1,angleSwap_involutive]
  · intro z h
    change S (P.val (S z))=z at h
    have hh:=congrArg S h
    change angleSwap a b (angleSwap a b (P.val (angleSwap a b z)))=angleSwap a b z at hh
    rw [angleSwap_involutive] at hh
    exact P.property.2 (S z) hh

theorem conjugate_apply (P : Pairing R) (a b : R×Fin 2) (z : Slot R) :
    (conjugate P a b).val z=angleSwap a b (P.val (angleSwap a b z)):=rfl

theorem conjugate_twice (P : Pairing R) (a b : R×Fin 2) :
    conjugate (conjugate P a b) a b=P:=by
  apply Wick.Pairing.ext
  intro z
  simp only [conjugate_apply]
  rw [angleSwap_involutive,angleSwap_involutive]

theorem conjugate_commutes (P : Pairing R) (a b : R×Fin 2)
    (hc : ∀z,P.val (flip z)=flip (P.val z)) (z : Slot R) :
    (conjugate P a b).val (flip z)=flip ((conjugate P a b).val z):=by
  simp only [conjugate_apply,angleSwap_flip,hc]

theorem conjugate_no_common (P : Pairing R) (a b : R×Fin 2)
    (hn : ∀z,P.val z≠flip z) (z : Slot R) :
    (conjugate P a b).val z≠flip z:=by
  intro h
  have hh:=congrArg (angleSwap a b) h
  have hp : P.val (angleSwap a b z)=flip (angleSwap a b z):=by
    change angleSwap a b (angleSwap a b (P.val (angleSwap a b z)))=angleSwap a b (flip z) at hh
    rw [angleSwap_involutive,angleSwap_flip] at hh
    exact hh
  exact hn _ hp

private theorem rev_ne (e : Fin 2) : e.rev≠e:=by fin_cases e <;> decide

theorem entered_angle_fixed (r s : R) (hrs : r≠s) (e u : Fin 2) :
    angleSwap (r,0) (s,e.rev) ((s,e),u)=((s,e),u):=by
  have ha : (s,e)≠(r,0):=fun h=>hrs (congrArg Prod.fst h).symm
  have hb : (s,e)≠(s,e.rev):=fun h=>rev_ne e (congrArg Prod.snd h).symm
  change (Equiv.swap (r,0) (s,e.rev) (s,e),u)=((s,e),u)
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem entering_swap (r s : R) (e : Fin 2) :
    angleSwap (r,0) (s,e.rev) ((r,0),0)=((s,e.rev),0):=by
  change (Equiv.swap (r,0) (s,e.rev) (r,0),0)=((s,e.rev),0)
  rw [Equiv.swap_apply_left]

theorem splice_entered (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) :
    (conjugate P (r,0) (s,e.rev)).val ((s,e),u)=((s,e.rev),0):=by
  have hp : P.val ((s,e),u)=((r,0),0):=by
    rw [←hseed]
    exact P.property.1 _
  rw [conjugate_apply,entered_angle_fixed r s hrs,hp,entering_swap]

theorem splice_outgoing (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) :
    (conjugate P (r,0) (s,e.rev)).val ((s,e.rev),0)=((s,e),u):=by
  have h:=splice_entered P r s hrs e u hseed
  rw [←h]
  exact (conjugate P (r,0) (s,e.rev)).property.1 _

theorem splice_entered_flip (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) (hc : ∀z,P.val (flip z)=flip (P.val z)) :
    (conjugate P (r,0) (s,e.rev)).val (flip ((s,e),u))=flip ((s,e.rev),0):=
  (conjugate_commutes P _ _ hc _).trans (congrArg flip (splice_entered P r s hrs e u hseed))

theorem splice_outgoing_flip (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) (hc : ∀z,P.val (flip z)=flip (P.val z)) :
    (conjugate P (r,0) (s,e.rev)).val (flip ((s,e.rev),0))=flip ((s,e),u):=
  (conjugate_commutes P _ _ hc _).trans (congrArg flip (splice_outgoing P r s hrs e u hseed))

theorem splice_deleted_row_closed (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) (hc : ∀z,P.val (flip z)=flip (P.val z))
    (z : Slot R) (hz : z.1.1=s) :
    ((conjugate P (r,0) (s,e.rev)).val z).1.1=s:=by
  have hpoints : z=((s,e),u) ∨ z=flip ((s,e),u) ∨ z=((s,e.rev),0) ∨ z=flip ((s,e.rev),0):=by
    rcases z with ⟨⟨t,a⟩,w⟩
    change t=s at hz
    subst t
    fin_cases e <;> fin_cases u <;> fin_cases a <;> fin_cases w <;> simp [flip]
  rcases hpoints with rfl|rfl|rfl|rfl
  · rw [splice_entered P r s hrs e u hseed]
  · rw [splice_entered_flip P r s hrs e u hseed hc]
    rfl
  · rw [splice_outgoing P r s hrs e u hseed]
  · rw [splice_outgoing_flip P r s hrs e u hseed hc]
    rfl

end QuarticCycle
end EllipsoidFitting.Graph.MatchingEdges

end
