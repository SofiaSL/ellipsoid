import Mathlib
import Mathlib.Tactic

/-!
# Local group support code

Canonical terminal physical lengths of actual strip peeling
-/

/-! ## `gram_strip_length_normal_form` -/

section

/-! # Canonical terminal physical lengths of actual strip peeling

A peel removes two physical incidences only from a length above four.
Consequently lengths one and two are frozen, while lengths three and
four have independent nonnegative extensions. This numerical normal
form has a proved inverse; the terminal mask is not an extra choice.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

structure GramCanonicalStripLength where
  base : Fin 4
  units : ℕ
  frozen : base.val < 2 → units=0

def GramCanonicalStripLength.decode (L : GramCanonicalStripLength) : ℕ:=
  L.base.val+1+2*L.units

theorem GramCanonicalStripLength.decode_injective :
    Function.Injective GramCanonicalStripLength.decode:=by
  intro L R h
  rcases L with ⟨a,u,hu⟩
  rcases R with ⟨b,v,hv⟩
  change a.val+1+2*u=b.val+1+2*v at h
  have ha:=a.isLt
  have hb:=b.isLt
  have hab : a=b:=by
    apply Fin.ext
    by_cases hau : a.val < 2
    · have huu:=hu hau
      by_cases hbv : b.val < 2
      · have hvv:=hv hbv;omega
      · omega
    · by_cases hbv : b.val < 2
      · have hvv:=hv hbv;omega
      · omega
  subst b
  have huv : u=v:=by omega
  subst v
  rfl

def gramCanonicalStripLengthOf (l : ℕ) (hl : 0 < l) : GramCanonicalStripLength:=
  if h : l ≤ 2 then
    ⟨⟨l-1,by omega⟩,0,by intro _;rfl⟩
  else
    ⟨⟨2+(l+1)%2,by omega⟩,(l-3)/2,by intro h;change 2+(l+1)%2 < 2 at h;omega⟩

theorem gramCanonicalStripLengthOf_decode (l : ℕ) (hl : 0 < l) :
    (gramCanonicalStripLengthOf l hl).decode=l:=by
  unfold gramCanonicalStripLengthOf
  split_ifs with h
  · simp only [GramCanonicalStripLength.decode];omega
  · simp only [GramCanonicalStripLength.decode]
    omega

theorem gramCanonicalStripLengthOf_add_two (l : ℕ) (hl : 0 < l) (h : 2 < l) :
    (gramCanonicalStripLengthOf (l+2) (by omega)).base=(gramCanonicalStripLengthOf l hl).base ∧
      (gramCanonicalStripLengthOf (l+2) (by omega)).units=(gramCanonicalStripLengthOf l hl).units+1:=by
  simp only [gramCanonicalStripLengthOf,dite_eq_right (by omega : ¬l ≤ 2),
    dite_eq_right (by omega : ¬l+2 ≤ 2)]
  constructor
  · apply Fin.ext
    change 2+(l+2+1)%2=2+(l+1)%2
    omega
  · omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
