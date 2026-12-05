import graph.vertical.root.pair.free.squeeze_primitive_mass
import graph.offdiag.gram.leading.interval
import graph.offdiag.gram.pattern_eq_segment_metadata

/-!
# Interval

This module collects the following parts, each in its own section:

- `interval_raw`: Direct original-slot charts for linear mixed Gram intervals. These charts use the actual upper word length and its two original positions, so nested and overlapping charts require no lower-length cast
- `interval_nested_raw`: Direct mixed interval charts commute with genuine nested original Gram restrictions. Both raw restrictions retain the same original mates; no generated-kernel or leading premise is needed for this geo
-/

/-! ## `interval_raw` -/

section

/-! Direct original-slot charts for linear mixed Gram intervals. These
charts use the actual upper word length and its two original positions,
so nested and overlapping charts require no lower-length casts. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable (τ : B → FramedShape) (k : B → Fin 3) {l : B → ℕ}

omit [Fintype B] in
theorem start_add_length (I : LinearSite l) : I.start+I.length=I.stop := by
  have h := I.2.property
  dsimp [LinearSite.start,LinearSite.stop,LinearSite.length]
  omega

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_nested_raw` -/

section

/-! Direct mixed interval charts commute with genuine nested original
Gram restrictions. Both raw restrictions retain the same original mates;
no generated-kernel or leading premise is needed for this geometry. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram OriginalEstimatesProof
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable {l : B → ℕ}

def subsite (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) : LinearSite l :=
  ⟨I.1,⟨(⟨I.start+a.val,by
    have hs := I.2.val.2.isLt
    have he := start_add_length I
    have hz := z.isLt
    change I.stop < l I.1+1 at hs
    omega⟩,⟨I.start+z.val,by
    have hs := I.2.val.2.isLt
    have he := start_add_length I
    have hz := z.isLt
    change I.stop < l I.1+1 at hs
    omega⟩),by dsimp;omega⟩⟩

omit [Fintype B] in
theorem subsite_start (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) :
    (subsite I a z haz).start=I.start+a.val := rfl

omit [Fintype B] in
theorem subsite_stop (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) :
    (subsite I a z haz).stop=I.start+z.val := rfl

omit [Fintype B] in
theorem subsite_length (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) :
    (subsite I a z haz).length=z.val-a.val := by
  change (I.start+z.val)-(I.start+a.val)=z.val-a.val
  omega

def subsitePureStart (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) :
    Fin I.length := ⟨a.val,by have hz := z.isLt;omega⟩

omit [Fintype B] in
theorem subsite_length_le (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) :
    (subsite I a z haz).length ≤ I.length := by
  rw [subsite_length]
  have hz := z.isLt
  omega

omit [Fintype B] in
theorem subsite_bound (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) :
    (subsitePureStart I a z haz).val+(subsite I a z haz).length ≤ I.length := by
  rw [subsite_length]
  change a.val+(z.val-a.val) ≤ I.length
  have hz := z.isLt
  omega

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
