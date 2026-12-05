import graph.stationary.two_walk_clean
import graph.offdiag.schur.stationary.source
import graph.stationary.two_walk_clean_row_fibers

/-!
# Walk clean

This module collects the following parts, each in its own section:

- `walk_clean_raw`: The two-open-walk clean raw primitive inside the genuine coupled Schur source.  All other original factors, including both output sectors and every source Hermite factor, remain literal retained facto
- `walk_clean_rows`: Generated row classes for the actual distinct-copy clean insertion. The conditional statement refers to literal original endpoint mates; no sample quotient, support size, or label minimum is supplied 
-/

/-! ## `walk_clean_raw` -/

section

/-! The two-open-walk clean raw primitive inside the genuine coupled
Schur source.  All other original factors, including both output sectors
and every source Hermite factor, remain literal retained factors. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type}

noncomputable def setLengths (l : I → ℕ) (b c : I) (n m : ℕ) : I → ℕ :=
  Stationary.setLength (Stationary.setLength l b n) c m

@[simp] theorem setLengths_left (l : I → ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    setLengths l b c n m b=n := by simp [setLengths,Stationary.setLength,hbc]
@[simp] theorem setLengths_right (l : I → ℕ) (b c : I) (n m : ℕ) :
    setLengths l b c n m c=m := by simp [setLengths,Stationary.setLength]
@[simp] theorem setLengths_other (l : I → ℕ) (b c j : I) (n m : ℕ)
    (hjb : j≠b) (hjc : j≠c) : setLengths l b c n m j=l j := by
  simp [setLengths,Stationary.setLength,hjb,hjc]

theorem setLengths_restore (l : I → ℕ) (b c : I) :
    setLengths l b c (l b) (l c)=l := by
  funext j
  by_cases hjc : j=c
  · subst j
    simp [setLengths,Stationary.setLength]
  · by_cases hjb : j=b
    · subst j
      simp [setLengths,Stationary.setLength,hjc]
    · simp [setLengths,Stationary.setLength,hjb,hjc]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_rows` -/

section

/-! Generated row classes for the actual distinct-copy clean insertion.
The conditional statement refers to literal original endpoint mates; no
sample quotient, support size, or label minimum is supplied as a premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type}

abbrev OtherWalkRows (l : I→ℕ) (b c : I) := Σj:{j:I // j≠b ∧ j≠c},Fin (l j.val+1)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end
