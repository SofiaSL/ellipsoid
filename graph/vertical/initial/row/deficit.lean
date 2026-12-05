import graph.vertical.initial.repeated_survival

/-! # An actual numerical sample-row deficit in the pure repeated sector

Rows are the original old source squares and the separate new root of each
copy. The Wick pairing, source injectivity, and repeated-root marker give
the class-count inequality; no assumed graph deficit is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapSurvival
open InitialWrapHermite HorizontalSpaceSupport

variable {B : Type*} {d m : ℕ}

abbrev RowOccurrence (τ : B → FramedShape) := (Σ b : B,Fin (τ b).squares) ⊕ B

def rowCopy (τ : B → FramedShape) : RowOccurrence τ → B :=
  Sum.elim Sigma.fst id

def sampleRowLabel (τ : B → FramedShape) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m) : RowOccurrence τ → Fin m :=
  Sum.elim (fun x => s x.1 x.2) a

def factorRow (τ : B → FramedShape) : CopyFactor τ → RowOccurrence τ :=
  fun x => match x.2 with
  | Sum.inl y => Sum.inl ⟨x.1,y.1⟩
  | Sum.inr _ => Sum.inr x.1

@[simp] theorem factorRow_copy (τ : B → FramedShape) (x : CopyFactor τ) :
    rowCopy τ (factorRow τ x)=x.1 := by
  rcases x with ⟨b,x⟩
  cases x <;> rfl

theorem sampleRowLabel_factorRow (τ : B → FramedShape) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (x : CopyFactor τ) :
    sampleRowLabel τ a s (factorRow τ x)=(copyCoordinate τ a s c i j x).1 := by
  rcases x with ⟨b,x⟩
  cases x with
  | inl x => rfl
  | inr u => fin_cases u <;> rfl

end EllipsoidFitting.Graph.InitialWrapSurvival
